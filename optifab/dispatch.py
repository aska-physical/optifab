"""Exact multi-campus dispatch, with optimality and infeasibility witnesses.

All energies are MWh over a slot. A site's store is shared across all slots,
with no recharge. The checker uses only the original problem and witness.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from heapq import heappop, heappush


@dataclass(frozen=True)
class Slot:
    low: Q      # minimum IT energy (self-cooling / operating floor)
    high: Q     # IT nameplate or a tighter operating cap
    free: Q     # cooling available minus fixed heat, possibly negative
    slope: Q    # incremental electrical MWh per IT MWh


@dataclass(frozen=True)
class Site:
    budget: Q
    slots: tuple[Slot, ...]


@dataclass(frozen=True)
class Problem:
    demand: tuple[Q, ...]
    sites: tuple[Site, ...]


@dataclass(frozen=True)
class Optimum:
    load: tuple[tuple[Q, ...], ...]  # site-major
    cost: Q                         # variable electricity only
    prices: tuple[Q, ...]           # demand multipliers
    tolls: tuple[Q, ...]            # thermal budget multipliers


@dataclass(frozen=True)
class Refusal:
    reason: str
    indices: tuple[int, ...]        # one slot, one site, or a set of slots
    deficit: Q


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _vector(row: tuple, length: int) -> None:
    _require(type(row) is tuple and len(row) == length, "wrong vector shape")
    _require(all(type(x) is Q and x >= 0 for x in row), "expected nonnegative Fractions")


def _validate(p: Problem) -> None:
    _require(type(p) is Problem and type(p.sites) is tuple and len(p.sites) > 0, "missing sites")
    _require(type(p.demand) is tuple and len(p.demand) > 0, "missing demand")
    n = len(p.demand)
    _vector(p.demand, n)
    for site in p.sites:
        _require(type(site) is Site and type(site.budget) is Q and site.budget >= 0, "bad budget")
        _require(type(site.slots) is tuple and len(site.slots) == n, "wrong horizon")
        for s in site.slots:
            _require(type(s) is Slot and all(type(v) is Q for v in (s.low, s.high, s.free, s.slope)),
                     "expected an exact slot")
            _require(0 <= s.low <= s.high and s.slope >= 0, "invalid bounds or slope")


def _check_refusal(p: Problem, r: Refusal) -> None:
    idx = r.indices
    _require(type(r.reason) is str and type(r.deficit) is Q and r.deficit > 0, "bad refusal")
    _require(type(idx) is tuple and len(idx) > 0 and all(type(t) is int and t >= 0 for t in idx)
             and tuple(sorted(set(idx))) == idx, "bad witness indices")
    if r.reason == "store":
        _require(len(idx) == 1 and idx[0] < len(p.sites), "bad site")
        site = p.sites[idx[0]]
        gap = sum(max(Q(0), s.low - s.free) for s in site.slots) - site.budget
    elif r.reason == "floor":
        _require(len(idx) == 1 and idx[0] < len(p.demand), "bad slot")
        t = idx[0]
        gap = sum(site.slots[t].low for site in p.sites) - p.demand[t]
    else:
        _require(r.reason == "cut" and idx[-1] < len(p.demand), "bad demand cut")
        # Even devoting every spare thermal MWh to these slots cannot suffice.
        gap = sum(p.demand[t] for t in idx)
        for site in p.sites:
            spare = site.budget - sum(max(Q(0), s.low - s.free) for s in site.slots)
            _require(spare >= 0, "mandatory store deficit requires a store witness")
            selected = [site.slots[t] for t in idx]
            baseline = sum(min(s.high, max(s.low, s.free)) for s in selected)
            gap -= min(sum(s.high for s in selected), baseline + spare)
    _require(gap == r.deficit, "incorrect deficit")


def check(p: Problem, result: Optimum | Refusal) -> None:
    """Raise ValueError unless the supplied witness proves its claim, without solving."""
    _validate(p)
    if type(result) is Refusal:
        _check_refusal(p, result)
        return
    _require(type(result) is Optimum and type(result.cost) is Q, "bad cost or witness")
    _vector(result.prices, len(p.demand))
    _vector(result.tolls, len(p.sites))
    _require(type(result.load) is tuple and len(result.load) == len(p.sites), "wrong site count")
    total = [Q(0)] * len(p.demand)
    cost = Q(0)
    bound = sum(d * price for d, price in zip(p.demand, result.prices))
    for site, row, toll in zip(p.sites, result.load, result.tolls):
        _vector(row, len(p.demand))
        draw = Q(0)
        bound -= toll * site.budget
        for t, (s, x, price) in enumerate(zip(site.slots, row, result.prices)):
            _require(s.low <= x <= s.high, "load outside operating envelope")
            draw += max(Q(0), x - s.free)
            total[t] += x
            cost += s.slope * x
            # The local Lagrangian is affine on each side of the cooling knee.
            knee = max(s.low, min(s.high, s.free))
            bound += min((s.slope - price) * z + toll * max(Q(0), z - s.free)
                         for z in (s.low, knee, s.high))
        _require(draw <= site.budget, "thermal store exhausted")
    _require(tuple(total) == p.demand, "workload mismatch")
    _require(cost == result.cost == bound, "nonzero duality gap or wrong cost")


@dataclass
class _Arc:
    to: int
    back: int
    room: Q
    cost: Q


def _route(graph: list[list[_Arc]], source: int, sink: int, need: Q) -> list[Q] | Refusal:
    """Successive shortest paths with nonnegative reduced costs and exact bottlenecks."""
    potential = [Q(0)] * len(graph)
    while need:
        distance = {source: Q(0)}
        via = {}
        queue = [(Q(0), source)]
        while queue:
            d, u = heappop(queue)
            if d != distance[u]:
                continue
            for edge in graph[u]:
                v = edge.to
                if not edge.room:
                    continue
                alt = d + edge.cost + potential[u] - potential[v]
                if v not in distance or alt < distance[v]:
                    distance[v] = alt
                    via[v] = (u, edge)
                    heappush(queue, (alt, v))
        if sink not in distance:
            # Source has one forward edge per time slot, in order.
            cut = tuple(e.to for e in graph[source] if e.to in distance)
            return Refusal("cut", cut, need)

        # Truncation keeps reduced costs nonnegative even for unreachable vertices.
        for v in range(len(graph)):
            potential[v] += min(distance.get(v, distance[sink]), distance[sink])
        amount = need
        v = sink
        while v != source:
            v, edge = via[v]
            amount = min(amount, edge.room)
        v = sink
        while v != source:
            u, edge = via[v]
            edge.room -= amount
            graph[v][edge.back].room += amount
            v = u
        need -= amount
    return [potential[sink] - v for v in potential]


def solve(p: Problem) -> Optimum | Refusal:
    """Minimize incremental utility energy and check the resulting certificate."""
    _validate(p)
    result = _solve(p)
    check(p, result)
    return result


def _solve(p: Problem) -> Optimum | Refusal:
    n = len(p.demand)
    source = n + len(p.sites)
    sink = source + 1
    graph: list[list[_Arc]] = [[] for _ in range(sink + 1)]

    def add(u: int, v: int, capacity: Q, cost: Q) -> _Arc:
        # The reverse residual capacity records net flow, including reroutes.
        reverse = _Arc(u, len(graph[u]), Q(0), -cost)
        graph[u].append(_Arc(v, len(graph[v]), capacity, cost))
        graph[v].append(reverse)
        return reverse

    need = Q(0)
    for t, demand in enumerate(p.demand):
        residual = demand - sum(site.slots[t].low for site in p.sites)
        if residual < 0:
            return Refusal("floor", (t,), -residual)
        add(source, t, residual, Q(0))
        need += residual

    flows = []
    for i, site in enumerate(p.sites):
        left = site.budget
        row = []
        for t, s in enumerate(site.slots):
            left -= max(Q(0), s.low - s.free)
            regular = min(s.high - s.low, max(Q(0), s.free - s.low))
            row.append((add(t, sink, regular, s.slope),
                        add(t, n + i, s.high - s.low - regular, s.slope)))
        if left < 0:
            return Refusal("store", (i,), -left)
        add(n + i, sink, left, Q(0))
        flows.append(row)

    prices = _route(graph, source, sink, need)
    if type(prices) is Refusal:
        return prices
    load = tuple(tuple(s.low + a.room + b.room for s, (a, b) in zip(site.slots, row))
                 for site, row in zip(p.sites, flows))
    cost = sum(s.slope * x for site, row in zip(p.sites, load) for s, x in zip(site.slots, row))
    return Optimum(load, cost, tuple(prices[:n]), tuple(prices[n:source]))
