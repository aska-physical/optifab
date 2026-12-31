/-
  BiruniMorse.Biruni
  ------------------
  Zero-axiom (`[]`) pure-`Init` formalization of:
    1. Al-Bīrūnī's two-shadow involution (`Ifrād al-Maqāl fī Amr al-Ẓilāl`, Ch. 11):
       horizontal shadow (`al-ẓill al-mustawī` / `al-mabsūṭ`) `s` and
       vertical shadow (`al-ẓill al-maʿkūs` / `al-mankūs`) `s' = h^2 / s`
       around gnomon (`al-miqyās`) `h > 0`, stated on its own geometric terms first.
    2. Exact rational isomorphism with 2D stereographic projection `Φ_h : Q^2 → S^2`
       and pole-flip involution `(n_x, n_y, n_z) ↦ (n_x, n_y, -n_z)`, specialized at
       `h = 1` to `optifab/optics.py`, plus the physical two-mirror offset obstruction.
    3. 3D al-Bīrūnī sphere inversion `u ↦ u / ‖u‖^2` as the exact transition map
       between `chart = 0` and `chart = 1` of the `SO(3)` unit-quaternion atlas
       in `optifab/poses.py`.
-/

import BiruniMorse.Arith

namespace BiruniMorse
namespace Biruni

/-! ### 0. Field helper lemmas (zero axioms) -/

theorem q_ne_zero_of_eqv {a b : Q} (h : Q.Eqv a b) (ha : ¬ Q.Eqv a Q.zero) : ¬ Q.Eqv b Q.zero :=
  fun hb => ha (Q.eqv_trans h hb)

theorem q_mul_ne_zero {a b : Q} (ha : ¬ Q.Eqv a Q.zero) (hb : ¬ Q.Eqv b Q.zero) :
    ¬ Q.Eqv (Q.mul a b) Q.zero := by
  intro hab
  have h1 : Q.Eqv (Q.mul (Q.mul a b) (Q.mul (Q.inv b) (Q.inv a))) Q.one :=
    Q.eqv_trans (Q.mul_assoc a b _)
      (Q.eqv_trans
        (Q.mul_congr (Q.eqv_refl a)
          (Q.eqv_trans (Q.eqv_symm (Q.mul_assoc b (Q.inv b) (Q.inv a)))
            (Q.eqv_trans (Q.mul_congr (Q.mul_inv_cancel b hb) (Q.eqv_refl (Q.inv a)))
              (Q.one_mul (Q.inv a)))))
        (Q.mul_inv_cancel a ha))
  have h2 : Q.Eqv (Q.mul (Q.mul a b) (Q.mul (Q.inv b) (Q.inv a))) Q.zero :=
    Q.eqv_trans (Q.mul_congr hab (Q.eqv_refl _)) (Q.zero_mul _)
  exact Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 (Q.eqv_trans (Q.eqv_symm h1) h2))

theorem q_div_congr {a1 a2 b1 b2 : Q} (ha : Q.Eqv a1 a2) (hb : Q.Eqv b1 b2)
    (hb1 : ¬ Q.Eqv b1 Q.zero) : Q.Eqv (Q.div a1 b1) (Q.div a2 b2) :=
  Q.div_eqv_of_cross hb1 (q_ne_zero_of_eqv hb hb1) (Q.mul_congr ha (Q.eqv_symm hb))

theorem q_div_ne_zero {a b : Q} (ha : ¬ Q.Eqv a Q.zero) (hb : ¬ Q.Eqv b Q.zero) :
    ¬ Q.Eqv (Q.div a b) Q.zero := by
  intro h0
  have h1 : Q.Eqv (Q.mul (Q.div a b) b) a := Q.div_mul_cancel hb
  have h2 : Q.Eqv (Q.mul (Q.div a b) b) Q.zero :=
    Q.eqv_trans (Q.mul_congr h0 (Q.eqv_refl b)) (Q.zero_mul b)
  exact ha (Q.eqv_trans (Q.eqv_symm h1) h2)

theorem q_div_one (a : Q) : Q.Eqv (Q.div a Q.one) a := by
  have h1 : ¬ Q.Eqv Q.one Q.zero := fun h => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h)
  exact Q.eqv_trans (Q.eqv_symm (Q.mul_one (Q.div a Q.one))) (Q.div_mul_cancel h1)

theorem q_div_self {a : Q} (ha : ¬ Q.Eqv a Q.zero) : Q.Eqv (Q.div a a) Q.one :=
  Q.mul_inv_cancel a ha

theorem q_sub_pos_of_lt {a b : Q} (h : Q.Lt a b) : Q.Lt Q.zero (Q.sub b a) :=
  Q.lt_congr (Q.add_neg a) (Q.eqv_refl _) (Q.add_lt_add_right h (Q.neg a))

theorem q_sub_neg_of_lt {a b : Q} (h : Q.Lt a b) : Q.Lt (Q.sub a b) Q.zero :=
  Q.lt_congr (Q.eqv_refl _) (Q.add_neg b) (Q.add_lt_add_right h (Q.neg b))

theorem q_sub_ne_zero_of_ne {a b : Q} (h : ¬ Q.Eqv a b) : ¬ Q.Eqv (Q.sub a b) Q.zero := by
  intro hs
  have h1 : Q.Eqv (Q.add (Q.sub a b) b) (Q.add Q.zero b) := Q.add_congr hs (Q.eqv_refl b)
  have hL : Q.Eqv (Q.add (Q.sub a b) b) a :=
    Q.qexpr_eqv (fun i => match i with | 0 => a | _ => b)
      (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  exact h (Q.eqv_trans (Q.eqv_symm hL) (Q.eqv_trans h1 (Q.zero_add b)))

theorem q_lt_of_mul_pos_lt_mul_pos {a b c : Q} (hc : Q.Lt Q.zero c)
    (h : Q.Lt (Q.mul a c) (Q.mul b c)) : Q.Lt a b := by
  have hcne : ¬ Q.Eqv c Q.zero := Q.ne_zero_of_pos hc
  have hi : Q.Lt Q.zero (Q.inv c) := Q.inv_pos_of_pos hc
  have h1 : Q.Lt (Q.mul (Q.inv c) (Q.mul a c)) (Q.mul (Q.inv c) (Q.mul b c)) :=
    Q.mul_lt_mul_of_pos_left hi h
  have hL : Q.Eqv (Q.mul (Q.inv c) (Q.mul a c)) a :=
    Q.eqv_trans (Q.mul_comm (Q.inv c) (Q.mul a c)) (Q.mul_div_cancel hcne)
  have hR : Q.Eqv (Q.mul (Q.inv c) (Q.mul b c)) b :=
    Q.eqv_trans (Q.mul_comm (Q.inv c) (Q.mul b c)) (Q.mul_div_cancel hcne)
  exact Q.lt_congr hL hR h1

theorem q_sq_eqv_of_pos {a b : Q} (ha : Q.Lt Q.zero a) (hb : Q.Lt Q.zero b)
    (hsq : Q.Eqv (Q.mul a a) (Q.mul b b)) : Q.Eqv a b := by
  have hdiff : Q.Eqv (Q.mul (Q.sub a b) (Q.add a b)) Q.zero := by
    have h1 : Q.Eqv (Q.mul (Q.sub a b) (Q.add a b)) (Q.sub (Q.mul a a) (Q.mul b b)) :=
      Q.qexpr_eqv (fun i => match i with | 0 => a | _ => b)
        (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
        (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) rfl
    have h2 : Q.Eqv (Q.sub (Q.mul a a) (Q.mul b b)) Q.zero :=
      Q.eqv_trans (Q.sub_congr hsq (Q.eqv_refl _)) (Q.add_neg _)
    exact Q.eqv_trans h1 h2
  have hsum_pos : Q.Lt Q.zero (Q.add a b) := Q.add_pos_of_pos_of_nonneg ha (Q.le_of_lt hb)
  have hsum_ne : ¬ Q.Eqv (Q.add a b) Q.zero := Q.ne_zero_of_pos hsum_pos
  have hsub0 : Q.Eqv (Q.sub a b) Q.zero := by
    have h1 : Q.Eqv (Q.mul (Q.sub a b) (Q.add a b)) (Q.mul Q.zero (Q.add a b)) :=
      Q.eqv_trans hdiff (Q.eqv_symm (Q.zero_mul (Q.add a b)))
    exact Q.mul_cancel_right hsum_ne h1
  have h2 : Q.Eqv (Q.add (Q.sub a b) b) (Q.add Q.zero b) := Q.add_congr hsub0 (Q.eqv_refl b)
  have hL : Q.Eqv (Q.add (Q.sub a b) b) a :=
    Q.qexpr_eqv (fun i => match i with | 0 => a | _ => b)
      (.add (.sub (.var 0) (.var 1)) (.var 1)) (.var 0) rfl
  exact Q.eqv_trans (Q.eqv_symm hL) (Q.eqv_trans h2 (Q.zero_add b))

/-! ### 1. Al-Bīrūnī 1D Two-Shadow Involution (`Ifrād al-Maqāl fī Amr al-Ẓilāl`, Ch. 11) -/

/-- Vertical (*mankūs* / *maʿkūs*) shadow dual to horizontal (*mabsūṭ* / *mustawī*) shadow `s`
    for gnomon (*al-miqyās*) `h`: `s' = h^2 / s`. -/
def biruni1D (h s : Q) : Q := Q.div (Q.mul h h) s

/-- Al-Bīrūnī's Ch. 11 mean-proportional identity: `s · s' = h^2` for `s ≠ 0`. -/
theorem biruni1D_product (h s : Q) (hs : ¬ Q.Eqv s Q.zero) :
    Q.Eqv (Q.mul s (biruni1D h s)) (Q.mul h h) :=
  Q.eqv_trans (Q.mul_comm s (biruni1D h s)) (Q.div_mul_cancel hs)

/-- Positivity preservation: positive gnomon and positive horizontal shadow give positive dual. -/
theorem biruni1D_pos (h s : Q) (hh : Q.Lt Q.zero h) (hs : Q.Lt Q.zero s) :
    Q.Lt Q.zero (biruni1D h s) :=
  Q.div_pos_of_pos_of_pos (Q.mul_pos_of_pos_of_pos hh hh) hs

/-- Nonvanishing of the dual shadow for `h ≠ 0` and `s ≠ 0`. -/
theorem biruni1D_ne_zero (h s : Q) (hh : ¬ Q.Eqv h Q.zero) (hs : ¬ Q.Eqv s Q.zero) :
    ¬ Q.Eqv (biruni1D h s) Q.zero :=
  q_div_ne_zero (q_mul_ne_zero hh hh) hs

/-- Exact involutivity: applying the two-shadow map twice recovers `s` for `h ≠ 0, s ≠ 0`. -/
theorem biruni1D_involutive (h s : Q) (hh : ¬ Q.Eqv h Q.zero) (hs : ¬ Q.Eqv s Q.zero) :
    Q.Eqv (biruni1D h (biruni1D h s)) s := by
  have h1 : ¬ Q.Eqv Q.one Q.zero := fun h0 => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h0)
  have hds : ¬ Q.Eqv (biruni1D h s) Q.zero := biruni1D_ne_zero h s hh hs
  have hcross : Q.Eqv (Q.mul (Q.mul h h) Q.one) (Q.mul s (biruni1D h s)) :=
    Q.eqv_trans (Q.mul_one (Q.mul h h)) (Q.eqv_symm (biruni1D_product h s hs))
  exact Q.eqv_trans (Q.div_eqv_of_cross hds h1 hcross) (q_div_one s)

/-- Fixed point (45° solar altitude): `s = h` implies `s' = s`. -/
theorem biruni1D_fixed_of_eq (h s : Q) (hh : ¬ Q.Eqv h Q.zero) (heq : Q.Eqv s h) :
    Q.Eqv (biruni1D h s) s := by
  have hs : ¬ Q.Eqv s Q.zero := q_ne_zero_of_eqv (Q.eqv_symm heq) hh
  have h1 : ¬ Q.Eqv Q.one Q.zero := fun h0 => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h0)
  have hcross : Q.Eqv (Q.mul (Q.mul h h) Q.one) (Q.mul s s) :=
    Q.eqv_trans (Q.mul_one (Q.mul h h)) (Q.mul_congr (Q.eqv_symm heq) (Q.eqv_symm heq))
  exact Q.eqv_trans (Q.div_eqv_of_cross hs h1 hcross) (q_div_one s)

/-- Uniqueness of the positive fixed point: `s' = s` with `h > 0, s > 0` forces `s = h`. -/
theorem biruni1D_eq_of_fixed (h s : Q) (hh : Q.Lt Q.zero h) (hs : Q.Lt Q.zero s)
    (hfix : Q.Eqv (biruni1D h s) s) : Q.Eqv s h := by
  have hprod : Q.Eqv (Q.mul s (biruni1D h s)) (Q.mul h h) :=
    biruni1D_product h s (Q.ne_zero_of_pos hs)
  have hsq : Q.Eqv (Q.mul s s) (Q.mul h h) :=
    Q.eqv_trans (Q.mul_congr (Q.eqv_refl s) (Q.eqv_symm hfix)) hprod
  exact q_sq_eqv_of_pos hs hh hsq

/-- Biconditional fixed-point characterization on the positive ray. -/
theorem biruni1D_fixed_iff (h s : Q) (hh : Q.Lt Q.zero h) (hs : Q.Lt Q.zero s) :
    Q.Eqv (biruni1D h s) s ↔ Q.Eqv s h :=
  ⟨biruni1D_eq_of_fixed h s hh hs, biruni1D_fixed_of_eq h s (Q.ne_zero_of_pos hh)⟩

/-- Strictly order-reversing duality on positive shadows: `s₁ < s₂ → s₂' < s₁'`. -/
theorem biruni1D_order_reversing (h s1 s2 : Q) (hh : Q.Lt Q.zero h)
    (hs1 : Q.Lt Q.zero s1) (hs2 : Q.Lt Q.zero s2) (hlt : Q.Lt s1 s2) :
    Q.Lt (biruni1D h s2) (biruni1D h s1) := by
  have hprod_pos : Q.Lt Q.zero (Q.mul s1 s2) := Q.mul_pos_of_pos_of_pos hs1 hs2
  apply q_lt_of_mul_pos_lt_mul_pos hprod_pos
  have hhh : Q.Lt Q.zero (Q.mul h h) := Q.mul_pos_of_pos_of_pos hh hh
  have hbase : Q.Lt (Q.mul (Q.mul h h) s1) (Q.mul (Q.mul h h) s2) :=
    Q.mul_lt_mul_of_pos_left hhh hlt
  have hL : Q.Eqv (Q.mul (biruni1D h s2) (Q.mul s1 s2)) (Q.mul (Q.mul h h) s1) := by
    have p1 : Q.Eqv (Q.mul (biruni1D h s2) (Q.mul s1 s2)) (Q.mul (Q.mul (biruni1D h s2) s2) s1) :=
      Q.qexpr_eqv (fun i => match i with | 0 => biruni1D h s2 | 1 => s1 | _ => s2)
        (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 2)) (.var 1)) rfl
    exact Q.eqv_trans p1 (Q.mul_congr (Q.div_mul_cancel (Q.ne_zero_of_pos hs2)) (Q.eqv_refl s1))
  have hR : Q.Eqv (Q.mul (biruni1D h s1) (Q.mul s1 s2)) (Q.mul (Q.mul h h) s2) := by
    have p1 : Q.Eqv (Q.mul (biruni1D h s1) (Q.mul s1 s2)) (Q.mul (Q.mul (biruni1D h s1) s1) s2) :=
      Q.qexpr_eqv (fun i => match i with | 0 => biruni1D h s1 | 1 => s1 | _ => s2)
        (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 2)) rfl
    exact Q.eqv_trans p1 (Q.mul_congr (Q.div_mul_cancel (Q.ne_zero_of_pos hs1)) (Q.eqv_refl s2))
  exact Q.lt_congr (Q.eqv_symm hL) (Q.eqv_symm hR) hbase

/-- Short shadows (`0 < s < h`) map to long dual shadows (`h < s'`). -/
theorem biruni1D_short_to_long (h s : Q) (hh : Q.Lt Q.zero h) (hs : Q.Lt Q.zero s)
    (hlt : Q.Lt s h) : Q.Lt h (biruni1D h s) := by
  have hrev := biruni1D_order_reversing h s h hh hs hh hlt
  have hfix := biruni1D_fixed_of_eq h h (Q.ne_zero_of_pos hh) (Q.eqv_refl h)
  exact Q.lt_congr hfix (Q.eqv_refl _) hrev

/-- Long shadows (`h < s`) map to short dual shadows (`s' < h`). -/
theorem biruni1D_long_to_short (h s : Q) (hh : Q.Lt Q.zero h) (hs : Q.Lt Q.zero s)
    (hgt : Q.Lt h s) : Q.Lt (biruni1D h s) h := by
  have hrev := biruni1D_order_reversing h h s hh hh hs hgt
  have hfix := biruni1D_fixed_of_eq h h (Q.ne_zero_of_pos hh) (Q.eqv_refl h)
  exact Q.lt_congr (Q.eqv_refl _) hfix hrev

/-- Exact pole-singularity obstruction: at `s = 0` (zenith/horizon limit) with `h ≠ 0`,
    no finite rational shadow `t` satisfies `0 · t = h^2`. -/
theorem biruni1D_pole_no_finite_dual (h : Q) (hh : ¬ Q.Eqv h Q.zero) (t : Q) :
    ¬ Q.Eqv (Q.mul Q.zero t) (Q.mul h h) := by
  intro heq
  have h0 : Q.Eqv (Q.mul h h) Q.zero := Q.eqv_trans (Q.eqv_symm heq) (Q.zero_mul t)
  exact q_mul_ne_zero hh hh h0

/-! ### 2. 2D Al-Bīrūnī Circle Inversion ≅ Stereographic Pole Flip (`optifab/optics.py`) -/

def rSq2 (u v : Q) : Q := Q.add (Q.mul u u) (Q.mul v v)
def stereoDen (h u v : Q) : Q := Q.add (Q.mul h h) (rSq2 u v)

def stereoX (h u v : Q) : Q := Q.div (Q.mul (Q.ofNat 2) (Q.mul h u)) (stereoDen h u v)
def stereoY (h u v : Q) : Q := Q.div (Q.mul (Q.ofNat 2) (Q.mul h v)) (stereoDen h u v)
def stereoZ (h u v : Q) : Q := Q.div (Q.sub (Q.mul h h) (rSq2 u v)) (stereoDen h u v)

def biruni2DU (h u v : Q) : Q := Q.div (Q.mul (Q.mul h h) u) (rSq2 u v)
def biruni2DV (h u v : Q) : Q := Q.div (Q.mul (Q.mul h h) v) (rSq2 u v)

theorem rSq2_nonneg (u v : Q) : Q.Le Q.zero (rSq2 u v) :=
  Q.add_nonneg (Q.sq_nonneg u) (Q.sq_nonneg v)

theorem rSq2_pos_of_ne_zero (u v : Q) (h : ¬ Q.Eqv u Q.zero ∨ ¬ Q.Eqv v Q.zero) :
    Q.Lt Q.zero (rSq2 u v) :=
  match h with
  | Or.inl hu => Q.add_pos_of_pos_of_nonneg (Q.sq_pos_of_ne_zero hu) (Q.sq_nonneg v)
  | Or.inr hv => Q.add_pos_of_nonneg_of_pos (Q.sq_nonneg u) (Q.sq_pos_of_ne_zero hv)

theorem stereoDen_pos (h u v : Q) (hh : ¬ Q.Eqv h Q.zero) :
    Q.Lt Q.zero (stereoDen h u v) :=
  Q.add_pos_of_pos_of_nonneg (Q.sq_pos_of_ne_zero hh) (rSq2_nonneg u v)

theorem stereoDen_ne_zero (h u v : Q) (hh : ¬ Q.Eqv h Q.zero) :
    ¬ Q.Eqv (stereoDen h u v) Q.zero :=
  Q.ne_zero_of_pos (stereoDen_pos h u v hh)

/-- Exact unit-sphere identity: `Φ_h(u, v) = (n_x, n_y, n_z)` lies identically on `S^2`. -/
theorem stereo_unit_norm (h u v : Q) (hh : ¬ Q.Eqv h Q.zero) :
    Q.Eqv (Q.add (Q.add (Q.mul (stereoX h u v) (stereoX h u v))
                        (Q.mul (stereoY h u v) (stereoY h u v)))
                 (Q.mul (stereoZ h u v) (stereoZ h u v))) Q.one := by
  let D := stereoDen h u v
  have hD : ¬ Q.Eqv D Q.zero := stereoDen_ne_zero h u v hh
  have hD2 : ¬ Q.Eqv (Q.mul D D) Q.zero := q_mul_ne_zero hD hD
  have hx := Q.div_mul_div (Q.mul (Q.ofNat 2) (Q.mul h u)) D (Q.mul (Q.ofNat 2) (Q.mul h u)) D hD hD
  have hy := Q.div_mul_div (Q.mul (Q.ofNat 2) (Q.mul h v)) D (Q.mul (Q.ofNat 2) (Q.mul h v)) D hD hD
  have hz := Q.div_mul_div (Q.sub (Q.mul h h) (rSq2 u v)) D (Q.sub (Q.mul h h) (rSq2 u v)) D hD hD
  have hsum1 := Q.eqv_trans (Q.add_congr hx hy) (Q.div_add_div_same _ _ (Q.mul D D))
  have hsum2 := Q.eqv_trans (Q.add_congr hsum1 hz) (Q.div_add_div_same _ _ (Q.mul D D))
  have hnum : Q.Eqv
      (Q.add (Q.add (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h u)) (Q.mul (Q.ofNat 2) (Q.mul h u)))
                    (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h v)) (Q.mul (Q.ofNat 2) (Q.mul h v))))
             (Q.mul (Q.sub (Q.mul h h) (rSq2 u v)) (Q.sub (Q.mul h h) (rSq2 u v))))
      (Q.mul D D) := by
    dsimp [D, stereoDen, rSq2]
    exact Q.qexpr_eqv (fun i => match i with | 0 => h | 1 => u | _ => v)
      (.add (.add (.mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.mul (.const 2) (.mul (.var 0) (.var 1))))
                  (.mul (.mul (.const 2) (.mul (.var 0) (.var 2))) (.mul (.const 2) (.mul (.var 0) (.var 2)))))
            (.mul (.sub (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
                  (.sub (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))))
      (.mul (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
            (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))) rfl
  exact Q.eqv_trans hsum2 (Q.eqv_trans (q_div_congr hnum (Q.eqv_refl (Q.mul D D)) hD2) (q_div_self hD2))

/-- On the meridian `v = 0`, 2D inversion restricts identically to al-Bīrūnī's 1D shadow map. -/
theorem biruni2D_meridian_eq_1D (h s : Q) (hs : ¬ Q.Eqv s Q.zero) :
    Q.Eqv (biruni2DU h s Q.zero) (biruni1D h s) ∧ Q.Eqv (biruni2DV h s Q.zero) Q.zero := by
  have hr : ¬ Q.Eqv (rSq2 s Q.zero) Q.zero :=
    Q.ne_zero_of_pos (rSq2_pos_of_ne_zero s Q.zero (Or.inl hs))
  refine ⟨?_, ?_⟩
  · unfold biruni2DU biruni1D rSq2
    apply Q.div_eqv_of_cross hr hs
    exact Q.qexpr_eqv (fun i => match i with | 0 => h | _ => s)
      (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1))
      (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.const 0) (.const 0)))) rfl
  · unfold biruni2DV
    exact Q.div_eqv_zero_of_num_zero (Q.mul_zero (Q.mul h h))

/-- Exact squared-radius law of 2D inversion: `r'^2 = h^4 / r^2`. -/
theorem biruni2D_rSq_eqv (h u v : Q) (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) :
    Q.Eqv (rSq2 (biruni2DU h u v) (biruni2DV h u v))
          (Q.div (Q.mul (Q.mul h h) (Q.mul h h)) (rSq2 u v)) := by
  let R := rSq2 u v
  let h2 := Q.mul h h
  have hR2 : ¬ Q.Eqv (Q.mul R R) Q.zero := q_mul_ne_zero hr hr
  have hu2 := Q.div_mul_div (Q.mul h2 u) R (Q.mul h2 u) R hr hr
  have hv2 := Q.div_mul_div (Q.mul h2 v) R (Q.mul h2 v) R hr hr
  have hsum := Q.eqv_trans (Q.add_congr hu2 hv2) (Q.div_add_div_same _ _ (Q.mul R R))
  have hcross : Q.Eqv
      (Q.mul (Q.add (Q.mul (Q.mul h2 u) (Q.mul h2 u)) (Q.mul (Q.mul h2 v) (Q.mul h2 v))) R)
      (Q.mul (Q.mul h2 h2) (Q.mul R R)) := by
    dsimp [R, h2, rSq2]
    exact Q.qexpr_eqv (fun i => match i with | 0 => h | 1 => u | _ => v)
      (.mul (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
                  (.mul (.mul (.mul (.var 0) (.var 0)) (.var 2)) (.mul (.mul (.var 0) (.var 0)) (.var 2))))
            (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
      (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
            (.mul (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))
                  (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))) rfl
  exact Q.eqv_trans hsum (Q.div_eqv_of_cross hR2 hr hcross)

/-- Radius-product law: `(u^2 + v^2) · (u'^2 + v'^2) = h^4` (i.e. `r · r' = h^2`). -/
theorem biruni2D_radius_product (h u v : Q) (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) :
    Q.Eqv (Q.mul (rSq2 u v) (rSq2 (biruni2DU h u v) (biruni2DV h u v)))
          (Q.mul (Q.mul h h) (Q.mul h h)) :=
  Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) (biruni2D_rSq_eqv h u v hr))
    (Q.eqv_trans (Q.mul_comm _ _) (Q.div_mul_cancel hr))

/-- 2D al-Bīrūnī circle inversion is an exact involution on `Q^2 \ {(0,0)}`. -/
theorem biruni2D_involutive (h u v : Q) (hh : ¬ Q.Eqv h Q.zero) (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) :
    Q.Eqv (biruni2DU h (biruni2DU h u v) (biruni2DV h u v)) u ∧
    Q.Eqv (biruni2DV h (biruni2DU h u v) (biruni2DV h u v)) v := by
  let R := rSq2 u v
  let h2 := Q.mul h h
  let h4 := Q.mul h2 h2
  let u' := biruni2DU h u v
  let v' := biruni2DV h u v
  let R' := rSq2 u' v'
  have hh2 : ¬ Q.Eqv h2 Q.zero := q_mul_ne_zero hh hh
  have hh4 : ¬ Q.Eqv h4 Q.zero := q_mul_ne_zero hh2 hh2
  have hR'eq : Q.Eqv R' (Q.div h4 R) := biruni2D_rSq_eqv h u v hr
  have hR'ne : ¬ Q.Eqv R' Q.zero := q_ne_zero_of_eqv (Q.eqv_symm hR'eq) (q_div_ne_zero hh4 hr)
  have h1 : ¬ Q.Eqv Q.one Q.zero := fun h0 => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h0)
  refine ⟨?_, ?_⟩
  · have hcross : Q.Eqv (Q.mul (Q.mul h2 u') Q.one) (Q.mul u R') := by
      have hL : Q.Eqv (Q.mul (Q.mul h2 u') Q.one) (Q.div (Q.mul h4 u) R) := by
        have s1 : Q.Eqv (Q.mul (Q.mul h2 u') Q.one) (Q.mul h2 (Q.div (Q.mul h2 u) R)) := Q.mul_one _
        have s2 : Q.Eqv (Q.mul h2 (Q.div (Q.mul h2 u) R)) (Q.div (Q.mul h2 (Q.mul h2 u)) R) :=
          Q.eqv_symm (Q.mul_assoc h2 (Q.mul h2 u) (Q.inv R))
        have s3 : Q.Eqv (Q.mul h2 (Q.mul h2 u)) (Q.mul h4 u) := Q.eqv_symm (Q.mul_assoc h2 h2 u)
        exact Q.eqv_trans s1 (Q.eqv_trans s2 (q_div_congr s3 (Q.eqv_refl R) hr))
      have hR : Q.Eqv (Q.mul u R') (Q.div (Q.mul h4 u) R) := by
        have s1 : Q.Eqv (Q.mul u R') (Q.mul u (Q.div h4 R)) := Q.mul_congr (Q.eqv_refl u) hR'eq
        have s2 : Q.Eqv (Q.mul u (Q.div h4 R)) (Q.div (Q.mul u h4) R) :=
          Q.eqv_symm (Q.mul_assoc u h4 (Q.inv R))
        exact Q.eqv_trans s1 (Q.eqv_trans s2 (q_div_congr (Q.mul_comm u h4) (Q.eqv_refl R) hr))
      exact Q.eqv_trans hL (Q.eqv_symm hR)
    exact Q.eqv_trans (Q.div_eqv_of_cross hR'ne h1 hcross) (q_div_one u)
  · have hcross : Q.Eqv (Q.mul (Q.mul h2 v') Q.one) (Q.mul v R') := by
      have hL : Q.Eqv (Q.mul (Q.mul h2 v') Q.one) (Q.div (Q.mul h4 v) R) := by
        have s1 : Q.Eqv (Q.mul (Q.mul h2 v') Q.one) (Q.mul h2 (Q.div (Q.mul h2 v) R)) := Q.mul_one _
        have s2 : Q.Eqv (Q.mul h2 (Q.div (Q.mul h2 v) R)) (Q.div (Q.mul h2 (Q.mul h2 v)) R) :=
          Q.eqv_symm (Q.mul_assoc h2 (Q.mul h2 v) (Q.inv R))
        have s3 : Q.Eqv (Q.mul h2 (Q.mul h2 v)) (Q.mul h4 v) := Q.eqv_symm (Q.mul_assoc h2 h2 v)
        exact Q.eqv_trans s1 (Q.eqv_trans s2 (q_div_congr s3 (Q.eqv_refl R) hr))
      have hR : Q.Eqv (Q.mul v R') (Q.div (Q.mul h4 v) R) := by
        have s1 : Q.Eqv (Q.mul v R') (Q.mul v (Q.div h4 R)) := Q.mul_congr (Q.eqv_refl v) hR'eq
        have s2 : Q.Eqv (Q.mul v (Q.div h4 R)) (Q.div (Q.mul v h4) R) :=
          Q.eqv_symm (Q.mul_assoc v h4 (Q.inv R))
        exact Q.eqv_trans s1 (Q.eqv_trans s2 (q_div_congr (Q.mul_comm v h4) (Q.eqv_refl R) hr))
      exact Q.eqv_trans hL (Q.eqv_symm hR)
    exact Q.eqv_trans (Q.div_eqv_of_cross hR'ne h1 hcross) (q_div_one v)

/-- Helper: denominator transformation `h^2 + r'^2 = (h^2 / r^2) · (h^2 + r^2)`. -/
theorem stereoDen_biruni2D (h u v : Q) (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) :
    Q.Eqv (stereoDen h (biruni2DU h u v) (biruni2DV h u v))
          (Q.div (Q.mul (Q.mul h h) (stereoDen h u v)) (rSq2 u v)) := by
  let R := rSq2 u v
  let h2 := Q.mul h h
  have h1 : Q.Eqv h2 (Q.div (Q.mul h2 R) R) := Q.eqv_symm (Q.mul_div_cancel hr)
  have h2eq : Q.Eqv (rSq2 (biruni2DU h u v) (biruni2DV h u v)) (Q.div (Q.mul h2 h2) R) :=
    biruni2D_rSq_eqv h u v hr
  have hsum : Q.Eqv (stereoDen h (biruni2DU h u v) (biruni2DV h u v))
                    (Q.div (Q.add (Q.mul h2 R) (Q.mul h2 h2)) R) :=
    Q.eqv_trans (Q.add_congr h1 h2eq) (Q.div_add_div_same (Q.mul h2 R) (Q.mul h2 h2) R)
  have hnum : Q.Eqv (Q.add (Q.mul h2 R) (Q.mul h2 h2)) (Q.mul h2 (stereoDen h u v)) :=
    Q.qexpr_eqv (fun i => match i with | 0 => h2 | _ => R)
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 0)))
      (.mul (.var 0) (.add (.var 0) (.var 1))) rfl
  exact Q.eqv_trans hsum (q_div_congr hnum (Q.eqv_refl R) hr)

/-- Exact Rational Isomorphism Theorem (`biruni2D_pole_flip`):
    Under 2D al-Bīrūnī circle inversion `(u', v') = (h^2 u / r^2, h^2 v / r^2)`,
    the stereographic unit-sphere normal transforms identically by pole flip:
      `(n_x(u', v'), n_y(u', v'), n_z(u', v')) = (n_x(u, v), n_y(u, v), -n_z(u, v))`. -/
theorem biruni2D_pole_flip (h u v : Q) (hh : ¬ Q.Eqv h Q.zero) (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) :
    Q.Eqv (stereoX h (biruni2DU h u v) (biruni2DV h u v)) (stereoX h u v) ∧
    Q.Eqv (stereoY h (biruni2DU h u v) (biruni2DV h u v)) (stereoY h u v) ∧
    Q.Eqv (stereoZ h (biruni2DU h u v) (biruni2DV h u v)) (Q.neg (stereoZ h u v)) := by
  let R := rSq2 u v
  let h2 := Q.mul h h
  let u' := biruni2DU h u v
  let v' := biruni2DV h u v
  let D := stereoDen h u v
  let D' := stereoDen h u' v'
  have hD : ¬ Q.Eqv D Q.zero := stereoDen_ne_zero h u v hh
  have hD' : ¬ Q.Eqv D' Q.zero := stereoDen_ne_zero h u' v' hh
  have hD'eq : Q.Eqv D' (Q.div (Q.mul h2 D) R) := stereoDen_biruni2D h u v hr
  refine ⟨?_, ?_, ?_⟩
  · -- n_x(u', v') = n_x(u, v)
    apply Q.div_eqv_of_cross hD' hD
    have hL : Q.Eqv (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h u')) D)
                    (Q.div (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h u)) (Q.mul h2 D)) R) := by
      have s1 : Q.Eqv (Q.mul (Q.ofNat 2) (Q.mul h u')) (Q.div (Q.mul (Q.ofNat 2) (Q.mul h (Q.mul h2 u))) R) := by
        unfold u' biruni2DU Q.div
        exact Q.qexpr_eqv (fun i => match i with | 0 => Q.ofNat 2 | 1 => h | 2 => h2 | 3 => u | _ => Q.inv R)
          (.mul (.var 0) (.mul (.var 1) (.mul (.mul (.var 2) (.var 3)) (.var 4))))
          (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 4)) rfl
      have s2 : Q.Eqv (Q.mul (Q.div (Q.mul (Q.ofNat 2) (Q.mul h (Q.mul h2 u))) R) D)
                      (Q.div (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h u)) (Q.mul h2 D)) R) := by
        unfold Q.div
        exact Q.qexpr_eqv (fun i => match i with | 0 => Q.ofNat 2 | 1 => h | 2 => h2 | 3 => u | 4 => D | _ => Q.inv R)
          (.mul (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 5)) (.var 4))
          (.mul (.mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4))) (.var 5)) rfl
      exact Q.eqv_trans (Q.mul_congr s1 (Q.eqv_refl D)) s2
    have hR : Q.Eqv (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h u)) D')
                    (Q.div (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h u)) (Q.mul h2 D)) R) := by
      have s1 := Q.mul_congr (Q.eqv_refl (Q.mul (Q.ofNat 2) (Q.mul h u))) hD'eq
      exact Q.eqv_trans s1 (Q.eqv_symm (Q.mul_assoc _ _ (Q.inv R)))
    exact Q.eqv_trans hL (Q.eqv_symm hR)
  · -- n_y(u', v') = n_y(u, v)
    apply Q.div_eqv_of_cross hD' hD
    have hL : Q.Eqv (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h v')) D)
                    (Q.div (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h v)) (Q.mul h2 D)) R) := by
      have s1 : Q.Eqv (Q.mul (Q.ofNat 2) (Q.mul h v')) (Q.div (Q.mul (Q.ofNat 2) (Q.mul h (Q.mul h2 v))) R) := by
        unfold v' biruni2DV Q.div
        exact Q.qexpr_eqv (fun i => match i with | 0 => Q.ofNat 2 | 1 => h | 2 => h2 | 3 => v | _ => Q.inv R)
          (.mul (.var 0) (.mul (.var 1) (.mul (.mul (.var 2) (.var 3)) (.var 4))))
          (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 4)) rfl
      have s2 : Q.Eqv (Q.mul (Q.div (Q.mul (Q.ofNat 2) (Q.mul h (Q.mul h2 v))) R) D)
                      (Q.div (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h v)) (Q.mul h2 D)) R) := by
        unfold Q.div
        exact Q.qexpr_eqv (fun i => match i with | 0 => Q.ofNat 2 | 1 => h | 2 => h2 | 3 => v | 4 => D | _ => Q.inv R)
          (.mul (.mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.var 5)) (.var 4))
          (.mul (.mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4))) (.var 5)) rfl
      exact Q.eqv_trans (Q.mul_congr s1 (Q.eqv_refl D)) s2
    have hR : Q.Eqv (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h v)) D')
                    (Q.div (Q.mul (Q.mul (Q.ofNat 2) (Q.mul h v)) (Q.mul h2 D)) R) := by
      have s1 := Q.mul_congr (Q.eqv_refl (Q.mul (Q.ofNat 2) (Q.mul h v))) hD'eq
      exact Q.eqv_trans s1 (Q.eqv_symm (Q.mul_assoc _ _ (Q.inv R)))
    exact Q.eqv_trans hL (Q.eqv_symm hR)
  · -- n_z(u', v') = -n_z(u, v)
    have hneg : Q.Eqv (Q.neg (stereoZ h u v)) (Q.div (Q.neg (Q.sub h2 R)) D) :=
      Q.eqv_symm (Q.div_neg_num (Q.sub h2 R) D)
    apply Q.eqv_trans _ (Q.eqv_symm hneg)
    apply Q.div_eqv_of_cross hD' hD
    have hnum' : Q.Eqv (Q.sub h2 (rSq2 u' v')) (Q.div (Q.mul h2 (Q.neg (Q.sub h2 R))) R) := by
      have s1 : Q.Eqv h2 (Q.div (Q.mul h2 R) R) := Q.eqv_symm (Q.mul_div_cancel hr)
      have s2 : Q.Eqv (Q.neg (rSq2 u' v')) (Q.div (Q.neg (Q.mul h2 h2)) R) :=
        Q.eqv_trans (Q.neg_congr (biruni2D_rSq_eqv h u v hr)) (Q.eqv_symm (Q.div_neg_num (Q.mul h2 h2) R))
      have s3 : Q.Eqv (Q.sub h2 (rSq2 u' v')) (Q.div (Q.add (Q.mul h2 R) (Q.neg (Q.mul h2 h2))) R) :=
        Q.eqv_trans (Q.add_congr s1 s2) (Q.div_add_div_same _ _ R)
      have s4 : Q.Eqv (Q.add (Q.mul h2 R) (Q.neg (Q.mul h2 h2))) (Q.mul h2 (Q.neg (Q.sub h2 R))) :=
        Q.qexpr_eqv (fun i => match i with | 0 => h2 | _ => R)
          (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
          (.mul (.var 0) (.neg (.sub (.var 0) (.var 1)))) rfl
      exact Q.eqv_trans s3 (q_div_congr s4 (Q.eqv_refl R) hr)
    have hL : Q.Eqv (Q.mul (Q.sub h2 (rSq2 u' v')) D)
                    (Q.div (Q.mul (Q.neg (Q.sub h2 R)) (Q.mul h2 D)) R) := by
      have s1 := Q.mul_congr hnum' (Q.eqv_refl D)
      have s2 : Q.Eqv (Q.mul (Q.div (Q.mul h2 (Q.neg (Q.sub h2 R))) R) D)
                      (Q.div (Q.mul (Q.neg (Q.sub h2 R)) (Q.mul h2 D)) R) := by
        unfold Q.div
        exact Q.qexpr_eqv (fun i => match i with | 0 => h2 | 1 => Q.neg (Q.sub h2 R) | 2 => D | _ => Q.inv R)
          (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 2))
          (.mul (.mul (.var 1) (.mul (.var 0) (.var 2))) (.var 3)) rfl
      exact Q.eqv_trans s1 s2
    have hR : Q.Eqv (Q.mul (Q.neg (Q.sub h2 R)) D')
                    (Q.div (Q.mul (Q.neg (Q.sub h2 R)) (Q.mul h2 D)) R) :=
      Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hD'eq) (Q.eqv_symm (Q.mul_assoc _ _ (Q.inv R)))
    exact Q.eqv_trans hL (Q.eqv_symm hR)

/-- Fixed circle (`r^2 = h^2`) equals the stereographic equator `n_z = 0`. -/
theorem biruni2D_equator_fixed (h u v : Q) (hh : ¬ Q.Eqv h Q.zero)
    (heq : Q.Eqv (rSq2 u v) (Q.mul h h)) :
    Q.Eqv (biruni2DU h u v) u ∧ Q.Eqv (biruni2DV h u v) v ∧ Q.Eqv (stereoZ h u v) Q.zero := by
  have hh2 : ¬ Q.Eqv (Q.mul h h) Q.zero := q_mul_ne_zero hh hh
  have hr : ¬ Q.Eqv (rSq2 u v) Q.zero := q_ne_zero_of_eqv (Q.eqv_symm heq) hh2
  refine ⟨?_, ?_, ?_⟩
  · unfold biruni2DU
    exact Q.eqv_trans (q_div_congr (Q.mul_comm (Q.mul h h) u) heq hr) (Q.mul_div_cancel hh2)
  · unfold biruni2DV
    exact Q.eqv_trans (q_div_congr (Q.mul_comm (Q.mul h h) v) heq hr) (Q.mul_div_cancel hh2)
  · unfold stereoZ
    have hz : Q.Eqv (Q.sub (Q.mul h h) (rSq2 u v)) Q.zero :=
      Q.eqv_trans (Q.sub_congr (Q.eqv_refl (Q.mul h h)) heq) (Q.add_neg (Q.mul h h))
    exact Q.div_eqv_zero_of_num_zero hz

/-- Interior of the gnomon circle (`r^2 < h^2`) corresponds strictly to the upper hemisphere `n_z > 0`. -/
theorem biruni2D_hemisphere_north (h u v : Q) (hh : ¬ Q.Eqv h Q.zero)
    (hlt : Q.Lt (rSq2 u v) (Q.mul h h)) : Q.Lt Q.zero (stereoZ h u v) :=
  Q.div_pos_of_pos_of_pos (q_sub_pos_of_lt hlt) (stereoDen_pos h u v hh)

/-- Exterior of the gnomon circle (`h^2 < r^2`) corresponds strictly to the lower hemisphere `n_z < 0`. -/
theorem biruni2D_hemisphere_south (h u v : Q) (hh : ¬ Q.Eqv h Q.zero)
    (hgt : Q.Lt (Q.mul h h) (rSq2 u v)) : Q.Lt (stereoZ h u v) Q.zero :=
  Q.div_neg_of_neg_of_pos (q_sub_neg_of_lt hgt) (stereoDen_pos h u v hh)

/-- Specialization to `optifab/optics.py` unit gnomon (`h = 1`): exact pole flip `(n_x, n_y, -n_z)`. -/
theorem biruni2D_optics_unit_gnomon (u v : Q) (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) :
    Q.Eqv (stereoX Q.one (biruni2DU Q.one u v) (biruni2DV Q.one u v)) (stereoX Q.one u v) ∧
    Q.Eqv (stereoY Q.one (biruni2DU Q.one u v) (biruni2DV Q.one u v)) (stereoY Q.one u v) ∧
    Q.Eqv (stereoZ Q.one (biruni2DU Q.one u v) (biruni2DV Q.one u v)) (Q.neg (stereoZ Q.one u v)) :=
  biruni2D_pole_flip Q.one u v (fun h => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h)) hr

/-- Honest regime boundary in `optifab/optics.py`:
    The two-mirror cavity places the spherical mirror center at `(0, 0, 3)` (`q_z = 3 + n_z`).
    For every off-equator ray (`r^2 ≠ h^2`), the pole flip strictly alters `q_z = 3 + n_z`,
    so pure stereographic chart symmetry does NOT induce cavity reflection invariance. -/
theorem optics_cavity_offset_breaks_symmetry (h u v : Q) (hh : ¬ Q.Eqv h Q.zero)
    (hr : ¬ Q.Eqv (rSq2 u v) Q.zero) (hneq : ¬ Q.Eqv (rSq2 u v) (Q.mul h h)) :
    ¬ Q.Eqv (Q.add (Q.ofNat 3) (stereoZ h (biruni2DU h u v) (biruni2DV h u v)))
            (Q.add (Q.ofNat 3) (stereoZ h u v)) := by
  intro heq
  have hflip := (biruni2D_pole_flip h u v hh hr).2.2
  have h1 : Q.Eqv (Q.add (Q.ofNat 3) (Q.neg (stereoZ h u v)))
                  (Q.add (Q.ofNat 3) (stereoZ h u v)) :=
    Q.eqv_trans (Q.add_congr (Q.eqv_refl _) (Q.eqv_symm hflip)) heq
  -- Subtracting `3 - n_z` yields `2 * n_z = 0`, contradicting `n_z ≠ 0`.
  have h2z : Q.Eqv (Q.mul (Q.ofNat 2) (stereoZ h u v)) Q.zero := by
    have hs := Q.sub_congr h1 (Q.eqv_refl (Q.add (Q.ofNat 3) (Q.neg (stereoZ h u v))))
    have hL : Q.Eqv (Q.sub (Q.add (Q.ofNat 3) (Q.neg (stereoZ h u v)))
                           (Q.add (Q.ofNat 3) (Q.neg (stereoZ h u v)))) Q.zero := Q.add_neg _
    have hR : Q.Eqv (Q.sub (Q.add (Q.ofNat 3) (stereoZ h u v))
                           (Q.add (Q.ofNat 3) (Q.neg (stereoZ h u v))))
                    (Q.mul (Q.ofNat 2) (stereoZ h u v)) :=
      Q.qexpr_eqv (fun i => match i with | 0 => Q.ofNat 3 | _ => stereoZ h u v)
        (.sub (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))))
        (.mul (.const 2) (.var 1)) rfl
    exact Q.eqv_trans (Q.eqv_symm hR) (Q.eqv_trans (Q.eqv_symm hs) hL)
  have htwo : ¬ Q.Eqv (Q.ofNat 2) Q.zero := fun h0 => Nat.noConfusion ((Q.eqv_zero_iff (Q.ofNat 2)).1 h0)
  have hnz_ne : ¬ Q.Eqv (stereoZ h u v) Q.zero :=
    q_div_ne_zero (q_sub_ne_zero_of_ne (fun he => hneq (Q.eqv_symm he))) (stereoDen_ne_zero h u v hh)
  exact q_mul_ne_zero htwo hnz_ne h2z

/-! ### 3. 3D Al-Bīrūnī Sphere Inversion ≅ `optifab/poses.py` `SO(3)` Quaternion Chart Switch -/

def rSq3 (u1 u2 u3 : Q) : Q := Q.add (Q.add (Q.mul u1 u1) (Q.mul u2 u2)) (Q.mul u3 u3)
def quatDen (u1 u2 u3 : Q) : Q := Q.add Q.one (rSq3 u1 u2 u3)

/-- Stereographic unit quaternion scalar component matching `optifab/poses.py`:
    `chart = false` (chart 0): `+(1 - r)/(1 + r)`; `chart = true` (chart 1): `-(1 - r)/(1 + r)`. -/
def quatS (chart : Bool) (u1 u2 u3 : Q) : Q :=
  match chart with
  | false => Q.div (Q.sub Q.one (rSq3 u1 u2 u3)) (quatDen u1 u2 u3)
  | true  => Q.neg (Q.div (Q.sub Q.one (rSq3 u1 u2 u3)) (quatDen u1 u2 u3))

def quatX (u1 u2 u3 : Q) : Q := Q.div (Q.mul (Q.ofNat 2) u1) (quatDen u1 u2 u3)
def quatY (u1 u2 u3 : Q) : Q := Q.div (Q.mul (Q.ofNat 2) u2) (quatDen u1 u2 u3)
def quatZ (u1 u2 u3 : Q) : Q := Q.div (Q.mul (Q.ofNat 2) u3) (quatDen u1 u2 u3)

def biruni3D1 (u1 u2 u3 : Q) : Q := Q.div u1 (rSq3 u1 u2 u3)
def biruni3D2 (u1 u2 u3 : Q) : Q := Q.div u2 (rSq3 u1 u2 u3)
def biruni3D3 (u1 u2 u3 : Q) : Q := Q.div u3 (rSq3 u1 u2 u3)

theorem rSq3_nonneg (u1 u2 u3 : Q) : Q.Le Q.zero (rSq3 u1 u2 u3) :=
  Q.add_nonneg (Q.add_nonneg (Q.sq_nonneg u1) (Q.sq_nonneg u2)) (Q.sq_nonneg u3)

theorem quatDen_pos (u1 u2 u3 : Q) : Q.Lt Q.zero (quatDen u1 u2 u3) :=
  Q.add_pos_of_pos_of_nonneg
    (Q.sq_pos_of_ne_zero (fun h => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h)))
    (rSq3_nonneg u1 u2 u3)

theorem quatDen_ne_zero (u1 u2 u3 : Q) : ¬ Q.Eqv (quatDen u1 u2 u3) Q.zero :=
  Q.ne_zero_of_pos (quatDen_pos u1 u2 u3)

/-- Exact unit-quaternion norm identity: `s^2 + x^2 + y^2 + z^2 = 1` on both charts. -/
theorem quat_unit_norm (chart : Bool) (u1 u2 u3 : Q) :
    Q.Eqv (Q.add (Q.add (Q.mul (quatS chart u1 u2 u3) (quatS chart u1 u2 u3))
                        (Q.mul (quatX u1 u2 u3) (quatX u1 u2 u3)))
                 (Q.add (Q.mul (quatY u1 u2 u3) (quatY u1 u2 u3))
                        (Q.mul (quatZ u1 u2 u3) (quatZ u1 u2 u3)))) Q.one := by
  let D := quatDen u1 u2 u3
  have hD : ¬ Q.Eqv D Q.zero := quatDen_ne_zero u1 u2 u3
  have hD2 : ¬ Q.Eqv (Q.mul D D) Q.zero := q_mul_ne_zero hD hD
  have hs_sq : Q.Eqv (Q.mul (quatS chart u1 u2 u3) (quatS chart u1 u2 u3))
                     (Q.div (Q.mul (Q.sub Q.one (rSq3 u1 u2 u3)) (Q.sub Q.one (rSq3 u1 u2 u3))) (Q.mul D D)) := by
    cases chart with
    | false => exact Q.div_mul_div _ D _ D hD hD
    | true =>
      dsimp [quatS]
      let q0 := Q.div (Q.sub Q.one (rSq3 u1 u2 u3)) D
      have hneg : Q.Eqv (Q.mul (Q.neg q0) (Q.neg q0)) (Q.mul q0 q0) :=
        Q.eqv_trans (Q.neg_mul q0 (Q.neg q0)) (Q.eqv_trans (Q.neg_congr (Q.mul_neg q0 q0)) (Q.neg_neg (Q.mul q0 q0)))
      exact Q.eqv_trans hneg (Q.div_mul_div _ D _ D hD hD)
  have hx := Q.div_mul_div (Q.mul (Q.ofNat 2) u1) D (Q.mul (Q.ofNat 2) u1) D hD hD
  have hy := Q.div_mul_div (Q.mul (Q.ofNat 2) u2) D (Q.mul (Q.ofNat 2) u2) D hD hD
  have hz := Q.div_mul_div (Q.mul (Q.ofNat 2) u3) D (Q.mul (Q.ofNat 2) u3) D hD hD
  have h12 := Q.eqv_trans (Q.add_congr hs_sq hx) (Q.div_add_div_same _ _ (Q.mul D D))
  have h34 := Q.eqv_trans (Q.add_congr hy hz) (Q.div_add_div_same _ _ (Q.mul D D))
  have hsum := Q.eqv_trans (Q.add_congr h12 h34) (Q.div_add_div_same _ _ (Q.mul D D))
  have hnum : Q.Eqv
      (Q.add (Q.add (Q.mul (Q.sub Q.one (rSq3 u1 u2 u3)) (Q.sub Q.one (rSq3 u1 u2 u3)))
                    (Q.mul (Q.mul (Q.ofNat 2) u1) (Q.mul (Q.ofNat 2) u1)))
             (Q.add (Q.mul (Q.mul (Q.ofNat 2) u2) (Q.mul (Q.ofNat 2) u2))
                    (Q.mul (Q.mul (Q.ofNat 2) u3) (Q.mul (Q.ofNat 2) u3))))
      (Q.mul D D) := by
    dsimp [D, quatDen, rSq3]
    exact Q.qexpr_eqv (fun i => match i with | 0 => u1 | 1 => u2 | _ => u3)
      (.add (.add (.mul (.sub (.const 1) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))))
                        (.sub (.const 1) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2)))))
                  (.mul (.mul (.const 2) (.var 0)) (.mul (.const 2) (.var 0))))
            (.add (.mul (.mul (.const 2) (.var 1)) (.mul (.const 2) (.var 1)))
                  (.mul (.mul (.const 2) (.var 2)) (.mul (.const 2) (.var 2)))))
      (.mul (.add (.const 1) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))))
            (.add (.const 1) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))))) rfl
  exact Q.eqv_trans hsum (Q.eqv_trans (q_div_congr hnum (Q.eqv_refl (Q.mul D D)) hD2) (q_div_self hD2))

theorem biruni3D_rSq_eqv (u1 u2 u3 : Q) (hr : ¬ Q.Eqv (rSq3 u1 u2 u3) Q.zero) :
    Q.Eqv (rSq3 (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3))
          (Q.div Q.one (rSq3 u1 u2 u3)) := by
  let R := rSq3 u1 u2 u3
  have hR2 : ¬ Q.Eqv (Q.mul R R) Q.zero := q_mul_ne_zero hr hr
  have h1 := Q.div_mul_div u1 R u1 R hr hr
  have h2 := Q.div_mul_div u2 R u2 R hr hr
  have h3 := Q.div_mul_div u3 R u3 R hr hr
  have h12 := Q.eqv_trans (Q.add_congr h1 h2) (Q.div_add_div_same _ _ (Q.mul R R))
  have hsum := Q.eqv_trans (Q.add_congr h12 h3) (Q.div_add_div_same _ _ (Q.mul R R))
  have hcross : Q.Eqv (Q.mul R R) (Q.mul Q.one (Q.mul R R)) := Q.eqv_symm (Q.one_mul (Q.mul R R))
  exact Q.eqv_trans hsum (Q.div_eqv_of_cross hR2 hr hcross)

theorem quatDen_biruni3D (u1 u2 u3 : Q) (hr : ¬ Q.Eqv (rSq3 u1 u2 u3) Q.zero) :
    Q.Eqv (quatDen (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3))
          (Q.div (quatDen u1 u2 u3) (rSq3 u1 u2 u3)) := by
  let R := rSq3 u1 u2 u3
  have h1 : Q.Eqv Q.one (Q.div R R) := Q.eqv_symm (q_div_self hr)
  have h2 := biruni3D_rSq_eqv u1 u2 u3 hr
  have hsum := Q.eqv_trans (Q.add_congr h1 h2) (Q.div_add_div_same R Q.one R)
  exact Q.eqv_trans hsum (q_div_congr (Q.add_comm R Q.one) (Q.eqv_refl R) hr)

/-- Exact `SO(3)` Atlas Transition Theorem (`biruni3D_chart_switch_exact`):
    3D al-Bīrūnī sphere inversion `u' = u / ‖u‖^2` switches `optifab/poses.py` from
    `chart = 0` (`false`) to `chart = 1` (`true`) while preserving all 4 unit-quaternion
    components `(s, x, y, z)` identically (and hence the entire `3 × 3` rotation matrix). -/
theorem biruni3D_chart_switch_exact (u1 u2 u3 : Q) (hr : ¬ Q.Eqv (rSq3 u1 u2 u3) Q.zero) :
    Q.Eqv (quatS true (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3))
          (quatS false u1 u2 u3) ∧
    Q.Eqv (quatX (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)) (quatX u1 u2 u3) ∧
    Q.Eqv (quatY (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)) (quatY u1 u2 u3) ∧
    Q.Eqv (quatZ (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)) (quatZ u1 u2 u3) := by
  let R := rSq3 u1 u2 u3
  let u1' := biruni3D1 u1 u2 u3
  let u2' := biruni3D2 u1 u2 u3
  let u3' := biruni3D3 u1 u2 u3
  let D := quatDen u1 u2 u3
  let D' := quatDen u1' u2' u3'
  have hD : ¬ Q.Eqv D Q.zero := quatDen_ne_zero u1 u2 u3
  have hD' : ¬ Q.Eqv D' Q.zero := quatDen_ne_zero u1' u2' u3'
  have hD'eq : Q.Eqv D' (Q.div D R) := quatDen_biruni3D u1 u2 u3 hr
  have hcomp : ∀ t : Q, Q.Eqv (Q.div (Q.mul (Q.ofNat 2) (Q.div t R)) D') (Q.div (Q.mul (Q.ofNat 2) t) D) := by
    intro t
    apply Q.div_eqv_of_cross hD' hD
    have hL : Q.Eqv (Q.mul (Q.mul (Q.ofNat 2) (Q.div t R)) D) (Q.div (Q.mul (Q.mul (Q.ofNat 2) t) D) R) := by
      unfold Q.div
      exact Q.qexpr_eqv (fun i => match i with | 0 => Q.ofNat 2 | 1 => t | 2 => D | _ => Q.inv R)
        (.mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.var 2))
        (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) rfl
    have hR : Q.Eqv (Q.mul (Q.mul (Q.ofNat 2) t) D') (Q.div (Q.mul (Q.mul (Q.ofNat 2) t) D) R) :=
      Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hD'eq) (Q.eqv_symm (Q.mul_assoc _ D (Q.inv R)))
    exact Q.eqv_trans hL (Q.eqv_symm hR)
  refine ⟨?_, hcomp u1, hcomp u2, hcomp u3⟩
  -- Scalar component: `-(1 - R') / D' = (1 - R) / D`
  dsimp [quatS]
  have hneg : Q.Eqv (Q.neg (Q.div (Q.sub Q.one (rSq3 u1' u2' u3')) D'))
                    (Q.div (Q.neg (Q.sub Q.one (rSq3 u1' u2' u3'))) D') :=
    Q.eqv_symm (Q.div_neg_num _ D')
  apply Q.eqv_trans hneg
  apply Q.div_eqv_of_cross hD' hD
  have hnum' : Q.Eqv (Q.neg (Q.sub Q.one (rSq3 u1' u2' u3'))) (Q.div (Q.sub Q.one R) R) := by
    have s1 : Q.Eqv Q.one (Q.div R R) := Q.eqv_symm (q_div_self hr)
    have s2 : Q.Eqv (Q.neg (rSq3 u1' u2' u3')) (Q.div (Q.neg Q.one) R) :=
      Q.eqv_trans (Q.neg_congr (biruni3D_rSq_eqv u1 u2 u3 hr)) (Q.eqv_symm (Q.div_neg_num Q.one R))
    have s3 : Q.Eqv (Q.sub Q.one (rSq3 u1' u2' u3')) (Q.div (Q.sub R Q.one) R) :=
      Q.eqv_trans (Q.add_congr s1 s2) (Q.div_add_div_same R (Q.neg Q.one) R)
    have s4 : Q.Eqv (Q.neg (Q.div (Q.sub R Q.one) R)) (Q.div (Q.neg (Q.sub R Q.one)) R) :=
      Q.eqv_symm (Q.div_neg_num _ R)
    have s5 : Q.Eqv (Q.neg (Q.sub R Q.one)) (Q.sub Q.one R) :=
      Q.qexpr_eqv (fun _ => R) (.neg (.sub (.var 0) (.const 1))) (.sub (.const 1) (.var 0)) rfl
    exact Q.eqv_trans (Q.neg_congr s3) (Q.eqv_trans s4 (q_div_congr s5 (Q.eqv_refl R) hr))
  have hL : Q.Eqv (Q.mul (Q.neg (Q.sub Q.one (rSq3 u1' u2' u3'))) D)
                  (Q.div (Q.mul (Q.sub Q.one R) D) R) := by
    have s1 := Q.mul_congr hnum' (Q.eqv_refl D)
    have s2 : Q.Eqv (Q.mul (Q.div (Q.sub Q.one R) R) D) (Q.div (Q.mul (Q.sub Q.one R) D) R) := by
      unfold Q.div
      exact Q.qexpr_eqv (fun i => match i with | 0 => Q.sub Q.one R | 1 => D | _ => Q.inv R)
        (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.var 2)) rfl
    exact Q.eqv_trans s1 s2
  have hR : Q.Eqv (Q.mul (Q.sub Q.one R) D') (Q.div (Q.mul (Q.sub Q.one R) D) R) :=
    Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hD'eq) (Q.eqv_symm (Q.mul_assoc _ D (Q.inv R)))
  exact Q.eqv_trans hL (Q.eqv_symm hR)

/-- 3D al-Bīrūnī sphere inversion is an exact involution on `Q^3 \ {(0,0,0)}`. -/
theorem biruni3D_involutive (u1 u2 u3 : Q) (hr : ¬ Q.Eqv (rSq3 u1 u2 u3) Q.zero) :
    Q.Eqv (biruni3D1 (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)) u1 ∧
    Q.Eqv (biruni3D2 (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)) u2 ∧
    Q.Eqv (biruni3D3 (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)) u3 := by
  let R := rSq3 u1 u2 u3
  let R' := rSq3 (biruni3D1 u1 u2 u3) (biruni3D2 u1 u2 u3) (biruni3D3 u1 u2 u3)
  have h1 : ¬ Q.Eqv Q.one Q.zero := fun h0 => Nat.noConfusion ((Q.eqv_zero_iff Q.one).1 h0)
  have hR'eq : Q.Eqv R' (Q.div Q.one R) := biruni3D_rSq_eqv u1 u2 u3 hr
  have hR'ne : ¬ Q.Eqv R' Q.zero := q_ne_zero_of_eqv (Q.eqv_symm hR'eq) (q_div_ne_zero h1 hr)
  have hcomp : ∀ t : Q, Q.Eqv (Q.div (Q.div t R) R') t := by
    intro t
    have hcross : Q.Eqv (Q.mul (Q.div t R) Q.one) (Q.mul t R') := by
      have hL : Q.Eqv (Q.mul (Q.div t R) Q.one) (Q.div t R) := Q.mul_one _
      have hR : Q.Eqv (Q.mul t R') (Q.div t R) :=
        Q.eqv_trans (Q.mul_congr (Q.eqv_refl t) hR'eq)
          (Q.eqv_trans (Q.eqv_symm (Q.mul_assoc t Q.one (Q.inv R)))
            (q_div_congr (Q.mul_one t) (Q.eqv_refl R) hr))
      exact Q.eqv_trans hL (Q.eqv_symm hR)
    exact Q.eqv_trans (Q.div_eqv_of_cross hR'ne h1 hcross) (q_div_one t)
  exact ⟨hcomp u1, hcomp u2, hcomp u3⟩

end Biruni
end BiruniMorse
