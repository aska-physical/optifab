// What each status in data/unit.json is called on the page, what it means, and what would move it on.
// The data calls the first one "checked". On its own that sounds like a site inspection, so it is never shown bare.
export const WORD = {
  checked: ['Sums checked', 'A computer program has worked out its numbers, and the design uses them. Nobody has built it or tested it, and no outside engineer has reviewed it.', 'Ask an outside engineer to go through the sums. Then build one and measure it.'],
  designed: ['Design only', 'There is a worked design for it on paper. Whether it fits this building has not been checked.', 'Put its numbers through the same checker as the rest.'],
  tested_code: ['Software that runs', 'The code runs and passes its own tests. It has never been joined to a building.', 'Join it to a real plant, or a good copy of one.'],
  research: ['Study', 'There are recorded results. Nothing ties them to the building yet.', 'Measure what it changes in the power or the heat.'],
  specified: ['Written down', 'The rules for it are written. Nothing is connected.', 'Write the code and connect it.'],
  in_progress: ['Under way', 'Somebody has started and has not finished.', 'Finish it, then have someone else check it.'],
  rule: ['House rule', 'A rule the work follows. It is not a part, so there is nothing to test.', 'Rules stay rules. People can still argue with them.'],
  idea: ['Idea only', 'A picture of what might be. Nothing runs and nothing is worked out.', 'Work out one small piece of it with real numbers.'],
  missing: ['Missing', 'Nothing exists yet. The building needs it.', 'Design one.'],
  proposed: ['Proposed', 'Somebody has written down how it should go. Nothing exists.', 'Build the thing it describes.'],
};
