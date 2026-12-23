# Demand

[Subject map](../../README.md) · [Lean scope](../formal.md) · [Reading guide](../guide.md)

Numbers open statements. Proofs may be shared or split across files. Checks cover finite cases.


## 228 · The price of switching parities

[tex/demand/alternatives](../../tex/demand/alternatives)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [228.1](../../tex/demand/alternatives/compatible-leaves.tex#L22) | switching:correction | [proof 1](../../tex/demand/alternatives/compatible-leaves.tex#L35) | [PrescribedReaders.correction](../../MathematicalInvention/Demand/Alternatives/PrescribedReaders.lean#L48) |  |
| [228.2](../../tex/demand/alternatives/compatible-leaves.tex#L59) | switching:pack | [proof 1](../../tex/demand/alternatives/compatible-leaves.tex#L74) | [LeafPacking.packing](../../MathematicalInvention/Demand/Alternatives/LeafPacking.lean#L60) |  |

## 229 · Meeting prescribed sets

[tex/demand/alternatives](../../tex/demand/alternatives)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [229.1](../../tex/demand/alternatives/meeting-sets.tex#L14) | meeting:partner | [proof 1](../../tex/demand/alternatives/meeting-sets.tex#L20) | [PartnerLeaf.companion](../../MathematicalInvention/Demand/Alternatives/PartnerLeaf.lean#L59) |  |
| [229.2](../../tex/demand/alternatives/meeting-sets.tex#L33) | meeting:price | [proof 1](../../tex/demand/alternatives/meeting-sets.tex#L45) |  |  |
| [229.3](../../tex/demand/alternatives/meeting-sets.tex#L96) | meeting:families | [proof 1](../../tex/demand/alternatives/meeting-sets.tex#L104) |  |  |
| [229.4](../../tex/demand/alternatives/meeting-sets.tex#L125) | meeting:routing | [proof 1](../../tex/demand/alternatives/meeting-sets.tex#L131) |  |  |

## 230 · Raw letters in a majority experiment

[tex/demand/alternatives](../../tex/demand/alternatives)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [230.1](../../tex/demand/alternatives/raw-letters.tex#L3) | letters:copies | [proof 1](../../tex/demand/alternatives/raw-letters.tex#L16) |  |  |
| [230.2](../../tex/demand/alternatives/raw-letters.tex#L29) | letters:five | [proof 1](../../tex/demand/alternatives/raw-letters.tex#L36) |  |  |

## 231 · Small excess and parity floors

[tex/demand/alternatives](../../tex/demand/alternatives)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [231.1](../../tex/demand/alternatives/parity-floors.tex#L6) | parityfloor:rigid | [proof 1](../../tex/demand/alternatives/parity-floors.tex#L12) |  | [check](../../checks/demand/alternatives/low_excess.py) |
| [231.2](../../tex/demand/alternatives/parity-floors.tex#L42) | parityfloor:two | [proof 1](../../tex/demand/alternatives/parity-floors.tex#L54) |  |  |
| [231.3](../../tex/demand/alternatives/parity-floors.tex#L76) | parityfloor:short | [proof 1](../../tex/demand/alternatives/parity-floors.tex#L81) |  |  |
| [231.4](../../tex/demand/alternatives/parity-floors.tex#L89) | parityfloor:all | [proof 1](../../tex/demand/alternatives/parity-floors.tex#L94) |  |  |

## 232 · One list for all later requests

[tex/demand/alternatives](../../tex/demand/alternatives)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [232.1](../../tex/demand/alternatives/simultaneous-lists.tex#L3) | paritylist:degree | [proof 1](../../tex/demand/alternatives/simultaneous-lists.tex#L8) |  |  |
| [232.2](../../tex/demand/alternatives/simultaneous-lists.tex#L28) | paritylist:bound | [proof 1](../../tex/demand/alternatives/simultaneous-lists.tex#L43) |  |  |

## 233 · Avoiding every middle parity

[tex/demand/alternatives](../../tex/demand/alternatives)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [233.1](../../tex/demand/alternatives/middle-layer.tex#L3) | middlefloor:price | [proof 1](../../tex/demand/alternatives/middle-layer.tex#L16) |  |  |
| [233.2](../../tex/demand/alternatives/middle-layer.tex#L61) | middlefloor:affine | [proof 1](../../tex/demand/alternatives/middle-layer.tex#L66) |  |  |
| [233.3](../../tex/demand/alternatives/middle-layer.tex#L96) | middlefloor:majority | [proof 1](../../tex/demand/alternatives/middle-layer.tex#L103) |  |  |

## 193 · Common answers at zero demand

[tex/demand/avoidance](../../tex/demand/avoidance)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [193.1](../../tex/demand/avoidance/zero-demand.tex#L3) | sel:zero | [proof 1](../../tex/demand/avoidance/zero-demand.tex#L12) |  | [check](../../checks/demand/selection/four_values.py) |
| [193.2](../../tex/demand/avoidance/zero-demand.tex#L32) | sel:local | [proof 1](../../tex/demand/avoidance/zero-demand.tex#L41) |  | [check](../../checks/demand/selection/four_values.py) |
| [193.3](../../tex/demand/avoidance/zero-demand.tex#L70) | sel:prices | [proof 1](../../tex/demand/avoidance/zero-demand.tex#L84) |  |  |

## 217 · What all records reveal

[tex/demand/avoidance](../../tex/demand/avoidance)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [217.1](../../tex/demand/avoidance/common-totals.tex#L3) | totals:linear | [proof 1](../../tex/demand/avoidance/common-totals.tex#L10) |  |  |
| [217.2](../../tex/demand/avoidance/common-totals.tex#L18) | totals:common | [proof 1](../../tex/demand/avoidance/common-totals.tex#L31) |  |  |
| [217.3](../../tex/demand/avoidance/common-totals.tex#L53) | totals:first | [proof 1](../../tex/demand/avoidance/common-totals.tex#L60) |  |  |
| [217.4](../../tex/demand/avoidance/common-totals.tex#L75) | totals:diagonal | [proof 1](../../tex/demand/avoidance/common-totals.tex#L83) |  |  |
| [217.5](../../tex/demand/avoidance/common-totals.tex#L107) | totals:failure | [proof 1](../../tex/demand/avoidance/common-totals.tex#L116) |  |  |

## 219 · The price of avoiding an answer

[tex/demand/avoidance](../../tex/demand/avoidance)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [219.1](../../tex/demand/avoidance/single-answer.tex#L6) | avoid:slope | [proof 1](../../tex/demand/avoidance/single-answer.tex#L13) |  |  |
| [219.2](../../tex/demand/avoidance/single-answer.tex#L21) | avoid:choice | [proof 1](../../tex/demand/avoidance/single-answer.tex#L32) |  |  |
| [219.3](../../tex/demand/avoidance/single-answer.tex#L47) | avoid:five | [proof 1](../../tex/demand/avoidance/single-answer.tex#L56) |  |  |
| [219.4](../../tex/demand/avoidance/single-answer.tex#L68) | avoid:fixed | [proof 1](../../tex/demand/avoidance/single-answer.tex#L86) |  |  |

## 220 · A symbol can change the price

[tex/demand/avoidance](../../tex/demand/avoidance)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [220.1](../../tex/demand/avoidance/conditional-locations.tex#L3) | seven:lower | [proof 1](../../tex/demand/avoidance/conditional-locations.tex#L18) | [HardClasses.joint](../../MathematicalInvention/Demand/Avoidance/HardClasses.lean#L31) |  |
| [220.2](../../tex/demand/avoidance/conditional-locations.tex#L58) | seven:upper | [proof 1](../../tex/demand/avoidance/conditional-locations.tex#L68) | [Switching.exact](../../MathematicalInvention/Demand/Avoidance/ConditionalLocations.lean#L40) | [check](../../checks/demand/avoidance/conditional_locations.py) |
| [220.3](../../tex/demand/avoidance/conditional-locations.tex#L124) | seven:open | open |  |  |

## 247 · Selecting a division from two paths

[tex/demand/divisions](../../tex/demand/divisions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [247.1](../../tex/demand/divisions/path-selection.tex#L8) | path:select | [proof 1](../../tex/demand/divisions/path-selection.tex#L22) |  | [check](../../checks/demand/divisions/adaptive_paths.py) |
| [247.2](../../tex/demand/divisions/path-selection.tex#L65) | path:all | [proof 1](../../tex/demand/divisions/path-selection.tex#L71) |  |  |
| [247.3](../../tex/demand/divisions/path-selection.tex#L82) | path:sections | [proof 1](../../tex/demand/divisions/path-selection.tex#L89) |  | [check](../../checks/demand/divisions/adaptive_paths.py) |

## 248 · Recovering the selected information

[tex/demand/divisions](../../tex/demand/divisions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [248.1](../../tex/demand/divisions/corrections.tex#L3) | path:recover | [proof 1](../../tex/demand/divisions/corrections.tex#L24) |  |  |
| [248.2](../../tex/demand/divisions/corrections.tex#L56) | path:one | [proof 1](../../tex/demand/divisions/corrections.tex#L62) |  |  |
| [248.3](../../tex/demand/divisions/corrections.tex#L77) | path:gray | [proof 1](../../tex/demand/divisions/corrections.tex#L82) |  | [check](../../checks/demand/divisions/adaptive_paths.py) |
| [248.4](../../tex/demand/divisions/corrections.tex#L108) | path:hard | [proof 1](../../tex/demand/divisions/corrections.tex#L119) |  |  |

## 249 · Limits of partial information

[tex/demand/divisions](../../tex/demand/divisions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [249.1](../../tex/demand/divisions/partial-information.tex#L11) | path:partial | [proof 1](../../tex/demand/divisions/partial-information.tex#L17) |  | [check](../../checks/demand/divisions/adaptive_paths.py) |
| [249.2](../../tex/demand/divisions/partial-information.tex#L57) | path:guards | [proof 1](../../tex/demand/divisions/partial-information.tex#L65) |  |  |

## 250 · Majority without an ordinary correction

[tex/demand/divisions](../../tex/demand/divisions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [250.1](../../tex/demand/divisions/majority-extension.tex#L3) | majority:all | [proof 1](../../tex/demand/divisions/majority-extension.tex#L12) |  | [check](../../checks/demand/divisions/adaptive_paths.py) |

## 253 · Opposite questions and their prices

[tex/demand/locality](../../tex/demand/locality)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [253.1](../../tex/demand/locality/opposite-questions.tex#L14) | local:packing | [proof 1](../../tex/demand/locality/opposite-questions.tex#L24) |  |  |
| [253.2](../../tex/demand/locality/opposite-questions.tex#L53) | local:quadratic | [proof 1](../../tex/demand/locality/opposite-questions.tex#L65) |  |  |
| [253.3](../../tex/demand/locality/opposite-questions.tex#L92) | local:dense | [proof 1](../../tex/demand/locality/opposite-questions.tex#L101) |  |  |

## 254 · Which probes can also select a cut?

[tex/demand/locality](../../tex/demand/locality)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [254.1](../../tex/demand/locality/shared-probes.tex#L37) | local:joint | [proof 1](../../tex/demand/locality/shared-probes.tex#L42) |  | [check](../../checks/demand/locality/shared_probes.py) |

## 255 · Counting near one witness

[tex/demand/locality](../../tex/demand/locality)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [255.1](../../tex/demand/locality/local-moments.tex#L3) | local:moment | [proof 1](../../tex/demand/locality/local-moments.tex#L14) |  | [check](../../checks/demand/locality/shared_probes.py) |
| [255.2](../../tex/demand/locality/local-moments.tex#L45) | local:forecast | [proof 1](../../tex/demand/locality/local-moments.tex#L55) |  | [check](../../checks/demand/locality/shared_probes.py) |
| [255.3](../../tex/demand/locality/local-moments.tex#L84) | local:switched | [proof 1](../../tex/demand/locality/local-moments.tex#L89) |  | [check](../../checks/demand/locality/shared_probes.py) |
| [255.4](../../tex/demand/locality/local-moments.tex#L126) | local:open | open |  |  |

## 251 · Choosing two unasked questions

[tex/demand/prediction](../../tex/demand/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [251.1](../../tex/demand/prediction/paired-failures.tex#L11) | predict:witness | [proof 1](../../tex/demand/prediction/paired-failures.tex#L25) |  |  |
| [251.2](../../tex/demand/prediction/paired-failures.tex#L47) | predict:masks | [proof 1](../../tex/demand/prediction/paired-failures.tex#L56) |  | [check](../../checks/demand/prediction/mask_pairs.py) |

## 252 · When every maximizing pair gives one parity

[tex/demand/prediction](../../tex/demand/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [252.1](../../tex/demand/prediction/incidence-margins.tex#L12) | predict:margins | [proof 1](../../tex/demand/prediction/incidence-margins.tex#L31) |  | [check](../../checks/demand/prediction/mask_pairs.py) |
| [252.2](../../tex/demand/prediction/incidence-margins.tex#L103) | predict:rows | [proof 1](../../tex/demand/prediction/incidence-margins.tex#L110) |  |  |

## 190 · What a price determines

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [190.1](../../tex/demand/selection/price-and-information.tex#L13) | sel:dual | [proof 1](../../tex/demand/selection/price-and-information.tex#L23) |  |  |
| [190.2](../../tex/demand/selection/price-and-information.tex#L36) | sel:cover | [proof 1](../../tex/demand/selection/price-and-information.tex#L53) |  |  |
| [190.3](../../tex/demand/selection/price-and-information.tex#L87) | sel:intersection | [proof 1](../../tex/demand/selection/price-and-information.tex#L94) |  |  |

## 191 · Two bounds for the same reader

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [191.1](../../tex/demand/selection/reader-bounds.tex#L3) | sel:slice | [proof 1](../../tex/demand/selection/reader-bounds.tex#L24) |  |  |
| [191.2](../../tex/demand/selection/reader-bounds.tex#L50) | sel:ends | [proof 1](../../tex/demand/selection/reader-bounds.tex#L55) |  |  |
| [191.3](../../tex/demand/selection/reader-bounds.tex#L69) | sel:fail | [proof 1](../../tex/demand/selection/reader-bounds.tex#L76) |  |  |

## 192 · Four possible records

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [192.1](../../tex/demand/selection/four-values.tex#L3) | sel:four | [proof 1](../../tex/demand/selection/four-values.tex#L15) | [Cosets.largePair](../../MathematicalInvention/Demand/Selection/CosetBounds.lean#L91) |  |

## 194 · Several nested families of requests

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [194.1](../../tex/demand/selection/nested-requests.tex#L11) | sel:flag | [proof 1](../../tex/demand/selection/nested-requests.tex#L25) | [Completion.intersection](../../MathematicalInvention/Demand/Selection/OptimalIntersection.lean#L55) |  |
| [194.2](../../tex/demand/selection/nested-requests.tex#L77) | sel:outside | [proof 1](../../tex/demand/selection/nested-requests.tex#L88) |  |  |

## 215 · Selection by two counts

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [215.1](../../tex/demand/selection/double-counting.tex#L11) | counts:price | [proof 1](../../tex/demand/selection/double-counting.tex#L26) |  |  |
| [215.2](../../tex/demand/selection/double-counting.tex#L35) | counts:paths | [proof 1](../../tex/demand/selection/double-counting.tex#L48) | [Paths.twoCounts](../../MathematicalInvention/Demand/Selection/PaddedPaths.lean#L24) |  |
| [215.3](../../tex/demand/selection/double-counting.tex#L58) | counts:dual | [proof 1](../../tex/demand/selection/double-counting.tex#L69) |  |  |
| [215.4](../../tex/demand/selection/double-counting.tex#L80) | counts:slope | [proof 1](../../tex/demand/selection/double-counting.tex#L86) |  |  |
| [215.5](../../tex/demand/selection/double-counting.tex#L96) | counts:short | [proof 1](../../tex/demand/selection/double-counting.tex#L100) |  |  |

## 216 · Choosing the coefficients

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [216.1](../../tex/demand/selection/strict-coefficients.tex#L3) | counts:field | [proof 1](../../tex/demand/selection/strict-coefficients.tex#L14) |  |  |
| [216.2](../../tex/demand/selection/strict-coefficients.tex#L48) | counts:six | [proof 1](../../tex/demand/selection/strict-coefficients.tex#L52) | [Heavy.five](../../MathematicalInvention/Demand/Selection/HeavySubspaces.lean#L10) |  |

## 218 · A limit of the two counts

[tex/demand/selection](../../tex/demand/selection)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [218.1](../../tex/demand/selection/path-obstruction.tex#L3) | paths:law | [proof 1](../../tex/demand/selection/path-obstruction.tex#L13) |  |  |
| [218.2](../../tex/demand/selection/path-obstruction.tex#L31) | paths:partition | [proof 1](../../tex/demand/selection/path-obstruction.tex#L35) |  |  |

## 234 · Prices from neighboring answer tables

[tex/demand/voting](../../tex/demand/voting)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [234.1](../../tex/demand/voting/neighboring-tables.tex#L17) | neighbor:skip | [proof 1](../../tex/demand/voting/neighboring-tables.tex#L23) |  |  |
| [234.2](../../tex/demand/voting/neighboring-tables.tex#L58) | neighbor:square | [proof 1](../../tex/demand/voting/neighboring-tables.tex#L70) | [ReverseSquare.split](../../MathematicalInvention/Demand/Voting/ReverseSquare.lean#L58) |  |
| [234.3](../../tex/demand/voting/neighboring-tables.tex#L92) | neighbor:classes | [proof 1](../../tex/demand/voting/neighboring-tables.tex#L102) |  |  |
| [234.4](../../tex/demand/voting/neighboring-tables.tex#L117) | neighbor:observable | [proof 1](../../tex/demand/voting/neighboring-tables.tex#L126) |  |  |

## 235 · Three candidates

[tex/demand/voting](../../tex/demand/voting)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [235.1](../../tex/demand/voting/majority-prices.tex#L9) | voting:linear | [proof 1](../../tex/demand/voting/majority-prices.tex#L21) |  |  |
| [235.2](../../tex/demand/voting/majority-prices.tex#L32) | voting:corner | [proof 1](../../tex/demand/voting/majority-prices.tex#L37) |  |  |
| [235.3](../../tex/demand/voting/majority-prices.tex#L77) | voting:offsets | [proof 1](../../tex/demand/voting/majority-prices.tex#L80) |  |  |
| [235.4](../../tex/demand/voting/majority-prices.tex#L118) | voting:price | [proof 1](../../tex/demand/voting/majority-prices.tex#L132) |  |  |

## 236 · Controls for the square test

[tex/demand/voting](../../tex/demand/voting)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [236.1](../../tex/demand/voting/comparison-tests.tex#L3) | neighbor:controls | [proof 1](../../tex/demand/voting/comparison-tests.tex#L9) |  |  |
| [236.2](../../tex/demand/voting/comparison-tests.tex#L24) | neighbor:hidden | [proof 1](../../tex/demand/voting/comparison-tests.tex#L35) |  |  |
| [236.3](../../tex/demand/voting/comparison-tests.tex#L50) | neighbor:plurality | [proof 1](../../tex/demand/voting/comparison-tests.tex#L63) |  |  |
| [236.4](../../tex/demand/voting/comparison-tests.tex#L93) | voting:small | [proof 1](../../tex/demand/voting/comparison-tests.tex#L98) |  | [check](../../checks/demand/voting/three_voters.py) |
