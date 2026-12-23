# Circuits

[Subject map](../../README.md) · [Lean scope](../formal.md) · [Reading guide](../guide.md)

Numbers open statements. Proofs may be shared or split across files. Checks cover finite cases.


## 97 · Addition in binary circuits

[tex/circuits/addition](../../tex/circuits/addition)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [97.1](../../tex/circuits/addition/forcing-addition.tex#L25) | colors:calibration | [proof 1](../../tex/circuits/addition/forcing-addition.tex#L36) |  |  |
| [97.2](../../tex/circuits/addition/forcing-addition.tex#L50) | colors:matchings | [proof 1](../../tex/circuits/addition/forcing-addition.tex#L64) | [MatchingTables.addition](../../MathematicalInvention/Circuits/Addition/MatchingTables.lean#L48) |  |
| [97.3](../../tex/circuits/addition/forcing-addition.tex#L107) | colors:five | [proof 1](../../tex/circuits/addition/forcing-addition.tex#L113) |  |  |
| [97.4](../../tex/circuits/addition/forcing-addition.tex#L127) | colors:singleton | [proof 1](../../tex/circuits/addition/forcing-addition.tex#L132) |  |  |
| [97.5](../../tex/circuits/addition/forcing-addition.tex#L187) | colors:operation | [proof 1](../../tex/circuits/addition/forcing-addition.tex#L195) |  |  |
| [97.6](../../tex/circuits/addition/forcing-addition.tex#L250) | colors:recognition | [proof 1](../../tex/circuits/addition/forcing-addition.tex#L255) |  |  |

## 101 · The intermediate alphabet

[tex/circuits/addition](../../tex/circuits/addition)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [101.1](../../tex/circuits/addition/intermediate-alphabet.tex#L15) | width:separation | [proof 1](../../tex/circuits/addition/intermediate-alphabet.tex#L28) |  |  |
| [101.2](../../tex/circuits/addition/intermediate-alphabet.tex#L40) | width:growth | [proof 1](../../tex/circuits/addition/intermediate-alphabet.tex#L47) |  |  |
| [101.3](../../tex/circuits/addition/intermediate-alphabet.tex#L74) | width:blocks | [proof 1](../../tex/circuits/addition/intermediate-alphabet.tex#L81) |  |  |
| [101.4](../../tex/circuits/addition/intermediate-alphabet.tex#L106) | width:minimum | [proof 1](../../tex/circuits/addition/intermediate-alphabet.tex#L113) |  |  |
| [101.5](../../tex/circuits/addition/intermediate-alphabet.tex#L142) | width:fixed | [proof 1](../../tex/circuits/addition/intermediate-alphabet.tex#L150) |  |  |

## 102 · Common labels and removal of states

[tex/circuits/addition](../../tex/circuits/addition)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [102.1](../../tex/circuits/addition/state-removal.tex#L20) | width:shared | [proof 1](../../tex/circuits/addition/state-removal.tex#L34) | [SharedLabels.synchronize](../../MathematicalInvention/Circuits/Addition/SharedLabels.lean#L164) |  |
| [102.2](../../tex/circuits/addition/state-removal.tex#L52) | width:uniform | [proof 1](../../tex/circuits/addition/state-removal.tex#L61) |  |  |
| [102.3](../../tex/circuits/addition/state-removal.tex#L175) | width:terminal | [proof 1](../../tex/circuits/addition/state-removal.tex#L181) |  |  |

## 103 · Five colors

[tex/circuits/addition](../../tex/circuits/addition)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [103.1](../../tex/circuits/addition/five-colors.tex#L13) | five:minimum | [proof 1](../../tex/circuits/addition/five-colors.tex#L19) |  |  |
| [103.2](../../tex/circuits/addition/five-colors.tex#L55) | five:disjoint | [proof 1](../../tex/circuits/addition/five-colors.tex#L59) | [DisjointPairs.conflict](../../MathematicalInvention/Circuits/Addition/DisjointPairs.lean#L52) |  |
| [103.3](../../tex/circuits/addition/five-colors.tex#L68) | five:threshold | [proof 1](../../tex/circuits/addition/five-colors.tex#L75) |  |  |
| [103.4](../../tex/circuits/addition/five-colors.tex#L114) | five:nineteen | [proof 1](../../tex/circuits/addition/five-colors.tex#L119) |  | [check](../../checks/circuits/addition/five_colors.py) |
| [103.5](../../tex/circuits/addition/five-colors.tex#L175) | five:two | [proof 1](../../tex/circuits/addition/five-colors.tex#L183) |  |  |

## 115 · One copy of every color

[tex/circuits/addition](../../tex/circuits/addition)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [115.1](../../tex/circuits/addition/balanced-joins.tex#L18) | balanced:repair | [proof 1](../../tex/circuits/addition/balanced-joins.tex#L25) | [RowTranslations.identify](../../MathematicalInvention/Circuits/Addition/RowTranslations.lean#L34) |  |
| [115.2](../../tex/circuits/addition/balanced-joins.tex#L104) | balanced:counts | [proof 1](../../tex/circuits/addition/balanced-joins.tex#L119) |  |  |
| [115.3](../../tex/circuits/addition/balanced-joins.tex#L192) | balanced:joins | [proof 1](../../tex/circuits/addition/balanced-joins.tex#L203) | [JoinCells.addition](../../MathematicalInvention/Circuits/Addition/JoinCells.lean#L14) |  |
| [115.4](../../tex/circuits/addition/balanced-joins.tex#L231) | balanced:frequencies | [proof 1](../../tex/circuits/addition/balanced-joins.tex#L240) |  |  |

## 108 · Erasure rules

[tex/circuits/erasures](../../tex/circuits/erasures)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [108.1](../../tex/circuits/erasures/erasure-rules.tex#L17) | rules:quotient | [proof 1](../../tex/circuits/erasures/erasure-rules.tex#L34) |  |  |
| [108.2](../../tex/circuits/erasures/erasure-rules.tex#L55) | rules:switches | [proof 1](../../tex/circuits/erasures/erasure-rules.tex#L67) | [HiddenDifferences.separate](../../MathematicalInvention/Circuits/Erasures/HiddenDifferences.lean#L89) |  |
| [108.3](../../tex/circuits/erasures/erasure-rules.tex#L74) | rules:arithmetic | [proof 1](../../tex/circuits/erasures/erasure-rules.tex#L94) |  |  |

## 109 · Answers outside the erasure promise

[tex/circuits/erasures](../../tex/circuits/erasures)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [109.1](../../tex/circuits/erasures/off-promise-answers.tex#L15) | rules:exchange | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L23) | [BlockExchange.correct](../../MathematicalInvention/Circuits/Erasures/BlockExchange.lean#L42) |  |
| [109.2](../../tex/circuits/erasures/off-promise-answers.tex#L36) | rules:answers | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L45) |  |  |
| [109.3](../../tex/circuits/erasures/off-promise-answers.tex#L75) | rules:pairs | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L85) |  |  |
| [109.4](../../tex/circuits/erasures/off-promise-answers.tex#L97) | rules:distinguish | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L103) | [QuotientQueries.distinguish](../../MathematicalInvention/Circuits/Erasures/QuotientQueries.lean#L40) |  |
| [109.5](../../tex/circuits/erasures/off-promise-answers.tex#L115) | rules:persistent | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L122) |  |  |
| [109.6](../../tex/circuits/erasures/off-promise-answers.tex#L137) | rules:dense | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L152) |  |  |
| [109.7](../../tex/circuits/erasures/off-promise-answers.tex#L166) | rules:triple | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L173) |  |  |
| [109.8](../../tex/circuits/erasures/off-promise-answers.tex#L180) | rules:abcd | [proof 1](../../tex/circuits/erasures/off-promise-answers.tex#L189) | [FourNames.identify](../../MathematicalInvention/Circuits/Erasures/FourNames.lean#L62) |  |

## 110 · Cyclic and noncyclic erasure rules

[tex/circuits/erasures](../../tex/circuits/erasures)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [110.1](../../tex/circuits/erasures/cyclic-charges.tex#L3) | charges:block | [proof 1](../../tex/circuits/erasures/cyclic-charges.tex#L11) |  |  |
| [110.2](../../tex/circuits/erasures/cyclic-charges.tex#L34) | charges:five | [proof 1](../../tex/circuits/erasures/cyclic-charges.tex#L43) | [ChargeShifts.forced](../../MathematicalInvention/Circuits/Erasures/ChargeShifts.lean#L23) |  |
| [110.3](../../tex/circuits/erasures/cyclic-charges.tex#L145) | charges:last | [proof 1](../../tex/circuits/erasures/cyclic-charges.tex#L160) |  |  |
| [110.4](../../tex/circuits/erasures/cyclic-charges.tex#L212) | charges:six | [proof 1](../../tex/circuits/erasures/cyclic-charges.tex#L218) |  |  |
| [110.5](../../tex/circuits/erasures/cyclic-charges.tex#L229) | charges:nine | [proof 1](../../tex/circuits/erasures/cyclic-charges.tex#L245) |  |  |
| [110.6](../../tex/circuits/erasures/cyclic-charges.tex#L269) | charges:ambiguous | [proof 1](../../tex/circuits/erasures/cyclic-charges.tex#L273) |  |  |

## 98 · Answers outside the promise

[tex/circuits/prediction](../../tex/circuits/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [98.1](../../tex/circuits/prediction/off-promise-extension.tex#L10) | colors:count | [proof 1](../../tex/circuits/prediction/off-promise-extension.tex#L13) | [ForkCount.unaffected](../../MathematicalInvention/Circuits/Prediction/ForkCount.lean#L49) |  |
| [98.2](../../tex/circuits/prediction/off-promise-extension.tex#L29) | colors:latin | [proof 1](../../tex/circuits/prediction/off-promise-extension.tex#L34) |  |  |
| [98.3](../../tex/circuits/prediction/off-promise-extension.tex#L71) | colors:context | [proof 1](../../tex/circuits/prediction/off-promise-extension.tex#L80) |  |  |
| [98.4](../../tex/circuits/prediction/off-promise-extension.tex#L120) | colors:fibre | [proof 1](../../tex/circuits/prediction/off-promise-extension.tex#L125) | [FixedMessages.fibre](../../MathematicalInvention/Circuits/Prediction/FixedMessages.lean#L39) |  |
| [98.5](../../tex/circuits/prediction/off-promise-extension.tex#L161) | colors:extension | [proof 1](../../tex/circuits/prediction/off-promise-extension.tex#L174) |  |  |

## 104 · Incompatible additions

[tex/circuits/prediction](../../tex/circuits/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [104.1](../../tex/circuits/prediction/incompatible-laws.tex#L3) | width:word | [proof 1](../../tex/circuits/prediction/incompatible-laws.tex#L9) | [SwitchingLaws.collision](../../MathematicalInvention/Circuits/Prediction/SwitchingLaws.lean#L15) |  |
| [104.2](../../tex/circuits/prediction/incompatible-laws.tex#L14) | width:switch | [proof 1](../../tex/circuits/prediction/incompatible-laws.tex#L21) |  |  |
| [104.3](../../tex/circuits/prediction/incompatible-laws.tex#L57) | width:ninth | [proof 1](../../tex/circuits/prediction/incompatible-laws.tex#L62) |  |  |
| [104.4](../../tex/circuits/prediction/incompatible-laws.tex#L81) | width:small | [proof 1](../../tex/circuits/prediction/incompatible-laws.tex#L90) |  |  |

## 111 · Prediction outside the cancellation promise

[tex/circuits/prediction](../../tex/circuits/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [111.1](../../tex/circuits/prediction/hidden-order.tex#L10) | prediction:universal | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L18) |  |  |
| [111.2](../../tex/circuits/prediction/hidden-order.tex#L46) | prediction:sample | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L57) |  |  |
| [111.3](../../tex/circuits/prediction/hidden-order.tex#L123) | prediction:blocks | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L141) |  |  |
| [111.4](../../tex/circuits/prediction/hidden-order.tex#L183) | prediction:sums | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L188) |  |  |
| [111.5](../../tex/circuits/prediction/hidden-order.tex#L195) | prediction:packed | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L205) |  |  |

## 112 · Predicting from a hidden order

[tex/circuits/prediction](../../tex/circuits/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [112.1](../../tex/circuits/prediction/hidden-order.tex#L242) | prediction:threshold | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L402) |  |  |
| [112.2](../../tex/circuits/prediction/hidden-order.tex#L252) | prediction:critical | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L402) |  |  |
| [112.3](../../tex/circuits/prediction/hidden-order.tex#L267) | prediction:none | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L497) |  |  |
| [112.4](../../tex/circuits/prediction/hidden-order.tex#L271) | prediction:partition | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L277) |  |  |
| [112.5](../../tex/circuits/prediction/hidden-order.tex#L359) | prediction:counts | [proof 1](../../tex/circuits/prediction/hidden-order.tex#L374) |  |  |

## 116 · Prediction on shuffled words

[tex/circuits/prediction](../../tex/circuits/prediction)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [116.1](../../tex/circuits/prediction/shuffled-words.tex#L8) | shuffle:relative | [proof 1](../../tex/circuits/prediction/shuffled-words.tex#L23) |  |  |
| [116.2](../../tex/circuits/prediction/shuffled-words.tex#L39) | shuffle:bias | [proof 1](../../tex/circuits/prediction/shuffled-words.tex#L50) |  |  |
| [116.3](../../tex/circuits/prediction/shuffled-words.tex#L90) | shuffle:four | [proof 1](../../tex/circuits/prediction/shuffled-words.tex#L110) |  |  |
| [116.4](../../tex/circuits/prediction/shuffled-words.tex#L129) | shuffle:prefix | [proof 1](../../tex/circuits/prediction/shuffled-words.tex#L138) |  |  |

## 99 · Errors and sharpness for color circuits

[tex/circuits/stability](../../tex/circuits/stability)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [99.1](../../tex/circuits/stability/sharp-errors.tex#L5) | colors:errors | [proof 1](../../tex/circuits/stability/sharp-errors.tex#L14) |  |  |
| [99.2](../../tex/circuits/stability/sharp-errors.tex#L74) | colors:random | [proof 1](../../tex/circuits/stability/sharp-errors.tex#L79) |  |  |
| [99.3](../../tex/circuits/stability/sharp-errors.tex#L84) | colors:sharp | [proof 1](../../tex/circuits/stability/sharp-errors.tex#L90) |  |  |
| [99.4](../../tex/circuits/stability/sharp-errors.tex#L100) | colors:hidden | [proof 1](../../tex/circuits/stability/sharp-errors.tex#L108) |  |  |
| [99.5](../../tex/circuits/stability/sharp-errors.tex#L119) | colors:four | [proof 1](../../tex/circuits/stability/sharp-errors.tex#L123) |  |  |
| [99.6](../../tex/circuits/stability/sharp-errors.tex#L140) | colors:flag | [proof 1](../../tex/circuits/stability/sharp-errors.tex#L145) |  |  |
| [99.7](../../tex/circuits/stability/sharp-errors.tex#L156) | colors:boundary | open |  |  |

## 105 · Stability of color addition

[tex/circuits/stability](../../tex/circuits/stability)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [105.1](../../tex/circuits/stability/stable-addition.tex#L10) | stability:law | [proof 1](../../tex/circuits/stability/stable-addition.tex#L259) |  |  |
| [105.2](../../tex/circuits/stability/stable-addition.tex#L33) | stability:sampling | [proof 1](../../tex/circuits/stability/stable-addition.tex#L51) |  |  |
| [105.3](../../tex/circuits/stability/stable-addition.tex#L103) | stability:centralizer | [proof 1](../../tex/circuits/stability/stable-addition.tex#L119) |  |  |
| [105.4](../../tex/circuits/stability/stable-addition.tex#L186) | stability:five | [proof 1](../../tex/circuits/stability/stable-addition.tex#L209) |  |  |
| [105.5](../../tex/circuits/stability/stable-addition.tex#L470) | stability:random | [proof 1](../../tex/circuits/stability/stable-addition.tex#L477) |  |  |
| [105.6](../../tex/circuits/stability/stable-addition.tex#L483) | stability:identify | [proof 1](../../tex/circuits/stability/stable-addition.tex#L491) | [TripleSums.four](../../MathematicalInvention/Circuits/Stability/TripleSums.lean#L24) |  |
| [105.7](../../tex/circuits/stability/stable-addition.tex#L500) | stability:affine | [proof 1](../../tex/circuits/stability/stable-addition.tex#L512) |  |  |
| [105.8](../../tex/circuits/stability/stable-addition.tex#L538) | stability:wires | [proof 1](../../tex/circuits/stability/stable-addition.tex#L544) |  |  |
| [105.9](../../tex/circuits/stability/stable-addition.tex#L568) | stability:origin | [proof 1](../../tex/circuits/stability/stable-addition.tex#L575) |  |  |
| [105.10](../../tex/circuits/stability/stable-addition.tex#L595) | stability:collisions | [proof 1](../../tex/circuits/stability/stable-addition.tex#L599) |  |  |

## 106 · Forcing addition by legal examples

[tex/circuits/stability](../../tex/circuits/stability)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [106.1](../../tex/circuits/stability/legal-examples.tex#L15) | examples:blocks | [proof 1](../../tex/circuits/stability/legal-examples.tex#L31) |  |  |
| [106.2](../../tex/circuits/stability/legal-examples.tex#L66) | examples:positions | [proof 1](../../tex/circuits/stability/legal-examples.tex#L70) |  |  |
| [106.3](../../tex/circuits/stability/legal-examples.tex#L79) | examples:support | [proof 1](../../tex/circuits/stability/legal-examples.tex#L84) |  |  |
| [106.4](../../tex/circuits/stability/legal-examples.tex#L106) | examples:translations | [proof 1](../../tex/circuits/stability/legal-examples.tex#L114) | [TranslatedJoin.complete](../../MathematicalInvention/Circuits/Stability/TranslatedJoin.lean#L20) |  |
| [106.5](../../tex/circuits/stability/legal-examples.tex#L120) | examples:interpolation | [proof 1](../../tex/circuits/stability/legal-examples.tex#L130) |  |  |
| [106.6](../../tex/circuits/stability/legal-examples.tex#L179) | examples:batches | [proof 1](../../tex/circuits/stability/legal-examples.tex#L186) |  |  |
| [106.7](../../tex/circuits/stability/legal-examples.tex#L218) | examples:five | [proof 1](../../tex/circuits/stability/legal-examples.tex#L228) |  | [check](../../checks/circuits/stability/legal_examples.py) |

## 107 · Uniform legal samples

[tex/circuits/stability](../../tex/circuits/stability)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [107.1](../../tex/circuits/stability/legal-examples.tex#L296) | examples:atoms | [proof 1](../../tex/circuits/stability/legal-examples.tex#L302) |  |  |
| [107.2](../../tex/circuits/stability/legal-examples.tex#L310) | examples:error | [proof 1](../../tex/circuits/stability/legal-examples.tex#L315) |  |  |
| [107.3](../../tex/circuits/stability/legal-examples.tex#L366) | examples:random | [proof 1](../../tex/circuits/stability/legal-examples.tex#L379) |  |  |
| [107.4](../../tex/circuits/stability/legal-examples.tex#L483) | examples:deliberate | [proof 1](../../tex/circuits/stability/legal-examples.tex#L495) |  |  |
| [107.5](../../tex/circuits/stability/legal-examples.tex#L510) | examples:linear | open |  |  |

## 113 · Testing addition with errors

[tex/circuits/stability](../../tex/circuits/stability)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [113.1](../../tex/circuits/stability/noisy-evidence.tex#L12) | evidence:sample | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L23) |  |  |
| [113.2](../../tex/circuits/stability/noisy-evidence.tex#L44) | evidence:cells | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L51) | [TwoCells.alternating](../../MathematicalInvention/Circuits/Stability/TwoCells.lean#L18) |  |
| [113.3](../../tex/circuits/stability/noisy-evidence.tex#L56) | evidence:binary | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L68) |  |  |
| [113.4](../../tex/circuits/stability/noisy-evidence.tex#L155) | evidence:ignored | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L160) |  |  |

## 114 · Fitting prescribed examples

[tex/circuits/stability](../../tex/circuits/stability)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [114.1](../../tex/circuits/stability/noisy-evidence.tex#L184) | evidence:lookup | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L189) |  |  |
| [114.2](../../tex/circuits/stability/noisy-evidence.tex#L228) | evidence:partition | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L239) |  |  |
| [114.3](../../tex/circuits/stability/noisy-evidence.tex#L353) | evidence:groups | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L368) |  |  |
| [114.4](../../tex/circuits/stability/noisy-evidence.tex#L399) | evidence:correction | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L419) |  |  |
| [114.5](../../tex/circuits/stability/noisy-evidence.tex#L459) | evidence:half | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L479) |  |  |
| [114.6](../../tex/circuits/stability/noisy-evidence.tex#L513) | evidence:sublinear | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L518) |  |  |
| [114.7](../../tex/circuits/stability/noisy-evidence.tex#L532) | evidence:carry | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L544) |  |  |
| [114.8](../../tex/circuits/stability/noisy-evidence.tex#L604) | evidence:orders | [proof 1](../../tex/circuits/stability/noisy-evidence.tex#L618) |  |  |
| [114.9](../../tex/circuits/stability/noisy-evidence.tex#L627) | evidence:budget | open |  |  |
