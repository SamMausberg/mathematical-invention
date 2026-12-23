# Reversible

[Subject map](../../README.md) · [Lean scope](../formal.md) · [Reading guide](../guide.md)

Numbers open statements. Proofs may be shared or split across files. Checks cover finite cases.


## 243 · Two reversible answers and one symbol

[tex/reversible/cuts](../../tex/reversible/cuts)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [243.1](../../tex/reversible/cuts/optimal-records.tex#L20) | cuts:exact | [proof 1](../../tex/reversible/cuts/optimal-records.tex#L33) |  |  |
| [243.2](../../tex/reversible/cuts/optimal-records.tex#L66) | cuts:overlap | [proof 1](../../tex/reversible/cuts/optimal-records.tex#L71) | [OverlapLaw.overlap](../../MathematicalInvention/Reversible/Cuts/OverlapLaw.lean#L13) |  |
| [243.3](../../tex/reversible/cuts/optimal-records.tex#L95) | cuts:coherent | [proof 1](../../tex/reversible/cuts/optimal-records.tex#L106) |  |  |

## 244 · A sharp inverse for many cuts

[tex/reversible/cuts](../../tex/reversible/cuts)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [244.1](../../tex/reversible/cuts/sharp-inverse.tex#L6) | core:pair | [proof 1](../../tex/reversible/cuts/sharp-inverse.tex#L10) |  |  |
| [244.2](../../tex/reversible/cuts/sharp-inverse.tex#L27) | core:allocations | [proof 1](../../tex/reversible/cuts/sharp-inverse.tex#L41) | [AllocationRing.membership](../../MathematicalInvention/Reversible/Cuts/AllocationRing.lean#L66) | [check](../../checks/reversible/cuts/exceptional_blocks.py) |
| [244.3](../../tex/reversible/cuts/sharp-inverse.tex#L59) | core:sharp | [proof 1](../../tex/reversible/cuts/sharp-inverse.tex#L69) | [Deficit.sharp](../../MathematicalInvention/Reversible/Cuts/Deficit.lean#L23) | [check](../../checks/reversible/cuts/exceptional_blocks.py) |
| [244.4](../../tex/reversible/cuts/sharp-inverse.tex#L101) | core:detect | [proof 1](../../tex/reversible/cuts/sharp-inverse.tex#L108) |  |  |

## 262 · The easiest balanced record

[tex/reversible/prices](../../tex/reversible/prices)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [262.1](../../tex/reversible/prices/balanced-records.tex#L15) | price:cube | [proof 1](../../tex/reversible/prices/balanced-records.tex#L20) |  |  |
| [262.2](../../tex/reversible/prices/balanced-records.tex#L43) | price:jump | [proof 1](../../tex/reversible/prices/balanced-records.tex#L55) |  |  |
| [262.3](../../tex/reversible/prices/balanced-records.tex#L144) | price:ordered | [proof 1](../../tex/reversible/prices/balanced-records.tex#L149) |  |  |

## 263 · Identical cuts with different transition prices

[tex/reversible/prices](../../tex/reversible/prices)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [263.1](../../tex/reversible/prices/quadratic-transition.tex#L12) | price:leaf | [proof 1](../../tex/reversible/prices/quadratic-transition.tex#L29) |  |  |
| [263.2](../../tex/reversible/prices/quadratic-transition.tex#L61) | price:images | [proof 1](../../tex/reversible/prices/quadratic-transition.tex#L68) |  |  |
| [263.3](../../tex/reversible/prices/quadratic-transition.tex#L81) | price:transition | [proof 1](../../tex/reversible/prices/quadratic-transition.tex#L97) |  |  |

## 264 · Exceptional positions and finer prices

[tex/reversible/prices](../../tex/reversible/prices)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [264.1](../../tex/reversible/prices/exceptional-sets.tex#L3) | price:abundant | [proof 1](../../tex/reversible/prices/exceptional-sets.tex#L21) |  |  |
| [264.2](../../tex/reversible/prices/exceptional-sets.tex#L91) | price:sixteen | [proof 1](../../tex/reversible/prices/exceptional-sets.tex#L102) |  | [check](../../checks/reversible/prices/sixteen_slots.py) |

## 256 · Independent answers at one split

[tex/reversible/slack](../../tex/reversible/slack)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [256.1](../../tex/reversible/slack/independent-labels.tex#L8) | slack:laws | [proof 1](../../tex/reversible/slack/independent-labels.tex#L25) |  |  |
| [256.2](../../tex/reversible/slack/independent-labels.tex#L64) | slack:universal | [proof 1](../../tex/reversible/slack/independent-labels.tex#L78) |  |  |

## 257 · Possibilities at a word

[tex/reversible/slack](../../tex/reversible/slack)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [257.1](../../tex/reversible/slack/persistent-values.tex#L11) | slack:persist | [proof 1](../../tex/reversible/slack/persistent-values.tex#L21) |  | [check](../../checks/reversible/slack/common_labels.py) |

## 258 · One numbering for the whole family

[tex/reversible/slack](../../tex/reversible/slack)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [258.1](../../tex/reversible/slack/common-label.tex#L3) | slack:number | [proof 1](../../tex/reversible/slack/common-label.tex#L10) |  | [check](../../checks/reversible/slack/common_labels.py) |
| [258.2](../../tex/reversible/slack/common-label.tex#L66) | slack:bank | [proof 1](../../tex/reversible/slack/common-label.tex#L80) |  |  |

## 259 · Why a bounded bank fails

[tex/reversible/slack](../../tex/reversible/slack)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [259.1](../../tex/reversible/slack/reverse-recovery.tex#L16) | slack:reverse | [proof 1](../../tex/reversible/slack/reverse-recovery.tex#L28) |  | [check](../../checks/reversible/slack/common_labels.py) |
| [259.2](../../tex/reversible/slack/reverse-recovery.tex#L91) | slack:least | [proof 1](../../tex/reversible/slack/reverse-recovery.tex#L98) |  |  |
| [259.3](../../tex/reversible/slack/reverse-recovery.tex#L116) | slack:trit | [proof 1](../../tex/reversible/slack/reverse-recovery.tex#L128) |  | [check](../../checks/reversible/slack/common_labels.py) |

## 260 · Counting different solutions

[tex/reversible/slack](../../tex/reversible/slack)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [260.1](../../tex/reversible/slack/counting-records.tex#L9) | slack:count | [proof 1](../../tex/reversible/slack/counting-records.tex#L22) |  |  |
| [260.2](../../tex/reversible/slack/counting-records.tex#L75) | slack:tests | [proof 1](../../tex/reversible/slack/counting-records.tex#L89) |  |  |

## 261 · Arithmetic after two sets of probes

[tex/reversible/slack](../../tex/reversible/slack)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [261.1](../../tex/reversible/slack/two-stage-inverse.tex#L3) | slack:inverse | [proof 1](../../tex/reversible/slack/two-stage-inverse.tex#L15) |  |  |
| [261.2](../../tex/reversible/slack/two-stage-inverse.tex#L105) | slack:switches | [proof 1](../../tex/reversible/slack/two-stage-inverse.tex#L111) |  | [check](../../checks/reversible/cuts/exceptional_blocks.py) |

## 245 · Transferring one optimum to another

[tex/reversible/transfer](../../tex/reversible/transfer)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [245.1](../../tex/reversible/transfer/latin-partitions.tex#L10) | transfer:price | [proof 1](../../tex/reversible/transfer/latin-partitions.tex#L22) | [ProbePrice.priceLower](../../MathematicalInvention/Reversible/Transfer/ProbePrice.lean#L71) |  |
| [245.2](../../tex/reversible/transfer/latin-partitions.tex#L54) | transfer:graph | [proof 1](../../tex/reversible/transfer/latin-partitions.tex#L62) | [LatinGraph.graph](../../MathematicalInvention/Reversible/Transfer/LatinGraph.lean#L55) |  |
| [245.3](../../tex/reversible/transfer/latin-partitions.tex#L72) | transfer:regular | [proof 1](../../tex/reversible/transfer/latin-partitions.tex#L81) | [RegularAction.uniqueShift](../../MathematicalInvention/Reversible/Transfer/RegularAction.lean#L25) |  |
| [245.4](../../tex/reversible/transfer/latin-partitions.tex#L98) | transfer:crossing | [proof 1](../../tex/reversible/transfer/latin-partitions.tex#L103) |  | [check](../../checks/reversible/transfer/group_actions.py) |

## 246 · What an exchange detects

[tex/reversible/transfer](../../tex/reversible/transfer)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [246.1](../../tex/reversible/transfer/balanced-exchanges.tex#L7) | transfer:all | [proof 1](../../tex/reversible/transfer/balanced-exchanges.tex#L14) |  |  |
| [246.2](../../tex/reversible/transfer/balanced-exchanges.tex#L29) | transfer:balanced | [proof 1](../../tex/reversible/transfer/balanced-exchanges.tex#L45) |  | [check](../../checks/reversible/transfer/latin_prices.py) |
| [246.3](../../tex/reversible/transfer/balanced-exchanges.tex#L55) | transfer:four | [proof 1](../../tex/reversible/transfer/balanced-exchanges.tex#L62) |  | [check](../../checks/reversible/transfer/latin_prices.py) |
| [246.4](../../tex/reversible/transfer/balanced-exchanges.tex#L67) | transfer:fixed | [proof 1](../../tex/reversible/transfer/balanced-exchanges.tex#L82) |  | [check](../../checks/reversible/transfer/group_actions.py) |
