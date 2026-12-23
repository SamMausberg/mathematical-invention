# Geometry

[Subject map](../../README.md) · [Lean scope](../formal.md) · [Reading guide](../guide.md)

Numbers open statements. Proofs may be shared or split across files. Checks cover finite cases.


## 169 · Strict separation on the grid

[tex/geometry/hulls](../../tex/geometry/hulls)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [169.1](../../tex/geometry/hulls/grid-separation.tex#L10) | grid:cone | [proof 1](../../tex/geometry/hulls/grid-separation.tex#L20) |  |  |
| [169.2](../../tex/geometry/hulls/grid-separation.tex#L48) | grid:rows | [proof 1](../../tex/geometry/hulls/grid-separation.tex#L58) |  |  |
| [169.3](../../tex/geometry/hulls/grid-separation.tex#L64) | grid:weight | [proof 1](../../tex/geometry/hulls/grid-separation.tex#L73) |  |  |
| [169.4](../../tex/geometry/hulls/grid-separation.tex#L89) | grid:small | [proof 1](../../tex/geometry/hulls/grid-separation.tex#L96) |  |  |

## 170 · Accessible supporting lines

[tex/geometry/hulls](../../tex/geometry/hulls)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [170.1](../../tex/geometry/hulls/supporting-lines.tex#L3) | grid:width | [proof 1](../../tex/geometry/hulls/supporting-lines.tex#L9) |  |  |
| [170.2](../../tex/geometry/hulls/supporting-lines.tex#L67) | grid:bury | [proof 1](../../tex/geometry/hulls/supporting-lines.tex#L79) |  |  |

## 171 · How much of the hull is compulsory

[tex/geometry/hulls](../../tex/geometry/hulls)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [171.1](../../tex/geometry/hulls/compulsory-hull.tex#L3) | grid:limit | [proof 1](../../tex/geometry/hulls/compulsory-hull.tex#L8) |  |  |
| [171.2](../../tex/geometry/hulls/compulsory-hull.tex#L44) | grid:patterns | [proof 1](../../tex/geometry/hulls/compulsory-hull.tex#L54) |  |  |
| [171.3](../../tex/geometry/hulls/compulsory-hull.tex#L121) | grid:saturation | [proof 1](../../tex/geometry/hulls/compulsory-hull.tex#L130) |  |  |

## 186 · Counting mixed signed closures

[tex/geometry/hulls](../../tex/geometry/hulls)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [186.1](../../tex/geometry/hulls/signed-closures.tex#L11) | grid:primitive | [proof 1](../../tex/geometry/hulls/signed-closures.tex#L22) |  |  |
| [186.2](../../tex/geometry/hulls/signed-closures.tex#L40) | grid:mixed | [proof 1](../../tex/geometry/hulls/signed-closures.tex#L47) |  |  |

## 187 · Many hulls on a short list

[tex/geometry/hulls](../../tex/geometry/hulls)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [187.1](../../tex/geometry/hulls/hull-lists.tex#L3) | grid:list | [proof 1](../../tex/geometry/hulls/hull-lists.tex#L10) |  |  |
| [187.2](../../tex/geometry/hulls/hull-lists.tex#L67) | grid:extra | [proof 1](../../tex/geometry/hulls/hull-lists.tex#L73) |  |  |

## 204 · A moment of the hull counts

[tex/geometry/hulls](../../tex/geometry/hulls)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [204.1](../../tex/geometry/hulls/triangle-moments.tex#L7) | grid:moment | [proof 1](../../tex/geometry/hulls/triangle-moments.tex#L15) |  |  |

## 172 · Additions and replacement after a run

[tex/geometry/replacement](../../tex/geometry/replacement)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [172.1](../../tex/geometry/replacement/additions-after-runs.tex#L7) | grid:chambers | [proof 1](../../tex/geometry/replacement/additions-after-runs.tex#L12) |  |  |
| [172.2](../../tex/geometry/replacement/additions-after-runs.tex#L45) | grid:suffix | [proof 1](../../tex/geometry/replacement/additions-after-runs.tex#L53) |  |  |
| [172.3](../../tex/geometry/replacement/additions-after-runs.tex#L86) | grid:repeat | [proof 1](../../tex/geometry/replacement/additions-after-runs.tex#L100) |  |  |
| [172.4](../../tex/geometry/replacement/additions-after-runs.tex#L120) | grid:replace | [proof 1](../../tex/geometry/replacement/additions-after-runs.tex#L128) | [FirstWire.lower](../../MathematicalInvention/Geometry/Replacement/FirstWire.lean#L23) |  |

## 188 · The exact price of replacement

[tex/geometry/replacement](../../tex/geometry/replacement)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [188.1](../../tex/geometry/replacement/exact-replacement.tex#L8) | grid:threshold | [proof 1](../../tex/geometry/replacement/exact-replacement.tex#L17) |  | [check](../../checks/geometry/replacement/exact_replacement.py) |
| [188.2](../../tex/geometry/replacement/exact-replacement.tex#L37) | grid:shortlist | [proof 1](../../tex/geometry/replacement/exact-replacement.tex#L45) |  |  |
| [188.3](../../tex/geometry/replacement/exact-replacement.tex#L83) | grid:disjoint | [proof 1](../../tex/geometry/replacement/exact-replacement.tex#L91) |  |  |

## 189 · Cyclic omissions at prescribed lengths

[tex/geometry/replacement](../../tex/geometry/replacement)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [189.1](../../tex/geometry/replacement/cyclic-omissions.tex#L8) | grid:cycles | [proof 1](../../tex/geometry/replacement/cyclic-omissions.tex#L21) | [Resets.recover](../../MathematicalInvention/Geometry/Replacement/CyclicResets.lean#L52) |  |
| [189.2](../../tex/geometry/replacement/cyclic-omissions.tex#L60) | grid:corner | [proof 1](../../tex/geometry/replacement/cyclic-omissions.tex#L71) |  |  |

## 205 · Tests at a prescribed grid length

[tex/geometry/replacement](../../tex/geometry/replacement)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [205.1](../../tex/geometry/replacement/prescribed-lengths.tex#L3) | grid:locations | [proof 1](../../tex/geometry/replacement/prescribed-lengths.tex#L10) |  |  |
| [205.2](../../tex/geometry/replacement/prescribed-lengths.tex#L26) | grid:verifier | [proof 1](../../tex/geometry/replacement/prescribed-lengths.tex#L40) |  |  |
| [205.3](../../tex/geometry/replacement/prescribed-lengths.tex#L65) | grid:visits | [proof 1](../../tex/geometry/replacement/prescribed-lengths.tex#L78) |  |  |
| [205.4](../../tex/geometry/replacement/prescribed-lengths.tex#L100) | grid:limits | [proof 1](../../tex/geometry/replacement/prescribed-lengths.tex#L107) |  |  |
