# Routing

[Subject map](../../README.md) · [Lean scope](../formal.md) · [Reading guide](../guide.md)

Numbers open statements. Proofs may be shared or split across files. Checks cover finite cases.


## 53 · Planar rigidity and boundary estimates

[tex/routing/circulation](../../tex/routing/circulation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [53.1](../../tex/routing/circulation/planar-rigidity.tex#L3) | planar:profile | [proof 1](../../tex/routing/circulation/planar-rigidity.tex#L18) |  |  |
| [53.2](../../tex/routing/circulation/planar-rigidity.tex#L65) | planar:winding | [proof 1](../../tex/routing/circulation/planar-rigidity.tex#L75) |  |  |
| [53.3](../../tex/routing/circulation/planar-rigidity.tex#L99) | planar:electrical | [proof 1](../../tex/routing/circulation/planar-rigidity.tex#L122) |  |  |
| [53.4](../../tex/routing/circulation/planar-rigidity.tex#L176) | planar:box | [proof 1](../../tex/routing/circulation/planar-rigidity.tex#L182) |  |  |
| [53.5](../../tex/routing/circulation/planar-rigidity.tex#L306) | planar:single | [proof 1](../../tex/routing/circulation/planar-rigidity.tex#L336) |  |  |
| [53.6](../../tex/routing/circulation/planar-rigidity.tex#L454) | planar:oscillation | [proof 1](../../tex/routing/circulation/planar-rigidity.tex#L460) |  |  |

## 54 · Radial fields and circulation in three dimensions

[tex/routing/circulation](../../tex/routing/circulation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [54.1](../../tex/routing/circulation/cubic-radial-bounds.tex#L27) | cubic:calibration | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L36) | [RadialVariation.calibration](../../MathematicalInvention/Routing/Circulation/RadialVariation.lean#L107) |  |
| [54.2](../../tex/routing/circulation/cubic-radial-bounds.tex#L42) | cubic:equality | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L51) | [RadialVariation.equality](../../MathematicalInvention/Routing/Circulation/RadialVariation.lean#L63) |  |
| [54.3](../../tex/routing/circulation/cubic-radial-bounds.tex#L58) | cubic:radial | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L72) |  | [check](../../checks/routing/circulation/cubic_radial_bounds.py) |
| [54.4](../../tex/routing/circulation/cubic-radial-bounds.tex#L169) | cubic:upper | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L174) |  | [check](../../checks/routing/circulation/cubic_radial_bounds.py) |
| [54.5](../../tex/routing/circulation/cubic-radial-bounds.tex#L276) | cubic:observable | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L292) |  |  |
| [54.6](../../tex/routing/circulation/cubic-radial-bounds.tex#L324) | cubic:lower | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L327) |  | [check](../../checks/routing/circulation/cubic_radial_bounds.py) |
| [54.7](../../tex/routing/circulation/cubic-radial-bounds.tex#L449) | cubic:approximation | [proof 1](../../tex/routing/circulation/cubic-radial-bounds.tex#L465) |  |  |
| [54.8](../../tex/routing/circulation/answer-statistic.tex#L3) | cubic:finite | [proof 1](../../tex/routing/circulation/answer-statistic.tex#L25) |  |  |
| [54.9](../../tex/routing/circulation/answer-statistic.tex#L66) | cubic:fourier | [proof 1](../../tex/routing/circulation/answer-statistic.tex#L76) |  |  |

## 55 · Dependence on dimension

[tex/routing/circulation](../../tex/routing/circulation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [55.1](../../tex/routing/circulation/dimension-bounds.tex#L3) | dimension:ordered | [proof 1](../../tex/routing/circulation/dimension-bounds.tex#L16) |  |  |
| [55.2](../../tex/routing/circulation/dimension-bounds.tex#L86) | dimension:limit | [proof 1](../../tex/routing/circulation/dimension-bounds.tex#L95) |  |  |

## 66 · Circulation under changes of norm

[tex/routing/circulation](../../tex/routing/circulation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [66.1](../../tex/routing/circulation/changes-of-norm.tex#L29) | transition:threshold | [proof 1](../../tex/routing/circulation/changes-of-norm.tex#L43) |  |  |
| [66.2](../../tex/routing/circulation/changes-of-norm.tex#L86) | transition:rate | [proof 1](../../tex/routing/circulation/changes-of-norm.tex#L96) |  |  |
| [66.3](../../tex/routing/circulation/changes-of-norm.tex#L195) | transition:smooth | [proof 1](../../tex/routing/circulation/changes-of-norm.tex#L224) |  |  |
| [66.4](../../tex/routing/circulation/changes-of-norm.tex#L302) | transition:sixth | [proof 1](../../tex/routing/circulation/changes-of-norm.tex#L312) |  | [check](../../checks/routing/circulation/changes_of_norm.py) |
| [66.5](../../tex/routing/circulation/changes-of-norm.tex#L334) | transition:powers | [proof 1](../../tex/routing/circulation/changes-of-norm.tex#L341) |  |  |
| [66.6](../../tex/routing/circulation/changes-of-norm.tex#L419) | transition:harmonic | [proof 1](../../tex/routing/circulation/changes-of-norm.tex#L458) |  | [check](../../checks/routing/circulation/changes_of_norm.py) |

## 79 · Circulation tests on one square

[tex/routing/circulation](../../tex/routing/circulation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [79.1](../../tex/routing/circulation/square-tests.tex#L12) | tilecodes:signs | [proof 1](../../tex/routing/circulation/square-tests.tex#L22) |  |  |
| [79.2](../../tex/routing/circulation/square-tests.tex#L40) | tilecodes:crossings | [proof 1](../../tex/routing/circulation/square-tests.tex#L52) |  |  |
| [79.3](../../tex/routing/circulation/square-tests.tex#L90) | tilecodes:physical | [proof 1](../../tex/routing/circulation/square-tests.tex#L101) |  |  |
| [79.4](../../tex/routing/circulation/square-tests.tex#L153) | tilecodes:intersection | [proof 1](../../tex/routing/circulation/square-tests.tex#L167) |  |  |

## 50 · Local comparisons and routing

[tex/routing/comparisons](../../tex/routing/comparisons)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [50.1](../../tex/routing/comparisons/local-comparisons.tex#L34) | routing:projection | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L50) |  |  |
| [50.2](../../tex/routing/comparisons/local-comparisons.tex#L68) | routing:nonlinear | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L76) |  |  |
| [50.3](../../tex/routing/comparisons/local-comparisons.tex#L99) | routing:energy | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L110) |  |  |
| [50.4](../../tex/routing/comparisons/local-comparisons.tex#L123) | routing:divergence | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L130) |  |  |
| [50.5](../../tex/routing/comparisons/local-comparisons.tex#L146) | routing:annulus | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L161) |  |  |
| [50.6](../../tex/routing/comparisons/local-comparisons.tex#L179) | routing:transfer | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L198) |  |  |
| [50.7](../../tex/routing/comparisons/local-comparisons.tex#L246) | routing:profiles | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L261) |  |  |
| [50.8](../../tex/routing/comparisons/local-comparisons.tex#L284) | routing:filter | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L305) |  |  |
| [50.9](../../tex/routing/comparisons/local-comparisons.tex#L350) | routing:rank | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L367) |  |  |
| [50.10](../../tex/routing/comparisons/local-comparisons.tex#L383) | routing:moments | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L391) |  |  |
| [50.11](../../tex/routing/comparisons/local-comparisons.tex#L409) | routing:threshold | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L416) |  |  |
| [50.12](../../tex/routing/comparisons/local-comparisons.tex#L451) | routing:dependent | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L456) |  |  |
| [50.13](../../tex/routing/comparisons/local-comparisons.tex#L462) | routing:components | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L472) |  |  |
| [50.14](../../tex/routing/comparisons/local-comparisons.tex#L484) | routing:weighted | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L491) |  |  |
| [50.15](../../tex/routing/comparisons/local-comparisons.tex#L512) | routing:stencils | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L620) |  |  |
| [50.16](../../tex/routing/comparisons/local-comparisons.tex#L523) | routing:local | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L528) |  |  |
| [50.17](../../tex/routing/comparisons/local-comparisons.tex#L687) | routing:sign | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L695) |  |  |
| [50.18](../../tex/routing/comparisons/local-comparisons.tex#L714) | routing:otherzeros | [proof 1](../../tex/routing/comparisons/local-comparisons.tex#L727) |  |  |
| [50.19](../../tex/routing/comparisons/comparison-rank.tex#L6) | routing:factor | [proof 1](../../tex/routing/comparisons/comparison-rank.tex#L10) | [ComparisonRank.factorization_iff](../../MathematicalInvention/Routing/Comparisons/ComparisonRank.lean#L96) |  |
| [50.20](../../tex/routing/comparisons/comparison-rank.tex#L17) | routing:active | [proof 1](../../tex/routing/comparisons/comparison-rank.tex#L26) | [ComparisonRank.squares_iff](../../MathematicalInvention/Routing/Comparisons/ComparisonRank.lean#L139) |  |
| [50.21](../../tex/routing/comparisons/comparison-rank.tex#L33) | routing:exceptional | [proof 1](../../tex/routing/comparisons/comparison-rank.tex#L42) |  |  |
| [50.22](../../tex/routing/comparisons/comparison-rank.tex#L54) | routing:copies | [proof 1](../../tex/routing/comparisons/comparison-rank.tex#L61) |  |  |

## 51 · Precision of square comparisons

[tex/routing/comparisons](../../tex/routing/comparisons)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [51.1](../../tex/routing/comparisons/square-precision.tex#L12) | precision:order | [proof 1](../../tex/routing/comparisons/square-precision.tex#L21) |  |  |
| [51.2](../../tex/routing/comparisons/square-precision.tex#L57) | precision:cubic | [proof 1](../../tex/routing/comparisons/square-precision.tex#L66) |  |  |
| [51.3](../../tex/routing/comparisons/square-precision.tex#L179) | precision:profiles | [proof 1](../../tex/routing/comparisons/square-precision.tex#L188) |  |  |

## 65 · Sparse comparisons of elementary answers

[tex/routing/comparisons](../../tex/routing/comparisons)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [65.1](../../tex/routing/comparisons/sparse-comparisons.tex#L12) | sparse:comparisons | [proof 1](../../tex/routing/comparisons/sparse-comparisons.tex#L38) |  |  |
| [65.2](../../tex/routing/comparisons/sparse-comparisons.tex#L138) | sparse:ternary | [proof 1](../../tex/routing/comparisons/sparse-comparisons.tex#L143) |  |  |
| [65.3](../../tex/routing/comparisons/sparse-comparisons.tex#L187) | sparse:plane | [proof 1](../../tex/routing/comparisons/sparse-comparisons.tex#L196) |  |  |

## 71 · Point pairs with prescribed comparisons

[tex/routing/comparisons](../../tex/routing/comparisons)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [71.1](../../tex/routing/comparisons/point-comparisons.tex#L28) | moves:counts | [proof 1](../../tex/routing/comparisons/point-comparisons.tex#L44) |  |  |
| [71.2](../../tex/routing/comparisons/point-comparisons.tex#L67) | moves:price | [proof 1](../../tex/routing/comparisons/point-comparisons.tex#L82) |  |  |

## 78 · Small intersections of two demand spaces

[tex/routing/comparisons](../../tex/routing/comparisons)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [78.1](../../tex/routing/comparisons/demand-intersections.tex#L15) | shared:dimensions | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L476) |  |  |
| [78.2](../../tex/routing/comparisons/demand-intersections.tex#L31) | shared:testing | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L47) |  |  |
| [78.3](../../tex/routing/comparisons/demand-intersections.tex#L157) | shared:branches | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L172) |  |  |
| [78.4](../../tex/routing/comparisons/demand-intersections.tex#L191) | shared:partial | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L210) |  |  |
| [78.5](../../tex/routing/comparisons/demand-intersections.tex#L242) | shared:score | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L252) |  |  |
| [78.6](../../tex/routing/comparisons/demand-intersections.tex#L279) | shared:tiles | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L302) |  |  |
| [78.7](../../tex/routing/comparisons/demand-intersections.tex#L336) | shared:code | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L351) |  |  |
| [78.8](../../tex/routing/comparisons/demand-intersections.tex#L459) | shared:elementary | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L470) |  |  |
| [78.9](../../tex/routing/comparisons/demand-intersections.tex#L489) | shared:counts | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L506) |  |  |
| [78.10](../../tex/routing/comparisons/demand-intersections.tex#L514) | shared:list | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L528) |  |  |
| [78.11](../../tex/routing/comparisons/demand-intersections.tex#L556) | shared:stable | [proof 1](../../tex/routing/comparisons/demand-intersections.tex#L567) |  |  |

## 50 · Local comparisons and routing

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [50.23](../../tex/routing/extensions/section-restrictions.tex#L9) | routing:price | [proof 1](../../tex/routing/extensions/section-restrictions.tex#L21) |  |  |

## 56 · Prices of prescribed linear maps

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [56.1](../../tex/routing/extensions/prescribed-map-costs.tex#L17) | prices:dual | [proof 1](../../tex/routing/extensions/prescribed-map-costs.tex#L39) |  |  |
| [56.2](../../tex/routing/extensions/prescribed-map-costs.tex#L64) | prices:distance | [proof 1](../../tex/routing/extensions/prescribed-map-costs.tex#L85) |  |  |
| [56.3](../../tex/routing/extensions/prescribed-map-costs.tex#L121) | prices:pressure | [proof 1](../../tex/routing/extensions/prescribed-map-costs.tex#L139) |  |  |

## 63 · Revision before extension

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [63.1](../../tex/routing/extensions/revision-cost.tex#L7) | revision:mixture | [proof 1](../../tex/routing/extensions/revision-cost.tex#L12) | [Revision.mixture](../../MathematicalInvention/Routing/Extensions/Revision.lean#L47) |  |
| [63.2](../../tex/routing/extensions/revision-cost.tex#L17) | revision:opposite | [proof 1](../../tex/routing/extensions/revision-cost.tex#L21) | [Revision.opposite](../../MathematicalInvention/Routing/Extensions/Revision.lean#L61) |  |
| [63.3](../../tex/routing/extensions/revision-cost.tex#L25) | revision:diagonal | [proof 1](../../tex/routing/extensions/revision-cost.tex#L33) | [Revision.diagonal](../../MathematicalInvention/Routing/Extensions/Revision.lean#L96) |  |
| [63.4](../../tex/routing/extensions/revision-cost.tex#L39) | revision:radius | [proof 1](../../tex/routing/extensions/revision-cost.tex#L56) |  |  |
| [63.5](../../tex/routing/extensions/revision-cost.tex#L78) | revision:parabola | [proof 1](../../tex/routing/extensions/revision-cost.tex#L96) |  |  |
| [63.6](../../tex/routing/extensions/revision-cost.tex#L157) | revision:scale | [proof 1](../../tex/routing/extensions/revision-cost.tex#L165) |  |  |

## 64 · Extending prescribed answers

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [64.1](../../tex/routing/extensions/prescribed-answers.tex#L3) | preservation:correction | [proof 1](../../tex/routing/extensions/prescribed-answers.tex#L12) | [PrescribedAnswers.correction](../../MathematicalInvention/Routing/Extensions/PrescribedAnswers.lean#L28) |  |
| [64.2](../../tex/routing/extensions/prescribed-answers.tex#L16) | preservation:mean | [proof 1](../../tex/routing/extensions/prescribed-answers.tex#L23) | [PrescribedAnswers.mean_bound](../../MathematicalInvention/Routing/Extensions/PrescribedAnswers.lean#L106) |  |
| [64.3](../../tex/routing/extensions/prescribed-answers.tex#L28) | preservation:overwrite | [proof 1](../../tex/routing/extensions/prescribed-answers.tex#L47) |  |  |
| [64.4](../../tex/routing/extensions/prescribed-answers.tex#L98) | preservation:slack | [proof 1](../../tex/routing/extensions/prescribed-answers.tex#L103) |  |  |

## 69 · Extensions on a subdivided torus

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [69.1](../../tex/routing/extensions/subdivided-torus.tex#L40) | futures:rigidity | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L49) |  |  |
| [69.2](../../tex/routing/extensions/subdivided-torus.tex#L100) | futures:data | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L111) |  |  |
| [69.3](../../tex/routing/extensions/subdivided-torus.tex#L126) | futures:rounding | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L151) |  |  |
| [69.4](../../tex/routing/extensions/subdivided-torus.tex#L177) | futures:interval | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L199) |  |  |
| [69.5](../../tex/routing/extensions/subdivided-torus.tex#L237) | futures:pair | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L252) |  |  |
| [69.6](../../tex/routing/extensions/subdivided-torus.tex#L269) | futures:splitting | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L282) |  |  |
| [69.7](../../tex/routing/extensions/subdivided-torus.tex#L325) | futures:squares | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L350) |  |  |
| [69.8](../../tex/routing/extensions/subdivided-torus.tex#L366) | futures:boxes | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L377) |  |  |
| [69.9](../../tex/routing/extensions/subdivided-torus.tex#L402) | futures:basis | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L411) |  |  |
| [69.10](../../tex/routing/extensions/subdivided-torus.tex#L464) | futures:blocks | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L476) |  |  |
| [69.11](../../tex/routing/extensions/subdivided-torus.tex#L504) | futures:stability | [proof 1](../../tex/routing/extensions/subdivided-torus.tex#L518) |  |  |

## 74 · Extension costs from a quotient

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [74.1](../../tex/routing/extensions/quotient-histories.tex#L18) | alternatives:groups | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L37) |  |  |
| [74.2](../../tex/routing/extensions/quotient-histories.tex#L65) | alternatives:repair | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L70) | [SectionRepair.repair](../../MathematicalInvention/Routing/Extensions/SectionRepair.lean#L29) |  |
| [74.3](../../tex/routing/extensions/quotient-histories.tex#L74) | alternatives:enforce | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L80) | [SectionRepair.enforce](../../MathematicalInvention/Routing/Extensions/SectionRepair.lean#L67) |  |
| [74.4](../../tex/routing/extensions/quotient-histories.tex#L84) | alternatives:prediction | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L102) |  |  |
| [74.5](../../tex/routing/extensions/quotient-histories.tex#L117) | alternatives:dual | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L131) |  |  |
| [74.6](../../tex/routing/extensions/quotient-histories.tex#L151) | alternatives:observation | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L154) |  |  |
| [74.7](../../tex/routing/extensions/quotient-histories.tex#L174) | alternatives:failure | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L179) |  |  |

## 75 · Shared parameters in a transportation graph

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [75.1](../../tex/routing/extensions/quotient-histories.tex#L242) | alternatives:terminals | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L262) |  |  |
| [75.2](../../tex/routing/extensions/quotient-histories.tex#L306) | alternatives:fields | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L325) |  |  |
| [75.3](../../tex/routing/extensions/quotient-histories.tex#L349) | alternatives:tests | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L370) |  |  |
| [75.4](../../tex/routing/extensions/quotient-histories.tex#L421) | alternatives:allcuts | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L434) |  |  |

## 76 · Diagonal data and the number of choices

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [76.1](../../tex/routing/extensions/quotient-histories.tex#L465) | alternatives:diagonal | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L479) |  |  |
| [76.2](../../tex/routing/extensions/quotient-histories.tex#L494) | alternatives:reconstruction | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L501) |  |  |
| [76.3](../../tex/routing/extensions/quotient-histories.tex#L522) | alternatives:selection | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L544) |  |  |
| [76.4](../../tex/routing/extensions/quotient-histories.tex#L574) | alternatives:information | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L595) |  |  |

## 77 · Synthesis of histories

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [77.1](../../tex/routing/extensions/quotient-histories.tex#L649) | alternatives:slack | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L659) |  |  |
| [77.2](../../tex/routing/extensions/quotient-histories.tex#L708) | alternatives:library | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L729) |  |  |
| [77.3](../../tex/routing/extensions/quotient-histories.tex#L777) | alternatives:polynomials | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L789) |  |  |
| [77.4](../../tex/routing/extensions/quotient-histories.tex#L892) | alternatives:degree | [proof 1](../../tex/routing/extensions/quotient-histories.tex#L918) |  |  |

## 89 · Enforcement on a quotient of a sum space

[tex/routing/extensions](../../tex/routing/extensions)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [89.1](../../tex/routing/extensions/quotient-enforcement.tex#L21) | robustness:signs | [proof 1](../../tex/routing/extensions/quotient-enforcement.tex#L31) |  |  |
| [89.2](../../tex/routing/extensions/quotient-enforcement.tex#L69) | robustness:coarse | [proof 1](../../tex/routing/extensions/quotient-enforcement.tex#L92) |  |  |
| [89.3](../../tex/routing/extensions/quotient-enforcement.tex#L142) | robustness:coarse-width | [proof 1](../../tex/routing/extensions/quotient-enforcement.tex#L148) |  |  |

## 50 · Local comparisons and routing

[tex/routing/fourier](../../tex/routing/fourier)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [50.24](../../tex/routing/fourier/coordinate-demands.tex#L12) | routing:fourier | [proof 1](../../tex/routing/fourier/coordinate-demands.tex#L21) |  |  |
| [50.25](../../tex/routing/fourier/coordinate-demands.tex#L113) | routing:angular | [proof 1](../../tex/routing/fourier/coordinate-demands.tex#L130) |  |  |

## 58 · Fourier approximation on gradients

[tex/routing/fourier](../../tex/routing/fourier)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [58.1](../../tex/routing/fourier/gradient-approximation.tex#L12) | gradients:nets | [proof 1](../../tex/routing/fourier/gradient-approximation.tex#L27) |  |  |
| [58.2](../../tex/routing/fourier/gradient-approximation.tex#L39) | gradients:curves | [proof 1](../../tex/routing/fourier/gradient-approximation.tex#L64) |  |  |
| [58.3](../../tex/routing/fourier/gradient-approximation.tex#L173) | gradients:polar | [proof 1](../../tex/routing/fourier/gradient-approximation.tex#L201) |  |  |

## 59 · Planar Fourier demands

[tex/routing/fourier](../../tex/routing/fourier)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [59.1](../../tex/routing/fourier/planar-sampling.tex#L25) | design:noise | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L36) |  |  |
| [59.2](../../tex/routing/fourier/planar-sampling.tex#L143) | design:independent | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L170) |  |  |
| [59.3](../../tex/routing/fourier/planar-sampling.tex#L321) | design:centres | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L333) |  |  |
| [59.4](../../tex/routing/fourier/planar-sampling.tex#L360) | design:rows | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L376) |  |  |
| [59.5](../../tex/routing/fourier/planar-sampling.tex#L482) | design:transfer | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L500) |  |  |
| [59.6](../../tex/routing/fourier/planar-sampling.tex#L525) | design:pressure | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L531) |  |  |
| [59.7](../../tex/routing/fourier/planar-sampling.tex#L588) | design:localization | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L601) |  |  |
| [59.8](../../tex/routing/fourier/planar-sampling.tex#L646) | design:coupling | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L663) |  |  |
| [59.9](../../tex/routing/fourier/planar-sampling.tex#L716) | design:recovery | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L745) |  |  |
| [59.10](../../tex/routing/fourier/planar-sampling.tex#L860) | design:realization | [proof 1](../../tex/routing/fourier/planar-sampling.tex#L870) |  |  |

## 70 · Choice of a history

[tex/routing/histories](../../tex/routing/histories)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [70.1](../../tex/routing/histories/history-choice.tex#L17) | foresight:interval | [proof 1](../../tex/routing/histories/history-choice.tex#L26) |  |  |
| [70.2](../../tex/routing/histories/history-choice.tex#L42) | foresight:chain | [proof 1](../../tex/routing/histories/history-choice.tex#L53) | [Menus.chain](../../MathematicalInvention/Routing/Histories/Menus.lean#L45) |  |
| [70.3](../../tex/routing/histories/history-choice.tex#L60) | foresight:menu | [proof 1](../../tex/routing/histories/history-choice.tex#L78) |  |  |
| [70.4](../../tex/routing/histories/history-choice.tex#L97) | foresight:weights | [proof 1](../../tex/routing/histories/history-choice.tex#L105) | [Menus.balance](../../MathematicalInvention/Routing/Histories/Menus.lean#L122) |  |
| [70.5](../../tex/routing/histories/history-choice.tex#L112) | foresight:signal | [proof 1](../../tex/routing/histories/history-choice.tex#L128) |  |  |
| [70.6](../../tex/routing/histories/history-choice.tex#L154) | foresight:expected | [proof 1](../../tex/routing/histories/history-choice.tex#L173) |  |  |

## 81 · Advance information on the square torus

[tex/routing/histories](../../tex/routing/histories)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [81.1](../../tex/routing/histories/square-torus.tex#L11) | gridinfo:law | [proof 1](../../tex/routing/histories/square-torus.tex#L85) |  |  |
| [81.2](../../tex/routing/histories/square-torus.tex#L34) | gridinfo:repeat | [proof 1](../../tex/routing/histories/square-torus.tex#L54) |  |  |
| [81.3](../../tex/routing/histories/square-torus.tex#L141) | gridinfo:margins | [proof 1](../../tex/routing/histories/square-torus.tex#L148) | [CommonMargins.many](../../MathematicalInvention/Routing/Histories/CommonMargins.lean#L60) |  |
| [81.4](../../tex/routing/histories/square-torus.tex#L152) | gridinfo:excess | [proof 1](../../tex/routing/histories/square-torus.tex#L169) |  |  |
| [81.5](../../tex/routing/histories/square-torus.tex#L218) | gridinfo:dimension | [proof 1](../../tex/routing/histories/square-torus.tex#L228) |  |  |

## 52 · Measurements at intermediate scales

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [52.1](../../tex/routing/measurements/intermediate-scales.tex#L22) | windows:limits | [proof 1](../../tex/routing/measurements/intermediate-scales.tex#L41) |  |  |
| [52.2](../../tex/routing/measurements/intermediate-scales.tex#L140) | windows:measure | [proof 1](../../tex/routing/measurements/intermediate-scales.tex#L153) |  |  |

## 57 · Matrix norms and measurements

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [57.1](../../tex/routing/measurements/matrix-norms.tex#L17) | norms:full | [proof 1](../../tex/routing/measurements/matrix-norms.tex#L27) |  |  |
| [57.2](../../tex/routing/measurements/matrix-norms.tex#L62) | norms:uniform | [proof 1](../../tex/routing/measurements/matrix-norms.tex#L66) |  |  |
| [57.3](../../tex/routing/measurements/matrix-norms.tex#L83) | norms:recovery | [proof 1](../../tex/routing/measurements/matrix-norms.tex#L104) |  |  |
| [57.4](../../tex/routing/measurements/matrix-norms.tex#L130) | norms:rounding | [proof 1](../../tex/routing/measurements/matrix-norms.tex#L142) |  |  |

## 60 · Local prices and the distribution of load

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [60.1](../../tex/routing/measurements/local-load.tex#L19) | information:tree | [proof 1](../../tex/routing/measurements/local-load.tex#L29) |  |  |
| [60.2](../../tex/routing/measurements/local-load.tex#L76) | information:mixture | [proof 1](../../tex/routing/measurements/local-load.tex#L83) |  |  |
| [60.3](../../tex/routing/measurements/local-load.tex#L158) | information:comparison | [proof 1](../../tex/routing/measurements/local-load.tex#L169) |  |  |
| [60.4](../../tex/routing/measurements/local-load.tex#L187) | information:entropy | [proof 1](../../tex/routing/measurements/local-load.tex#L211) |  |  |
| [60.5](../../tex/routing/measurements/local-load.tex#L243) | information:local | [proof 1](../../tex/routing/measurements/local-load.tex#L251) |  |  |
| [60.6](../../tex/routing/measurements/local-load.tex#L285) | information:cotype | [proof 1](../../tex/routing/measurements/local-load.tex#L295) |  |  |
| [60.7](../../tex/routing/measurements/local-load.tex#L343) | information:fourier | [proof 1](../../tex/routing/measurements/local-load.tex#L352) |  |  |
| [60.8](../../tex/routing/measurements/local-load.tex#L398) | information:bands | [proof 1](../../tex/routing/measurements/local-load.tex#L423) |  |  |
| [60.9](../../tex/routing/measurements/local-load.tex#L554) | information:dipoles | [proof 1](../../tex/routing/measurements/local-load.tex#L572) |  |  |

## 61 · The number of prescribed demands

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [61.1](../../tex/routing/measurements/demand-counts.tex#L10) | counts:dimensions | [proof 1](../../tex/routing/measurements/demand-counts.tex#L30) |  |  |
| [61.2](../../tex/routing/measurements/demand-counts.tex#L55) | counts:detector | [proof 1](../../tex/routing/measurements/demand-counts.tex#L61) |  |  |

## 62 · Measurements of local maps

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [62.1](../../tex/routing/measurements/local-maps.tex#L7) | measurements:bounded | [proof 1](../../tex/routing/measurements/local-maps.tex#L19) |  |  |
| [62.2](../../tex/routing/measurements/local-maps.tex#L59) | measurements:tests | [proof 1](../../tex/routing/measurements/local-maps.tex#L69) |  |  |
| [62.3](../../tex/routing/measurements/local-maps.tex#L75) | measurements:distribution | [proof 1](../../tex/routing/measurements/local-maps.tex#L89) |  |  |
| [62.4](../../tex/routing/measurements/local-maps.tex#L154) | measurements:lacunary | [proof 1](../../tex/routing/measurements/local-maps.tex#L159) |  |  |
| [62.5](../../tex/routing/measurements/local-maps.tex#L197) | measurements:thin | [proof 1](../../tex/routing/measurements/local-maps.tex#L201) |  |  |

## 90 · Local terminal demands

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [90.1](../../tex/routing/measurements/terminal-demands.tex#L18) | locality:columns | [proof 1](../../tex/routing/measurements/terminal-demands.tex#L26) |  |  |
| [90.2](../../tex/routing/measurements/terminal-demands.tex#L44) | locality:mass | [proof 1](../../tex/routing/measurements/terminal-demands.tex#L62) |  |  |
| [90.3](../../tex/routing/measurements/terminal-demands.tex#L120) | locality:comparison | [proof 1](../../tex/routing/measurements/terminal-demands.tex#L135) |  |  |
| [90.4](../../tex/routing/measurements/terminal-demands.tex#L184) | locality:excess | [proof 1](../../tex/routing/measurements/terminal-demands.tex#L194) |  |  |
| [90.5](../../tex/routing/measurements/terminal-demands.tex#L261) | locality:width | [proof 1](../../tex/routing/measurements/terminal-demands.tex#L274) |  |  |

## 91 · Spanning lists of local demands

[tex/routing/measurements](../../tex/routing/measurements)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [91.1](../../tex/routing/measurements/spanning-lists.tex#L8) | locality:inverse | [proof 1](../../tex/routing/measurements/spanning-lists.tex#L17) | [Omissions.inverse](../../MathematicalInvention/Routing/Measurements/Omissions.lean#L87) |  |
| [91.2](../../tex/routing/measurements/spanning-lists.tex#L84) | locality:paths | [proof 1](../../tex/routing/measurements/spanning-lists.tex#L105) |  |  |
| [91.3](../../tex/routing/measurements/spanning-lists.tex#L175) | locality:four | [proof 1](../../tex/routing/measurements/spanning-lists.tex#L192) |  |  |
| [91.4](../../tex/routing/measurements/spanning-lists.tex#L257) | locality:projection | [proof 1](../../tex/routing/measurements/spanning-lists.tex#L263) |  |  |
| [91.5](../../tex/routing/measurements/spanning-lists.tex#L306) | locality:encoding | [proof 1](../../tex/routing/measurements/spanning-lists.tex#L317) |  |  |
| [91.6](../../tex/routing/measurements/spanning-lists.tex#L412) | locality:gap | open |  |  |

## 67 · Approximate factorization through a boundary

[tex/routing/sections](../../tex/routing/sections)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [67.1](../../tex/routing/sections/boundary-factorization.tex#L7) | selection:kernel | [proof 1](../../tex/routing/sections/boundary-factorization.tex#L11) | [Selection.kernel_bound](../../MathematicalInvention/Routing/Sections/BoundaryFactorization.lean#L37) |  |
| [67.2](../../tex/routing/sections/boundary-factorization.tex#L17) | selection:factor | [proof 1](../../tex/routing/sections/boundary-factorization.tex#L24) | [Selection.factor](../../MathematicalInvention/Routing/Sections/BoundaryFactorization.lean#L82) |  |

## 68 · Selection under an extension bound

[tex/routing/sections](../../tex/routing/sections)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [68.1](../../tex/routing/sections/bounded-extension.tex#L20) | selection:blocks | [proof 1](../../tex/routing/sections/bounded-extension.tex#L29) |  |  |
| [68.2](../../tex/routing/sections/bounded-extension.tex#L55) | selection:signs | [proof 1](../../tex/routing/sections/bounded-extension.tex#L70) |  |  |
| [68.3](../../tex/routing/sections/bounded-extension.tex#L152) | selection:local | [proof 1](../../tex/routing/sections/bounded-extension.tex#L161) |  |  |
| [68.4](../../tex/routing/sections/bounded-extension.tex#L215) | selection:transfer | [proof 1](../../tex/routing/sections/bounded-extension.tex#L236) |  |  |
| [68.5](../../tex/routing/sections/bounded-extension.tex#L286) | selection:excess | [proof 1](../../tex/routing/sections/bounded-extension.tex#L307) |  |  |
| [68.6](../../tex/routing/sections/bounded-extension.tex#L327) | selection:budget | [proof 1](../../tex/routing/sections/bounded-extension.tex#L355) |  |  |
| [68.7](../../tex/routing/sections/bounded-extension.tex#L379) | selection:revision | [proof 1](../../tex/routing/sections/bounded-extension.tex#L401) |  |  |
| [68.8](../../tex/routing/sections/bounded-extension.tex#L418) | selection:scales | [proof 1](../../tex/routing/sections/bounded-extension.tex#L432) |  |  |
| [68.9](../../tex/routing/sections/bounded-extension.tex#L438) | selection:fourier | open |  |  |

## 80 · Approximating sections on a graph

[tex/routing/sections](../../tex/routing/sections)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [80.1](../../tex/routing/sections/graph-approximation.tex#L11) | separators:chain | [proof 1](../../tex/routing/sections/graph-approximation.tex#L19) | [Multiscale.chain](../../MathematicalInvention/Routing/Sections/Multiscale.lean#L27) |  |
| [80.2](../../tex/routing/sections/graph-approximation.tex#L36) | separators:bound | [proof 1](../../tex/routing/sections/graph-approximation.tex#L49) |  |  |
| [80.3](../../tex/routing/sections/graph-approximation.tex#L73) | separators:sum | [proof 1](../../tex/routing/sections/graph-approximation.tex#L80) | [Multiscale.geometric](../../MathematicalInvention/Routing/Sections/Multiscale.lean#L72) |  |
| [80.4](../../tex/routing/sections/graph-approximation.tex#L84) | separators:torus | [proof 1](../../tex/routing/sections/graph-approximation.tex#L101) |  |  |
| [80.5](../../tex/routing/sections/graph-approximation.tex#L143) | separators:vary | [proof 1](../../tex/routing/sections/graph-approximation.tex#L150) |  |  |

## 87 · Sections with an enlarged norm bound

[tex/routing/sections](../../tex/routing/sections)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [87.1](../../tex/routing/sections/norm-slack.tex#L21) | robustness:repair | [proof 1](../../tex/routing/sections/norm-slack.tex#L48) |  |  |
| [87.2](../../tex/routing/sections/norm-slack.tex#L96) | robustness:coordinates | [proof 1](../../tex/routing/sections/norm-slack.tex#L110) |  |  |
| [87.3](../../tex/routing/sections/norm-slack.tex#L133) | robustness:mesh | [proof 1](../../tex/routing/sections/norm-slack.tex#L148) |  |  |
| [87.4](../../tex/routing/sections/norm-slack.tex#L168) | robustness:squares | [proof 1](../../tex/routing/sections/norm-slack.tex#L186) |  |  |
| [87.5](../../tex/routing/sections/norm-slack.tex#L202) | robustness:readings | [proof 1](../../tex/routing/sections/norm-slack.tex#L219) |  |  |
| [87.6](../../tex/routing/sections/norm-slack.tex#L237) | robustness:oscillation | [proof 1](../../tex/routing/sections/norm-slack.tex#L249) |  |  |
| [87.7](../../tex/routing/sections/norm-slack.tex#L274) | robustness:plateau | [proof 1](../../tex/routing/sections/norm-slack.tex#L302) |  |  |
| [87.8](../../tex/routing/sections/norm-slack.tex#L342) | robustness:cost | [proof 1](../../tex/routing/sections/norm-slack.tex#L356) |  |  |
| [87.9](../../tex/routing/sections/norm-slack.tex#L395) | robustness:signed | [proof 1](../../tex/routing/sections/norm-slack.tex#L401) | [SignedReadings.simultaneous](../../MathematicalInvention/Routing/Sections/SignedReadings.lean#L24) |  |
| [87.10](../../tex/routing/sections/norm-slack.tex#L405) | robustness:transfer | [proof 1](../../tex/routing/sections/norm-slack.tex#L420) |  |  |
| [87.11](../../tex/routing/sections/norm-slack.tex#L439) | robustness:remote | [proof 1](../../tex/routing/sections/norm-slack.tex#L458) |  |  |
| [87.12](../../tex/routing/sections/norm-slack.tex#L475) | robustness:individual | [proof 1](../../tex/routing/sections/norm-slack.tex#L483) |  |  |

## 88 · Information with an enlarged norm bound

[tex/routing/sections](../../tex/routing/sections)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [88.1](../../tex/routing/sections/measurements-with-slack.tex#L26) | robustness:entropy | [proof 1](../../tex/routing/sections/measurements-with-slack.tex#L35) |  |  |
| [88.2](../../tex/routing/sections/measurements-with-slack.tex#L52) | robustness:continuous | [proof 1](../../tex/routing/sections/measurements-with-slack.tex#L58) |  |  |
| [88.3](../../tex/routing/sections/measurements-with-slack.tex#L71) | robustness:operations | [proof 1](../../tex/routing/sections/measurements-with-slack.tex#L83) |  |  |
| [88.4](../../tex/routing/sections/measurements-with-slack.tex#L104) | robustness:width | [proof 1](../../tex/routing/sections/measurements-with-slack.tex#L127) |  |  |
| [88.5](../../tex/routing/sections/measurements-with-slack.tex#L229) | robustness:synthesis | [proof 1](../../tex/routing/sections/measurements-with-slack.tex#L238) |  |  |

## 72 · Transportation of sign sums

[tex/routing/signs](../../tex/routing/signs)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [72.1](../../tex/routing/signs/transport-work.tex#L33) | work:signs | [proof 1](../../tex/routing/signs/transport-work.tex#L43) |  |  |
| [72.2](../../tex/routing/signs/transport-work.tex#L72) | work:deletion | [proof 1](../../tex/routing/signs/transport-work.tex#L85) |  |  |
| [72.3](../../tex/routing/signs/transport-work.tex#L124) | work:entropy | [proof 1](../../tex/routing/signs/transport-work.tex#L130) |  |  |
| [72.4](../../tex/routing/signs/transport-work.tex#L137) | work:dimension | [proof 1](../../tex/routing/signs/transport-work.tex#L153) |  |  |
| [72.5](../../tex/routing/signs/transport-work.tex#L181) | work:tail | [proof 1](../../tex/routing/signs/transport-work.tex#L187) |  |  |
| [72.6](../../tex/routing/signs/transport-work.tex#L258) | work:concentration | [proof 1](../../tex/routing/signs/transport-work.tex#L280) |  |  |

## 73 · Sign sums and local lifting

[tex/routing/signs](../../tex/routing/signs)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [73.1](../../tex/routing/signs/local-lifting.tex#L8) | signs:bounds | [proof 1](../../tex/routing/signs/local-lifting.tex#L16) |  |  |
| [73.2](../../tex/routing/signs/local-lifting.tex#L38) | signs:cotype | [proof 1](../../tex/routing/signs/local-lifting.tex#L54) |  |  |
| [73.3](../../tex/routing/signs/local-lifting.tex#L82) | signs:pair | [proof 1](../../tex/routing/signs/local-lifting.tex#L89) | [PairBounds.pair](../../MathematicalInvention/Routing/Signs/PairBounds.lean#L51) |  |
| [73.4](../../tex/routing/signs/local-lifting.tex#L96) | signs:degrees | [proof 1](../../tex/routing/signs/local-lifting.tex#L114) |  |  |
| [73.5](../../tex/routing/signs/local-lifting.tex#L155) | signs:five | [proof 1](../../tex/routing/signs/local-lifting.tex#L163) |  |  |
| [73.6](../../tex/routing/signs/local-lifting.tex#L190) | signs:four | [proof 1](../../tex/routing/signs/local-lifting.tex#L201) |  |  |
| [73.7](../../tex/routing/signs/local-lifting.tex#L232) | signs:square | [proof 1](../../tex/routing/signs/local-lifting.tex#L239) |  |  |
| [73.8](../../tex/routing/signs/local-lifting.tex#L292) | signs:dimension | [proof 1](../../tex/routing/signs/local-lifting.tex#L298) |  |  |
| [73.9](../../tex/routing/signs/local-lifting.tex#L330) | signs:compression | [proof 1](../../tex/routing/signs/local-lifting.tex#L338) |  |  |

## 82 · Cubes in transportation spaces

[tex/routing/signs](../../tex/routing/signs)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [82.1](../../tex/routing/signs/transport-cubes.tex#L20) | metriccubes:three | [proof 1](../../tex/routing/signs/transport-cubes.tex#L32) |  |  |
| [82.2](../../tex/routing/signs/transport-cubes.tex#L95) | metriccubes:support | [proof 1](../../tex/routing/signs/transport-cubes.tex#L102) |  |  |
| [82.3](../../tex/routing/signs/transport-cubes.tex#L145) | metriccubes:measures | [proof 1](../../tex/routing/signs/transport-cubes.tex#L149) |  |  |
| [82.4](../../tex/routing/signs/transport-cubes.tex#L177) | metriccubes:dual | [proof 1](../../tex/routing/signs/transport-cubes.tex#L194) |  |  |
| [82.5](../../tex/routing/signs/transport-cubes.tex#L226) | metriccubes:relations | [proof 1](../../tex/routing/signs/transport-cubes.tex#L244) |  |  |
| [82.6](../../tex/routing/signs/transport-cubes.tex#L257) | metriccubes:halving | [proof 1](../../tex/routing/signs/transport-cubes.tex#L269) | [SiteRemoval.halving](../../MathematicalInvention/Routing/Signs/SiteRemoval.lean#L31) |  |
| [82.7](../../tex/routing/signs/transport-cubes.tex#L274) | metriccubes:sites | [proof 1](../../tex/routing/signs/transport-cubes.tex#L300) |  |  |

## 83 · Comparison of sign transports

[tex/routing/signs](../../tex/routing/signs)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [83.1](../../tex/routing/signs/transport-cubes.tex#L385) | metriccubes:criterion | [proof 1](../../tex/routing/signs/transport-cubes.tex#L389) |  |  |
| [83.2](../../tex/routing/signs/transport-cubes.tex#L421) | metriccubes:arcs | [proof 1](../../tex/routing/signs/transport-cubes.tex#L443) |  |  |
| [83.3](../../tex/routing/signs/transport-cubes.tex#L535) | metriccubes:pairs | [proof 1](../../tex/routing/signs/transport-cubes.tex#L548) |  |  |
| [83.4](../../tex/routing/signs/transport-cubes.tex#L566) | metriccubes:manhattan | [proof 1](../../tex/routing/signs/transport-cubes.tex#L571) |  |  |
| [83.5](../../tex/routing/signs/transport-cubes.tex#L605) | metriccubes:polygons | [proof 1](../../tex/routing/signs/transport-cubes.tex#L629) |  |  |
| [83.6](../../tex/routing/signs/transport-cubes.tex#L700) | metriccubes:zoom | [proof 1](../../tex/routing/signs/transport-cubes.tex#L711) |  |  |
| [83.7](../../tex/routing/signs/transport-cubes.tex#L722) | metriccubes:consequences | [proof 1](../../tex/routing/signs/transport-cubes.tex#L740) |  |  |
