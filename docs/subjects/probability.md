# Probability

[Subject map](../../README.md) · [Lean scope](../formal.md) · [Reading guide](../guide.md)

Numbers open statements. Proofs may be shared or split across files. Checks cover finite cases.


## 15 · Pairwise optimal couplings

[tex/probability/couplings](../../tex/probability/couplings)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [15.1](../../tex/probability/couplings/pairwise-optima.tex#L10) | coupling:two | [proof 1](../../tex/probability/couplings/pairwise-optima.tex#L25) |  |  |
| [15.2](../../tex/probability/couplings/pairwise-optima.tex#L55) | coupling:finite | [proof 1](../../tex/probability/couplings/pairwise-optima.tex#L61) |  |  |

## 16 · Couplings of spanning trees

[tex/probability/couplings](../../tex/probability/couplings)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [16.1](../../tex/probability/couplings/spanning-trees.tex#L16) | later:diamond | [proof 1](../../tex/probability/couplings/spanning-trees.tex#L31) |  |  |
| [16.2](../../tex/probability/couplings/spanning-trees.tex#L70) | later:power | [proof 1](../../tex/probability/couplings/spanning-trees.tex#L76) |  |  |

## 43 · Connectivity of the six-cycle

[tex/probability/percolation](../../tex/probability/percolation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [43.1](../../tex/probability/percolation/six-cycle.tex#L11) | cycle:moments | [proof 1](../../tex/probability/percolation/six-cycle.tex#L15) | [InclusionMoments.factor](../../MathematicalInvention/Probability/Percolation/InclusionMoments.lean#L65) |  |
| [43.2](../../tex/probability/percolation/six-cycle.tex#L27) | cycle:paths | [proof 1](../../tex/probability/percolation/six-cycle.tex#L30) | [SixCycle.twoPaths](../../MathematicalInvention/Probability/Percolation/SixCycle.lean#L41) |  |
| [43.3](../../tex/probability/percolation/six-cycle.tex#L42) | cycle:positive | [proof 1](../../tex/probability/percolation/six-cycle.tex#L48) | [SixCycle.positive](../../MathematicalInvention/Probability/Percolation/SixCycle.lean#L202) |  |
| [43.4](../../tex/probability/percolation/six-cycle.tex#L79) | cycle:answer | [proof 1](../../tex/probability/percolation/six-cycle.tex#L85) |  |  |
| [43.5](../../tex/probability/percolation/six-cycle.tex#L102) | cycle:arcs | [proof 1](../../tex/probability/percolation/six-cycle.tex#L109) |  |  |
| [43.6](../../tex/probability/percolation/six-cycle.tex#L142) | cycle:minima | [proof 1](../../tex/probability/percolation/six-cycle.tex#L161) |  |  |
| [43.7](../../tex/probability/percolation/six-cycle.tex#L341) | cycle:price | [proof 1](../../tex/probability/percolation/six-cycle.tex#L345) |  |  |
| [43.8](../../tex/probability/percolation/six-cycle.tex#L351) | cycle:transversal | [proof 1](../../tex/probability/percolation/six-cycle.tex#L359) |  |  |

## 44 · Connectivity of the hypercube

[tex/probability/percolation](../../tex/probability/percolation)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [44.1](../../tex/probability/percolation/hypercube-connectivity.tex#L18) | cubes:main | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L27) |  |  |
| [44.2](../../tex/probability/percolation/hypercube-connectivity.tex#L65) | cubes:moments | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L80) |  |  |
| [44.3](../../tex/probability/percolation/hypercube-connectivity.tex#L148) | cubes:three | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L164) |  | [check](../../checks/probability/percolation/hypercube_connectivity.py) |
| [44.4](../../tex/probability/percolation/hypercube-connectivity.tex#L298) | cubes:orbit | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L304) |  |  |
| [44.5](../../tex/probability/percolation/hypercube-connectivity.tex#L341) | cubes:join | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L352) |  |  |
| [44.6](../../tex/probability/percolation/hypercube-connectivity.tex#L405) | cubes:induction | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L411) |  |  |
| [44.7](../../tex/probability/percolation/hypercube-connectivity.tex#L434) | cubes:cuts | [proof 1](../../tex/probability/percolation/hypercube-connectivity.tex#L451) |  |  |

## 10 · Substitution in a fixed mixture

[tex/probability/records](../../tex/probability/records)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [10.1](../../tex/probability/records/panel-exchange.tex#L10) | mix:invariant | [proof 1](../../tex/probability/records/panel-exchange.tex#L15) |  |  |
| [10.2](../../tex/probability/records/panel-exchange.tex#L46) | mix:exchange | [proof 1](../../tex/probability/records/panel-exchange.tex#L58) |  |  |
| [10.3](../../tex/probability/records/panel-exchange.tex#L76) | mix:finite | [proof 1](../../tex/probability/records/panel-exchange.tex#L86) |  |  |

## 36 · Comparison of records

[tex/probability/records](../../tex/probability/records)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [36.1](../../tex/probability/records/record-comparison.tex#L19) | records:marks | [proof 1](../../tex/probability/records/record-comparison.tex#L29) | [Records.comparison_iff](../../MathematicalInvention/Probability/Records/RecordComparison.lean#L51) |  |
| [36.2](../../tex/probability/records/record-comparison.tex#L37) | records:witnesses | [proof 1](../../tex/probability/records/record-comparison.tex#L45) | [Records.pointwise_iff](../../MathematicalInvention/Probability/Records/RecordComparison.lean#L76) |  |
| [36.3](../../tex/probability/records/record-comparison.tex#L55) | records:laws | [proof 1](../../tex/probability/records/record-comparison.tex#L72) |  |  |

## 37 · Independent experiments

[tex/probability/records](../../tex/probability/records)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [37.1](../../tex/probability/records/independent-records.tex#L12) | records:matching | [proof 1](../../tex/probability/records/independent-records.tex#L27) |  |  |
| [37.2](../../tex/probability/records/independent-records.tex#L59) | records:loss | [proof 1](../../tex/probability/records/independent-records.tex#L69) |  |  |
| [37.3](../../tex/probability/records/independent-records.tex#L109) | records:weighing | [proof 1](../../tex/probability/records/independent-records.tex#L118) |  |  |
| [37.4](../../tex/probability/records/independent-records.tex#L155) | records:rate | [proof 1](../../tex/probability/records/independent-records.tex#L178) |  |  |
| [37.5](../../tex/probability/records/independent-records.tex#L254) | records:shared | [proof 1](../../tex/probability/records/independent-records.tex#L269) |  |  |
| [37.6](../../tex/probability/records/independent-records.tex#L288) | records:ceiling | [proof 1](../../tex/probability/records/independent-records.tex#L295) |  |  |
| [37.7](../../tex/probability/records/independent-records.tex#L312) | records:realize | [proof 1](../../tex/probability/records/independent-records.tex#L327) |  |  |
| [37.8](../../tex/probability/records/independent-records.tex#L378) | records:both | [proof 1](../../tex/probability/records/independent-records.tex#L384) |  |  |
| [37.9](../../tex/probability/records/independent-records.tex#L412) | records:public | [proof 1](../../tex/probability/records/independent-records.tex#L427) |  |  |
| [37.10](../../tex/probability/records/independent-records.tex#L452) | records:total | [proof 1](../../tex/probability/records/independent-records.tex#L467) |  |  |
| [37.11](../../tex/probability/records/independent-records.tex#L515) | records:bit | [proof 1](../../tex/probability/records/independent-records.tex#L524) |  |  |
| [37.12](../../tex/probability/records/independent-records.tex#L558) | records:tail | [proof 1](../../tex/probability/records/independent-records.tex#L570) |  |  |
| [37.13](../../tex/probability/records/independent-records.tex#L623) | records:disclosure | [proof 1](../../tex/probability/records/independent-records.tex#L638) |  |  |
| [37.14](../../tex/probability/records/independent-records.tex#L685) | records:simulation | [proof 1](../../tex/probability/records/independent-records.tex#L693) |  |  |

## 135 · Partial tasks and reporting limits

[tex/probability/records](../../tex/probability/records)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [135.1](../../tex/probability/records/comparison-limits.tex#L3) | records:answerless | [proof 1](../../tex/probability/records/comparison-limits.tex#L14) |  |  |
| [135.2](../../tex/probability/records/comparison-limits.tex#L44) | records:lottery | [proof 1](../../tex/probability/records/comparison-limits.tex#L48) |  |  |
| [135.3](../../tex/probability/records/comparison-limits.tex#L58) | records:budget | [proof 1](../../tex/probability/records/comparison-limits.tex#L71) |  |  |

## 136 · Reusing a fixed proportion

[tex/probability/records](../../tex/probability/records)

| Entry | Label | Argument | Lean | Finite test |
| --- | --- | --- | --- | --- |
| [136.1](../../tex/probability/records/fixed-proportion.tex#L7) | mix:sites | [proof 1](../../tex/probability/records/fixed-proportion.tex#L15) |  |  |
| [136.2](../../tex/probability/records/fixed-proportion.tex#L58) | mix:marks | [proof 1](../../tex/probability/records/fixed-proportion.tex#L72) |  |  |
| [136.3](../../tex/probability/records/fixed-proportion.tex#L99) | mix:logs | [proof 1](../../tex/probability/records/fixed-proportion.tex#L109) |  |  |
| [136.4](../../tex/probability/records/fixed-proportion.tex#L118) | mix:gaps | [proof 1](../../tex/probability/records/fixed-proportion.tex#L130) |  |  |
| [136.5](../../tex/probability/records/fixed-proportion.tex#L144) | mix:triple | [proof 1](../../tex/probability/records/fixed-proportion.tex#L157) |  |  |
