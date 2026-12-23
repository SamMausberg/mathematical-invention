# [Group isomorphism and the cost of converting optimal records](papers/optimal-records/paper.pdf)

[Samuel Mausberg](https://orcid.org/0009-0006-1091-8044) · [Zenodo preprint](https://doi.org/10.5281/zenodo.25576677) · [Paper source](papers/optimal-records/paper.tex) · [Build the PDF](papers/optimal-records/README.md)

A hundred slots each hold two digits from 0 to 3. Save one digit before
you learn which column to sum modulo four. You can read fifty slots,
one half for the first request and the other half for the second.
Each read reveals both digits.

Now swap one slot each way. Given the old digit, how many slots must
you read to compute the new one? **Two** with the best recording rules.
Change the second sum to bitwise XOR and even the best rules need **51**.

For functions bijective in every argument, call a division feasible
if some shared symbol from the same alphabet lets both readers answer
from their assigned slots. Count worst-case reads, allowing adaptive choices.

- On **2m slots**, move **a** slots each way between feasible halves,
  with 0 < a < m. The minimum over both rules is **2a** at every such
  crossing or **m + a** at every crossing. Two tables from one crossing
  decide which. In the first case one choice of rules works throughout.
- For divisions of **any sizes**, if no single choice of rules attains all
  pairwise minima, three divisions already witness the conflict.
- On **100 slots** with at least four letters, seven suitably chosen feasible
  halves force both functions to be abelian sums after relabelling.
  Label the slots with the seven-bit words for 1 through 50 and their
  bitwise complements. Each bit selects one half. Six tests never suffice.

## Books and proofs

[Statements](tex/Collected-Results.tex) · [Proofs](tex/Selected-Proofs.tex) ·
[Reading guide](docs/guide.md) · [Reversible answers](docs/subjects/reversible.md) · [Build instructions](docs/build.md)

Run `make check` to build the books and Lean library and run the finite checks.
The [Lean library](MathematicalInvention.lean) proves selected statements,
including the invariant Latin partition calculation.
[Proof scope](docs/formal.md) and the [module index](docs/modules.md)
identify the declarations. The full paper has no Lean formalization.

<details>
<summary>Subject index</summary>

| Question | Subjects |
| --- | --- |
| Which distinctions survive observation? | [Information](docs/subjects/information.md), [probability and percolation](docs/subjects/probability.md), [symmetry](docs/subjects/symmetry.md) |
| What do linear and polynomial measurements determine? | [Matrices](docs/subjects/matrices.md), [algebra](docs/subjects/algebra.md), [polynomials](docs/subjects/polynomials.md) |
| How do local choices extend? | [Routing](docs/subjects/routing.md), [sign transport](docs/subjects/transport.md), [quadrature](docs/subjects/quadrature.md) |
| When is addition forced? | [Binary circuits](docs/subjects/circuits.md), [duplicate finders](docs/subjects/duplicates.md), [identification of laws](docs/subjects/identification.md) |
| Which gate values suffice? | [Continuation and repair](docs/subjects/continuations.md), [connectivity](docs/subjects/connectivity.md), [rings](docs/subjects/rings.md), [interaction](docs/subjects/interaction.md) |
| What is the cost of a later question? | [Covers and copying](docs/subjects/covers.md), [reuse](docs/subjects/reuse.md), [grid geometry](docs/subjects/geometry.md), [switches](docs/subjects/switches.md) |
| Which alternatives must an efficient solution learn? | [Weighted demand](docs/subjects/demand.md), [mask graphs](docs/subjects/masks.md), [reading trees](docs/subjects/reading.md) |
| What does an optimal cut determine? | [Reversible answers and transfer prices](docs/subjects/reversible.md) |

</details>
