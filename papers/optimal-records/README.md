# Group isomorphism and the cost of converting optimal records

[Samuel Mausberg](https://orcid.org/0009-0006-1091-8044) · [PDF](paper.pdf) · [DOI 10.5281/zenodo.25576677](https://doi.org/10.5281/zenodo.25576677) · [LaTeX source](paper.tex)

A swap between two halves of a hundred slots costs two reads for
two sums modulo four. Replacing one sum by bitwise XOR raises the
minimum to 51. Theorem 1.1 explains how two tables at one feasible
crossing determine the minimum at every balanced crossing.

## Build

Use a full TeX Live installation. Run the following in this directory
to build in a fresh folder and print the path to the finished PDF.

```sh
out=$(mktemp -d)
cp *.tex refs.bib "$out/"
(cd "$out" && latexmk -norc -pdf -halt-on-error -interaction=nonstopmode paper.tex)
printf '%s\n' "$out/paper.pdf"
```

For a manual build, replace the latexmk command in the temporary
directory with `pdflatex paper`, `bibtex paper`, then `pdflatex paper` twice.
The [preamble](preamble.tex) uses AMS, New TX, microtype and TikZ.
The figures are in the section files.

## Reading order

- [The puzzle and Theorem 1.1](opening.tex)
- [Optimal records and the two possible conversion costs](records.tex)
- [Overlapping blocks](overlap.tex) and [balanced conversion and the three-cut criterion](transfer.tex)
- [Which cuts force addition](tests.tex)
- [The sharp exception bound and the threshold for a single exchange](inverse.tex)
- [References](refs.bib)
