# How many colours does it take to avoid a rainbow square?

[中文说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Prior work](PRIORITY.md) · [Theorem map](CLAIMS.md) · [Kernel transcript](verification/check.txt)

**Maximum degree five suffices for arbitrarily large finite answers.** For instance, there is a graph of maximum degree and chromatic index five for which avoidance requires at least 100 colours. Its proper colourings with no rainbow four-cycle can use exactly any integer number of colours from 100 through 200100.

Given **any** simple graph $F$ on $n\ge1$ vertices, the construction $W(F)$ satisfies

$$
\Delta(W(F))=\chi'(W(F))=5,\qquad
\mathcal K_{C_4}(W(F))=
[\max\{5,\chi(F)\},\,n+20n^2]\cap\mathbb Z.
$$

Here $\mathcal K$ counts colours **actually used**. For $q\ge5$, every prescribed proper vertex colouring of $F$ from $q$ available labels extends to a proper avoiding edge-colouring, with that prescription visible on specified edges. Taking $F=K_{100}$ gives the example. See [transfer](Sharp/Transfer.lean#L53), [spectrum](Sharp/Spectrum.lean#L62) and [the complete inputs](Sharp/Spectrum.lean#L85).

![The ten-vertex cell. The five highlighted edges have to agree in any proper avoiding colouring.](cell.svg)

There are also arbitrarily large [subgraph-minimal forcing graphs](Sharp/Main.lean#L16) of maximum degree at most five. Every proper colouring of one of these graphs contains a rainbow square. Every proper subgraph admits avoidance.

For every target formed from a square by $k$ successive leaf additions, we obtain [all finite thresholds starting at $k+9$](Sharp/Main.lean#L41) at fixed maximum degree and chromatic index $k+9$, and [unbounded orders of minimal forcing graphs](Sharp/Main.lean#L55) within the same degree bound. The [attachment theorem](PAPER.md#6-attaching-trees-while-preserving-forcing-subgraphs-and-exact-spectra) transfers even the spectrum of a general base.

| Maximum degree | What is proved here for the square |
|---|---|
| At most 3 | [Five available colours suffice](Sharp/Subcubic.lean#L8) |
| 4 | [A 15-vertex example needs exactly six](Sharp/Pair.lean#L187). Unbounded finite answers remain undecided |
| 5 | [Every finite minimum from five onwards](Sharp/Transfer.lean#L76), and universal forcing with unbounded minimal order |

This improves the [previous degree-six construction](https://github.com/QingCaiA/anti-ramsey-palettes/tree/fb0f174a97426913fd19260d4b13d502cf90ca82). It gives stronger witnesses for [Gilboa–Hefetz, §5](https://arxiv.org/pdf/1507.07381#page=12) and a family for [Lane–Morrison, Question 5.4](https://arxiv.org/pdf/2409.15444#page=18). We do not claim a classification of all targets or general interval behaviour in [Halfpap–Lidický–Masařík, Question 4.2](https://arxiv.org/pdf/2403.15602#page=20).

## Reproduction

Use the pinned Lean release, Git and Python 3.10 or later, with the checkout at its root. The nine dependencies and their exact Git revisions are in [lake-manifest.json](lake-manifest.json). For a fresh checkout prepare the dependencies, then run the verifier.

~~~sh
lake exe cache get
python verify.py
python experiments.py
~~~

If all nine packages already have compiled objects, skip the download and pass their common parent directory to the verifier.

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The recorded verification used the second route. It checked 36 modules, 125 named public theorems and lemmas, and all 710 project declarations including 497 theorem declarations. The driver checks package commits and tracked-file status. It compiles the project serially into an empty temporary directory, promotes warnings to errors, prints public theorem types and axiom sets, checks transitive axioms for all project declarations and resubmits them through Lean.Replay in a new environment with just the external imports. The dependency binaries and the same Lean kernel are reused. This does not independently rebuild the toolchain or Mathlib. Add --record to either Python command to regenerate its own transcript in verification/.

[Example runs](verification/examples.txt) use a separate Python implementation to check finite boards, including the refined upper endpoint. They supply no proof certificates to Lean. For a table of the actual claims and their hypotheses see [CLAIMS.md](CLAIMS.md).

QingCaiA · 13 December 2026. OpenAI Codex contributed to the work. [MIT for code and CC BY 4.0 for the text and diagram](NOTICE.md). No independent peer review or priority determination is claimed.
