<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
    <img src="assets/banner-light.svg" alt="Marxian Political Economy in Lean 4: labour, value and profit, from first definitions to machine-checked theorems" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://www.alphaxiv.org/abs/2612.marxian-economics-lean-formalization"><img alt="Paper on alphaXiv" src="https://img.shields.io/badge/paper-alphaXiv-9B1D20?style=flat-square"></a>
  <a href="https://doi.org/10.83249/fs20-sb32"><img alt="DOI 10.83249/fs20-sb32" src="https://img.shields.io/badge/DOI-10.83249%2Ffs20--sb32-1F2A37?style=flat-square"></a>
  <a href="https://github.com/xiaoyulics/marxian-economics-lean/actions/workflows/lean_action_ci.yml"><img alt="Lean Action CI" src="https://github.com/xiaoyulics/marxian-economics-lean/actions/workflows/lean_action_ci.yml/badge.svg"></a>
  <img alt="Lean v4.35.0" src="https://img.shields.io/badge/Lean-v4.35.0-9B1D20?style=flat-square">
  <img alt="Mathlib v4.35.0" src="https://img.shields.io/badge/Mathlib-v4.35.0-1F2A37?style=flat-square">
  <img alt="sorry: 0" src="https://img.shields.io/badge/sorry-0-9B1D20?style=flat-square">
  <img alt="axioms: standard three" src="https://img.shields.io/badge/axioms-standard%20three-1F2A37?style=flat-square">
  <img alt="License: Apache 2.0" src="https://img.shields.io/badge/license-Apache%202.0-6B7280?style=flat-square">
</p>

<p align="center">
  <a href="https://www.alphaxiv.org/abs/2612.marxian-economics-lean-formalization">Paper</a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="#six-theorems">Six theorems</a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="#map-of-the-library">Map of the library</a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="#build">Build</a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="#modules">Modules</a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="#how-it-was-written">How it was written</a>&nbsp;&nbsp;·&nbsp;&nbsp;<a href="#cite">Cite</a>
</p>

<br>

<p align="center"><i>“That which determines the magnitude of the value of any article is the amount of labour<br>socially necessary, or the labour-time socially necessary for its production.”</i><br><sub>Karl Marx, <i>Capital</i>, Volume I, Chapter 1 (1867; English translation by Moore and Aveling, 1887)</sub></p>

<br>

**Grundrisse** is a Lean 4 library, built on Mathlib, that formalizes the mathematical core of
linear Marxian political economy in *n* sectors (the theory of Morishima, Okishio and Roemer),
together with Sraffa's standard commodity, the transformation problem, Marx's schemes of
reproduction and Goodwin's growth cycle: 16 modules, about 6,800 lines, 457 theorems. It
accompanies the paper [*Marxian Political Economy in Lean 4: Labour, Value and Profit from
Scratch*](https://www.alphaxiv.org/abs/2612.marxian-economics-lean-formalization).

It takes the route of mathematical economics rather than that of linear algebra. Inverse
positivity of productive matrices comes first, by a direct argument; a Perron–Frobenius theorem
is then *derived* from it, with the Perron root defined as the productivity bound, and used to
prove that equilibria, balanced-growth paths and standard systems exist and that the
equilibrium rate of profit is `1/λ − 1`. The comparison theorems (the Fundamental Marxian
Theorem, the Generalized Commodity Exploitation Theorem, Okishio's theorem) need only the first
step; where they speak of equilibria, they take them as hypotheses.

Every proof is checked by Lean's kernel. There is no `sorry`, `admit`, new axiom or
`native_decide`, and `scripts/AxiomAudit.lean` confirms that all 712 declarations of the library
depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Six theorems

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/theorems-dark.svg">
    <img src="assets/theorems-light.svg" alt="Six theorems of the library: inverse positivity, Perron–Frobenius from productivity, the Fundamental Marxian Theorem, Okishio's theorem, Sraffa's wage–profit line and the averages of Goodwin's cycle, each with its Lean name" width="100%">
  </picture>
</p>

Each card gives the Lean name of the theorem. The cards leave out hypotheses, such as the
nonnegativity of the matrices and the existence of the equilibria being compared; the paper's
hypothesis map records them, and machine-checked counterexamples show where one cannot be
dropped.

## Map of the library

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/map-dark.svg">
    <img src="assets/map-light.svg" alt="The 16 modules of Grundrisse and their imports" width="100%">
  </picture>
</p>

Arrows point from a module to the modules that import it. Shaded modules prove existence
theorems that need Perron–Frobenius or global solutions of differential equations; dashed
modules import only Mathlib.

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean v4.35.0) and Mathlib
v4.35.0 are pinned by `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get                      # download compiled Mathlib
lake build                              # build the library
lake env lean scripts/AxiomAudit.lean   # expected last line: non-standard axioms: []
```

The same build and audit run on every push (`.github/workflows/lean_action_ci.yml`).

## Conventions

* `A i j` is the amount of commodity `i` used up in producing one unit of commodity `j`.
* Quantities are column vectors (`A *ᵥ x`); labour values and prices are row vectors
  (`p ᵥ* A`).
* `augmented A b l = A + b l`: wages are advanced.
* `IsEquilibrium M p r` means `p > 0` and `p = (1 + r) p M`.
* `(1 - A)⁻¹` is Mathlib's total inverse, so `labourValue A l` is meaningful only when
  `Productive A` holds. Every theorem about it carries that hypothesis.

## Modules

<details>
<summary><b>All 16 modules and their main results</b></summary>

| Module | Main results |
|---|---|
| `Basic` | `Productive`; inverse positivity `Productive.inv_nonneg`; self-duality `productive_transpose_iff`, `productive_iff_exists_price`; `labourValue`; Fundamental Marxian Theorem `fmt`, `fmt_price` (with `l ≥ 0`, no indecomposability) |
| `Equilibrium` | `IsEquilibrium`; bracket `IsEquilibrium.rate_bracket`; `rate_unique`; Okishio `okishio`, `okishio_real_wage`, `okishio_strict`, `okishio_bracket`; `fmt_equilibrium`; `value_decomposition`; `value_price_sandwich`, `price_rate_eq_value_rate` |
| `Irreducible` | `inputConnected_of_isIrreducible`, `okishio_strict_of_isIrreducible` (Mathlib's `Matrix.IsIrreducible`) |
| `PerronFrobenius` | `productivityBound` (the Perron root, defined from productivity); `productive_iff_productivityBound_lt_one`, `exists_nonneg_eigenvector`, `perron_frobenius_nonneg`; spectral radius `norm_le_productivityBound_of_mem_spectrum`, `productivityBound_mem_spectrum`; irreducible case `exists_pos_left_eigenvector_productivityBound`, `exists_pos_right_eigenvector_productivityBound`, `productivityBound_pos`, `eq_smul_of_left_eigenvector`; `productivityBound_nilpotent`, `nilpotent_no_pos_eigenvector` |
| `Existence` | `IsEquilibrium.rate_eq` (`r = 1/λ − 1`), `pos_rate_iff`, `growth_rate_eq_profit_rate`; `exists_equilibrium`, `IsEquilibrium.eq_smul`, `exists_balanced_growth`; `okishio_exists`, `okishio_strict_exists`; `fmt_indecomposable`, `transformation_indecomposable`; `exists_standard_proportions` |
| `OkishioBasic` | `IsBasic`; `okishio_strict_basic`, `inputConnected_iff_forall_isBasic`; `ViableSequence`, `ViableSequence.not_forall_tendsto_deadLiving_atTop`, `ViableSequence.not_forall_tendsto_profitRate_zero`; luxury-good counterexample `NonBasicExample.okishio_strict_needs_basic`; wage–profit trade-off `wage_profit_tradeoff`, `wage_profit_tradeoff_strict` (corollaries of Okishio's theorem) |
| `GCET` | `eraseRow`, `kValue`, `IsExploited`; GCET `gcet`, `gcet_price`, `productive_iff_eraseRow_and_exploited`, `Productive.exploited`, `exploited_iff_exploited`; Schur form `kValue_self_eq_schur`; `fmt_of_gcet`; `gcet_side_condition_necessary` |
| `HawkinsSimon` | `hawkins_simon` (leading principal minors), `productive_iff_bordered_last`, `det_one_sub_eq_mul`, `Productive.det_one_sub_pos` |
| `Transformation` | `totalValue_sub_cost`; `invariance_iff`; `balanced_growth_invariance`, `Bortkiewicz.ex_balanced_growth_invariance`; `new_interpretation`, `IsEquilibrium.totalProfit_eq_melt_mul`; `equal_composition_invariance`; `Bortkiewicz.bortkiewicz_impossibility` |
| `Reproduction` | Marx's schemes: `simple_mp_iff_cg`, `expanded_mp_iff_cg`, `expanded_mp_iff_marx`, `expanded_requires`; `balanced_growth`, `cons₂_steady`; Marx's example `marxRule_year1`, `marxRule_year2`, `marx_growth_from_year2` |
| `ProfitRate` | `profitRate_eq` (`r = e/(1+q)`), `profitRate_lt_maxProfitRate`, `tendsto_profitRate_zero`, `profitRate_strictAntiOn` |
| `Sraffa` | `IsSraffaPrice`, `IsStandard`; `wage_profit_linear` (`r = R(1 − w)`), `IsSraffaPrice.eq_sraffaPrice`, `IsStandard.productive_smul_iff`; `rate_of_profit_eq_exploitation`; `wageFrontier_strictAntiOn`; `marx_rate_eq_sraffa_rate_div`, `marx_rate_lt_sraffa_rate`; numerical example `SraffaExample` |
| `SraffaExistence` | `exists_isStandard`, `exists_standard_wage_profit_line` (irreducible, productive `A`) |
| `Goodwin` | `IsSolution`; `Economy.isSolution` (reduction from levels); positivity `IsSolution.u_pos`; first integral `IsSolution.H_eq`; `H_lt`; `isCompact_sublevel`, `IsSolution.bounded`; `IsSolution.exists_nhds_forall_not_mem`, `IsSolution.not_tendsto_atTop_nhds` |
| `GoodwinExistence` | global existence for bounded Lipschitz fields `exists_forall_hasDerivAt_of_lipschitzWith`; `exists_isSolution`, `IsSolution.eq_of_eq`, `existsUnique_isSolution`; periodicity `IsSolution.exists_periodic`; averages `goodwin_cycle_average`; the flow `flow`, `flow_periodic` |
| `Counterexamples` | Steedman's joint-production example `steedman_*` (wages paid at the end or advanced); non-basic economy `nonbasic_no_equilibrium` |

</details>

### What is assumed

Equilibria, balanced-growth proportions and standard systems are constructed for
irreducible matrices (`Existence`, `SraffaExistence`); without irreducibility they appear as
hypotheses, and `nonbasic_no_equilibrium` shows that they can fail to exist. Solutions of the
Goodwin system exist globally and are unique (`GoodwinExistence`); the bounds `u ≤ 1` on the
wage share and `v ≤ 1` on the employment rate are not proved and fail for large orbits. Balanced growth in Marx's schemes is an
accounting statement; `cons₂_steady` gives the consumption it requires.

## How it was written

The library was written by AI agents (Claude Code) to the author's specification. The author
chose the project and the results to be formalized, set the specifications in the agents'
briefs, checked the main Lean statements against the economic sources, and revised and approved
the paper. Section 9 of the paper describes the process and what it does and does not
guarantee: the kernel checks every proof, but not whether a definition means what the
economics means; independent fidelity audits compared every Lean statement with its source, and
the paper reports what they found.

`figs/sraffa.py` and `figs/goodwin.py` compute the data of the paper's figures, and
`assets/src/` holds the LaTeX sources of the graphics on this page (`bash assets/src/build.sh`).

## Cite

> Xiaoyu Li, [*Marxian Political Economy in Lean 4: Labour, Value and Profit from Scratch*](https://www.alphaxiv.org/abs/2612.marxian-economics-lean-formalization),
> alphaXiv, 2026. DOI: [10.83249/fs20-sb32](https://doi.org/10.83249/fs20-sb32).

```bibtex
@misc{2612.marxian-economics-lean-formalization,
      title={Marxian Political Economy in Lean 4: Labour, Value and Profit From Scratch},
      author={Xiaoyu Li},
      year={2026},
      publisher={alphaXiv},
      doi={10.83249/fs20-sb32},
      url={https://www.alphaxiv.org/abs/2612.marxian-economics-lean-formalization},
}
```

GitHub's *Cite this repository* button reads `CITATION.cff`.

## License

Apache License 2.0, the license of Mathlib. See `LICENSE`.

<br>

<p align="center"><sub><i>Grundrisse</i> is named after Marx's manuscripts of 1857–58, the rough draft of <i>Capital</i>.</sub></p>
