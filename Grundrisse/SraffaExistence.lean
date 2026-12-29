import Grundrisse.Sraffa
import Grundrisse.Existence

/-!
# The standard system exists

`Grundrisse/Sraffa.lean` takes the standard system as a hypothesis, and
`Grundrisse/Existence.lean` derives balanced proportions of an irreducible matrix from the
Perron–Frobenius theorem of `Grundrisse/PerronFrobenius.lean`.  This file joins the two: every
irreducible productive input matrix has a standard system, normalised to one unit of labour,
and in it the wage–profit relation is the straight line `r = R (1 - w)`
(Sraffa 1960, *Production of Commodities by Means of Commodities*, ch. IV–V).
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive multiples of standard proportions are standard proportions. -/
theorem IsStandard.smul {A : Matrix ι ι ℝ} {x : ι → ℝ} {R : ℝ} (h : IsStandard A x R) {c : ℝ}
    (hc : 0 < c) : IsStandard A (c • x) R := by
  refine ⟨fun i => by simpa [Pi.smul_apply, smul_eq_mul] using mul_pos hc (h.1 i), ?_⟩
  rw [Matrix.mulVec_smul, h.2, smul_comm]

variable [Nonempty ι]

/-- **Sraffa's standard system exists** for every irreducible productive input matrix, with a
strictly positive maximum rate of profit `R`. -/
theorem exists_isStandard {A : Matrix ι ι ℝ} (hirr : A.IsIrreducible) (hP : Productive A) :
    ∃ (x : ι → ℝ) (R : ℝ), 0 < R ∧ IsStandard A x R := by
  obtain ⟨x, R, hR, hx, hxA⟩ := exists_standard_proportions hirr hP
  exact ⟨x, R, hR, hx, hxA⟩

/-- **The wage–profit line, unconditionally.**  Let `A` be irreducible and productive and let
direct labour `l ≥ 0` be nonzero.  Then there is a standard system `x` employing one unit of
labour, with maximum rate of profit `R > 0`, such that every Sraffa price system that takes the
standard net product as numéraire has `r = R (1 - w)`. -/
theorem exists_standard_wage_profit_line {A : Matrix ι ι ℝ} {l : ι → ℝ}
    (hirr : A.IsIrreducible) (hP : Productive A) (hl : ∀ i, 0 ≤ l i) (hl₀ : ∃ i, 0 < l i) :
    ∃ (x : ι → ℝ) (R : ℝ), 0 < R ∧ IsStandard A x R ∧ l ⬝ᵥ x = 1 ∧
      ∀ (p : ι → ℝ) (r w : ℝ), IsSraffaPrice A l p r w → p ⬝ᵥ (x - A *ᵥ x) = 1 →
        r = R * (1 - w) := by
  obtain ⟨x, R, hR, hx⟩ := exists_isStandard hirr hP
  have hlx : 0 < l ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := hl₀
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hl j) (hx.1 j).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hx.1 i)⟩
  have hc : 0 < 1 / (l ⬝ᵥ x) := by positivity
  have hnorm : l ⬝ᵥ ((1 / (l ⬝ᵥ x)) • x) = 1 := by
    rw [dotProduct_smul, smul_eq_mul]; field_simp
  refine ⟨(1 / (l ⬝ᵥ x)) • x, R, hR, hx.smul hc, hnorm, ?_⟩
  intro p r w hp hnum
  exact wage_profit_linear hp (hx.smul hc) hR hnum hnorm

end Grundrisse
