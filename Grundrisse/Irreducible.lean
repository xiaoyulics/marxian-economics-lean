import Grundrisse.Equilibrium
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Bridge to Mathlib's `Matrix.IsIrreducible`

`InputConnected` (used in `okishio_strict`) follows from Mathlib's notion of an irreducible
matrix: nonnegative with a strongly connected quiver of positive entries.  Along a path from a
sector outside `S` to a sector inside `S` there is a first edge entering `S`.
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inputConnected_of_isIrreducible {M : Matrix ι ι ℝ} (h : M.IsIrreducible) :
    InputConnected M := by
  intro S hS hne
  obtain ⟨i, hi⟩ := hS
  obtain ⟨k, hk⟩ : ∃ k, k ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_of_forall hall)
  let : Quiver ι := Matrix.toQuiver M
  obtain ⟨p, -⟩ := h.connected k i
  have key : ∀ {j : ι} (q : Quiver.Path k j), j ∈ S → ∃ i ∈ S, ∃ m ∉ S, 0 < M m i := by
    intro j q
    induction q with
    | nil => intro hkS; exact absurd hkS hk
    | @cons b c q e ih =>
      intro hc
      by_cases hb : b ∈ S
      · exact ih hb
      · exact ⟨c, hc, b, hb, e.down⟩
  exact key p hi

/-- **Okishio's theorem (strict form), irreducible version.** -/
theorem okishio_strict_of_isIrreducible [Nonempty ι] {M M' : Matrix ι ι ℝ} (hM : Nonneg M)
    (hirr : M'.IsIrreducible) {p p' : ι → ℝ} {r r' : ℝ} (hE : IsEquilibrium M p r)
    (hE' : IsEquilibrium M' p' r') (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) (j₀ : ι)
    (hj₀ : (p ᵥ* M') j₀ < (p ᵥ* M) j₀) : r < r' :=
  okishio_strict hM hirr.nonneg (inputConnected_of_isIrreducible hirr) hE hE' hcost j₀ hj₀

end Grundrisse
