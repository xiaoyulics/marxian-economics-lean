import Grundrisse.GCET
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Hawkins–Simon condition

For a nonnegative input matrix `A` on `n` commodities,

  `A` is productive  ⟺  every leading principal minor of `1 - A` is positive

(`hawkins_simon`).  The proof is an induction that removes the last commodity, and each step is
the Generalized Commodity Exploitation Theorem of `Grundrisse.GCET` with `k = last`:

* productivity: `A` is productive iff `A⁻ˡᵃˢᵗ` is productive and the last commodity is
  exploited (`productive_iff_eraseRow_and_exploited`), and `A⁻ˡᵃˢᵗ` is productive iff the
  leading `n × n` block `B` is (`productive_eraseRow_last_iff`);
* determinants: since `1 - A = (1 - A⁻ˡᵃˢᵗ) - e_last (A last)` is a rank-one update, the
  matrix determinant lemma gives `det (1 - A) = det (1 - A⁻ˡᵃˢᵗ) · (1 - Λˡᵃˢᵗ_last)`
  (`det_one_sub_eq_mul`), and Laplace expansion along the unit last row gives
  `det (1 - A⁻ˡᵃˢᵗ) = det (1 - B)` (`det_one_sub_eraseRow_last`).

So the Schur complement of `1 - B` in `1 - A` is exactly `1 - Λˡᵃˢᵗ_last`, one minus the
amount of the last commodity embodied in one unit of itself; its textbook form
`1 - a - d (1 - B)⁻¹ c` is `productive_iff_bordered_last` / `det_one_sub_bordered_last`.

Reference: D. Hawkins and H. A. Simon (1949), "Note: some conditions of macroeconomic
stability", *Econometrica* 17(3/4).
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Det

variable {M : Matrix ι ι ℝ} {k : ι}

/-- **Matrix determinant lemma for the GCET decomposition.** -/
theorem det_one_sub_eq_mul (hM : Nonneg M) (hP : Productive (eraseRow M k)) :
    (1 - M).det = (1 - eraseRow M k).det * (1 - kValue M k k) := by
  have hX : IsUnit (1 - eraseRow M k).det := hP.isUnit_det (hM.eraseRow k)
  have hdec : 1 - M = (1 - eraseRow M k) +
      replicateCol Unit (-(Pi.single k 1 : ι → ℝ)) * replicateRow Unit (M k) := by
    ext i j
    by_cases h : i = k
    · subst h; simp [Matrix.mul_apply]; ring
    · simp [Matrix.mul_apply, h, eraseRow_of_ne M h]
  rw [hdec, det_add_replicateCol_mul_replicateRow hX]
  congr 1
  rw [det_unique]
  simp [Matrix.mul_apply, kValue, labourValue, vecMul, dotProduct, Pi.single_apply]
  ring

end Det

section Fin

variable {n : ℕ}

/-- Laplace expansion along the last row: since row `last` of `1 - A⁻ˡᵃˢᵗ` is the unit row,
`det (1 - A⁻ˡᵃˢᵗ)` is the leading `n × n` principal minor of `1 - A`. -/
theorem det_one_sub_eraseRow_last (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (1 - eraseRow A (Fin.last n)).det = (1 - A.submatrix Fin.castSucc Fin.castSucc).det := by
  have h := Matrix.det_succ_row (1 - eraseRow A (Fin.last n)) (Fin.last n)
  rw [h, Finset.sum_eq_single (Fin.last n)]
  · have hsub : (1 - eraseRow A (Fin.last n)).submatrix (Fin.last n).succAbove
        (Fin.last n).succAbove = 1 - A.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp [Fin.succAbove_last, eraseRow_of_ne A (Fin.castSucc_lt_last i).ne, Matrix.one_apply]
    rw [hsub]
    simp [Fin.val_last, ← two_mul, pow_mul]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma castSucc_eq_finSuccAboveEquiv :
    (fun a => ((finSuccAboveEquiv (Fin.last n) a : {x // x ≠ Fin.last n}) : Fin (n + 1))) =
      Fin.castSucc := by
  funext a; simp [finSuccAboveEquiv_apply, Fin.succAbove_last]

/-- `A⁻ˡᵃˢᵗ` is productive iff the leading `n × n` block of `A` is productive. -/
theorem productive_eraseRow_last_iff {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : Nonneg A) :
    Productive (eraseRow A (Fin.last n)) ↔ Productive (A.submatrix Fin.castSucc Fin.castSucc) := by
  have h := productive_eraseRow_iff_submatrix hA (Fin.last n) (finSuccAboveEquiv (Fin.last n))
  rwa [castSucc_eq_finSuccAboveEquiv] at h

lemma submatrix_castLE_self {p : ℕ} (h : p ≤ p) (X : Matrix (Fin p) (Fin p) ℝ) :
    X.submatrix (Fin.castLE h) (Fin.castLE h) = X := by
  ext i j; simp

lemma one_sub_submatrix_castSucc_castLE (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {m : ℕ}
    (h : m ≤ n) :
    (1 - A.submatrix Fin.castSucc Fin.castSucc).submatrix (Fin.castLE h) (Fin.castLE h) =
      (1 - A).submatrix (Fin.castLE (h.trans n.le_succ)) (Fin.castLE (h.trans n.le_succ)) := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

/-- **Hawkins–Simon theorem.**  A nonnegative input matrix `A` (on `n` commodities) is
productive iff every leading principal minor of `1 - A` is strictly positive.  The `m = 0` minor
is the empty determinant `1`.

This is the leading-minor form found in textbooks.  Hawkins and Simon (1949), "Note: some
conditions of macroeconomic stability", *Econometrica* 17(3/4), stated a condition on principal
minors; for matrices with nonpositive off-diagonal entries the two forms are equivalent, but only
the leading-minor form is proved here. -/
theorem hawkins_simon {A : Matrix (Fin n) (Fin n) ℝ} (hA : Nonneg A) :
    Productive A ↔
      ∀ m (h : m ≤ n), 0 < ((1 - A).submatrix (Fin.castLE h) (Fin.castLE h)).det := by
  induction n with
  | zero =>
    constructor
    · intro _ m h
      obtain rfl := Nat.le_zero.mp h
      rw [Matrix.det_fin_zero]; exact one_pos
    · intro _
      exact ⟨0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    set B : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.castSucc Fin.castSucc with hBdef
    have hB : Nonneg B := fun i j => hA _ _
    have hdet : Productive B →
        (1 - A).det = (1 - B).det * (1 - kValue A (Fin.last n) (Fin.last n)) := fun hPB => by
      rw [det_one_sub_eq_mul hA ((productive_eraseRow_last_iff hA).mpr hPB),
        det_one_sub_eraseRow_last]
    rw [productive_iff_eraseRow_and_exploited hA (Fin.last n), productive_eraseRow_last_iff hA,
      ih hB]
    constructor
    · rintro ⟨hm, hk⟩ m h
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · rw [← one_sub_submatrix_castSucc_castLE A (Nat.lt_succ_iff.mp hlt)]
        exact hm _ _
      · obtain rfl : m = n + 1 := le_antisymm h hge
        rw [submatrix_castLE_self, hdet ((ih hB).mpr hm)]
        have h1 := hm n le_rfl
        rw [submatrix_castLE_self] at h1
        exact mul_pos h1 (by linarith)
    · intro h
      have hm : ∀ m (hm : m ≤ n),
          0 < ((1 - B).submatrix (Fin.castLE hm) (Fin.castLE hm)).det := fun m hm => by
        rw [one_sub_submatrix_castSucc_castLE A hm]; exact h _ _
      refine ⟨hm, ?_⟩
      have h1 := h (n + 1) le_rfl
      rw [submatrix_castLE_self, hdet ((ih hB).mpr hm)] at h1
      have h2 := hm n le_rfl
      rw [submatrix_castLE_self] at h2
      by_contra hcon
      push Not at hcon
      have : (1 - B).det * (1 - kValue A (Fin.last n) (Fin.last n)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
      linarith

/-- **Bordering lemma** (Schur complement form).  Write `A ≥ 0` on `n + 1` commodities with
leading block `B`, last column `c`, last row `d` and corner `a`.  Then `A` is productive iff
`B` is productive and the Schur complement `1 - a - d (1 - B)⁻¹ c` is positive.  The Schur term
`d (1 - B)⁻¹ c` is the labour value of `c` when `d` plays the role of labour; this is the
GCET with `k = last` (`productive_iff_bordered`). -/
theorem productive_iff_bordered_last {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : Nonneg A) :
    Productive A ↔ Productive (A.submatrix Fin.castSucc Fin.castSucc) ∧
      0 < 1 - A (Fin.last n) (Fin.last n) -
        labourValue (A.submatrix Fin.castSucc Fin.castSucc)
          (fun j => A (Fin.last n) j.castSucc) ⬝ᵥ (fun i => A i.castSucc (Fin.last n)) := by
  have h := productive_iff_bordered hA (Fin.last n) (finSuccAboveEquiv (Fin.last n))
  simp only [finSuccAboveEquiv_apply, Fin.succAbove_last] at h
  rw [h]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- **Determinant of a bordered matrix** (Schur complement).  If the leading block `B` of
`A ≥ 0` is productive, then `det (1 - A) = det (1 - B) · (1 - a - d (1 - B)⁻¹ c)`. -/
theorem det_one_sub_bordered_last {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hA : Nonneg A)
    (hPB : Productive (A.submatrix Fin.castSucc Fin.castSucc)) :
    (1 - A).det = (1 - A.submatrix Fin.castSucc Fin.castSucc).det *
      (1 - A (Fin.last n) (Fin.last n) -
        labourValue (A.submatrix Fin.castSucc Fin.castSucc)
          (fun j => A (Fin.last n) j.castSucc) ⬝ᵥ (fun i => A i.castSucc (Fin.last n))) := by
  have hE := (productive_eraseRow_last_iff hA).mpr hPB
  rw [det_one_sub_eq_mul hA hE, det_one_sub_eraseRow_last,
    kValue_self_eq_schur hA (finSuccAboveEquiv (Fin.last n)) hE]
  simp only [finSuccAboveEquiv_apply, Fin.succAbove_last]
  ring

end Fin

/-- **A productive economy has `det (1 - A) > 0`**, for any finite index type (the `m = n`
Hawkins–Simon minor after enumerating the commodities). -/
theorem Productive.det_one_sub_pos {A : Matrix ι ι ℝ} (hA : Nonneg A) (hP : Productive A) :
    0 < (1 - A).det := by
  set e := (Fintype.equivFin ι).symm
  have h1 : Productive (A.submatrix e e) := (productive_submatrix_equiv A e).mpr hP
  have h2 := (hawkins_simon (A := A.submatrix e e) (fun i j => hA _ _)).mp h1 _ le_rfl
  have h3 : 1 - A.submatrix e e = (1 - A).submatrix e e := by
    rw [← submatrix_one_equiv e]; rfl
  rwa [submatrix_castLE_self, h3, det_submatrix_equiv_self] at h2

end Grundrisse
