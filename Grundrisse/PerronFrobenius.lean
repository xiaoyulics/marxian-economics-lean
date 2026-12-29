import Grundrisse.Irreducible
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Perron–Frobenius from Leontief

The comparison theorems of the library do not use the Perron–Frobenius theorem: they take
equilibria as hypotheses.  This file derives Perron–Frobenius from the library's own
productivity theory (`Productive`, inverse positivity of `1 - A`), plus one compactness
argument; `Grundrisse/Existence.lean` and `Grundrisse/SraffaExistence.lean` then use it to
construct equilibria, balanced-growth proportions and standard systems.  The route, with the
Perron root defined as the boundary of the productive scalings, is standard in mathematical
economics; see D. Oyama, *Nonnegative Matrices II* (lecture notes, University of Tokyo, 2017),
and Nikaido 1968, *Convex Structures and Economic Theory*, ch. II, where Leontief systems
precede the Frobenius–Perron theorem.

## The productivity bound

For a nonnegative matrix `M` call `t > 0` a *productive scale* if `(1/t) M` is productive, i.e.
some `x ≥ 0` has `M x < t x` coordinatewise.  The set of productive scales is nonempty, closed
upwards and open (productivity is a finite set of strict inequalities).  Its infimum

  `productivityBound M = inf { t > 0 | (1/t) M is productive }`

is therefore *not* a productive scale.  For an input matrix it is the reciprocal of the maximal
balanced growth factor: `M` is productive iff `productivityBound M < 1`
(`productive_iff_productivityBound_lt_one`).

## Main results

* `exists_nonneg_eigenvector` (PF1): every nonnegative `M` (on a nonempty index type) has a
  nonnegative nonzero eigenvector `M x = λ x` with `λ = productivityBound M ≥ 0`;
  `productive_smul_of_productivityBound_lt` and `not_productive_smul_productivityBound`
  characterise `λ` as the productivity bound.  Proof: take `tₙ ↓ λ`, the Leontief solutions
  `yₙ = (1 - M/tₙ)⁻¹ 𝟙 ≥ 0`, normalise them to sum one and extract a convergent subsequence;
  the limit `z` satisfies `λ z - M z = c 𝟙` with `c ≥ 0`, and `c > 0` would make `λ` a
  productive scale.
* `pos_of_vecMul_eq_smul`, `pos_of_mulVec_eq_smul` (PF2): under input-connectedness a
  nonnegative nonzero eigenvector is strictly positive (zero-set argument).
* `exists_pos_left_eigenvector`, `exists_pos_right_eigenvector` (PF3): an irreducible matrix
  has strictly positive left and right eigenvectors for the same eigenvalue
  `productivityBound M > 0`.
* `eq_productivityBound_of_pos_left_eigenvector` and its right-hand twin: any strictly positive
  eigenvector of a nonnegative matrix belongs to the eigenvalue `productivityBound M` (no
  irreducibility needed).
* `eq_smul_of_left_eigenvector`, `eq_smul_of_right_eigenvector`: for irreducible `M` the
  positive eigenvectors are unique up to a scalar.
* Collatz–Wielandt bounds and monotonicity: `productivityBound_le_of_mulVec_le`,
  `le_productivityBound_of_le_mulVec`, `productivityBound_mono`.
* The productivity bound is the spectral radius: `productivityBound_mem_spectrum` (it is an
  eigenvalue of `M` viewed as a complex matrix) and `norm_le_productivityBound_of_mem_spectrum`
  (every complex eigenvalue has modulus at most `productivityBound M`).
* `productivityBound_nilpotent`: without irreducibility a positive entry does not force a positive
  Perron root (`!![0, 1; 0, 0]` has root `0`).

No Brouwer fixed-point theorem and no spectral theory are used.
-/

open Matrix Filter Topology

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Productive scales and the productivity bound -/

section Scales

variable {M N : Matrix ι ι ℝ}

/-- `t` is a *productive scale* for `M` if `t > 0` and `(1/t) M` is productive. -/
def productiveScales (M : Matrix ι ι ℝ) : Set ℝ := {t | 0 < t ∧ Productive ((1 / t) • M)}

/-- The *productivity bound* `inf { t > 0 | (1/t) M is productive }`.  For nonnegative `M`
this is the Perron–Frobenius root (`exists_nonneg_eigenvector`). -/
noncomputable def productivityBound (M : Matrix ι ι ℝ) : ℝ := sInf (productiveScales M)

lemma Nonneg.smul (hM : Nonneg M) {c : ℝ} (hc : 0 ≤ c) : Nonneg (c • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hM i j)

/-- Productivity of `(1/t) M` in terms of `M`: some `x ≥ 0` has `M x < t x`. -/
lemma productive_smul_iff {t : ℝ} (ht : 0 < t) :
    Productive ((1 / t) • M) ↔ ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, (M *ᵥ x) i < t * x i := by
  unfold Productive
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun i => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, one_div, inv_mul_lt_iff₀ ht]

lemma mem_productiveScales_iff {t : ℝ} :
    t ∈ productiveScales M ↔
      0 < t ∧ ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, (M *ᵥ x) i < t * x i := by
  refine ⟨fun ⟨ht, h⟩ => ⟨ht, (productive_smul_iff ht).1 h⟩,
    fun ⟨ht, h⟩ => ⟨ht, (productive_smul_iff ht).2 h⟩⟩

lemma productiveScales_bddBelow : BddBelow (productiveScales M) :=
  ⟨0, fun _ ht => ht.1.le⟩

/-- Large scales are productive: any `t` above the sum of all entries works, with `x = 𝟙`. -/
lemma productiveScales_nonempty (hM : Nonneg M) : (productiveScales M).Nonempty := by
  set S := ∑ i, ∑ j, M i j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j
  refine ⟨S + 1, mem_productiveScales_iff.2 ⟨by linarith, fun _ => 1, fun _ => zero_le_one,
    fun i => ?_⟩⟩
  have e : (M *ᵥ fun _ => (1 : ℝ)) i = ∑ j, M i j := by
    simp [mulVec_apply']
  have hle : ∑ j, M i j ≤ S :=
    Finset.single_le_sum (f := fun i => ∑ j, M i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hM i j) (Finset.mem_univ i)
  rw [e]; linarith

/-- Productive scales are closed upwards. -/
lemma productiveScales_upward {s t : ℝ} (hs : s ∈ productiveScales M)
    (hst : s ≤ t) : t ∈ productiveScales M := by
  obtain ⟨hs0, x, hx0, hx⟩ := mem_productiveScales_iff.1 hs
  refine mem_productiveScales_iff.2 ⟨lt_of_lt_of_le hs0 hst, x, hx0, fun i => ?_⟩
  exact lt_of_lt_of_le (hx i) (mul_le_mul_of_nonneg_right hst (hx0 i))

/-- Productive scales form an open set: below every productive scale there is a smaller one. -/
lemma exists_lt_mem_productiveScales {t : ℝ} (ht : t ∈ productiveScales M) :
    ∃ s < t, s ∈ productiveScales M := by
  obtain ⟨ht0, x, hx0, hx⟩ := mem_productiveScales_iff.1 ht
  obtain ⟨ε, hε, hεx⟩ := exists_pos_mul_lt x (fun i => t * x i - (M *ᵥ x) i)
    (fun i => sub_pos.mpr (hx i))
  refine ⟨max (t - ε) (t / 2), max_lt (by linarith) (by linarith),
    mem_productiveScales_iff.2 ⟨lt_max_of_lt_right (by linarith), x, hx0, fun i => ?_⟩⟩
  have h1 : (M *ᵥ x) i < (t - ε) * x i := by have := hεx i; linarith
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx0 i))

lemma productivityBound_nonneg : 0 ≤ productivityBound M :=
  Real.sInf_nonneg fun _ ht => ht.1.le

lemma productivityBound_le_of_mem {t : ℝ} (ht : t ∈ productiveScales M) :
    productivityBound M ≤ t :=
  csInf_le productiveScales_bddBelow ht

/-- Every scale above the productivity bound is productive. -/
lemma mem_productiveScales_of_lt (hM : Nonneg M) {t : ℝ} (ht : productivityBound M < t) :
    t ∈ productiveScales M := by
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (productiveScales_nonempty hM) ht
  exact productiveScales_upward hs hst.le

/-- The productivity bound is not itself a productive scale (the set is open). -/
lemma productivityBound_not_mem : productivityBound M ∉ productiveScales M := by
  intro h
  obtain ⟨s, hs, hsm⟩ := exists_lt_mem_productiveScales h
  exact absurd (productivityBound_le_of_mem hsm) (not_le.mpr hs)

lemma productivityBound_lt_of_mem {t : ℝ} (ht : t ∈ productiveScales M) :
    productivityBound M < t :=
  lt_of_le_of_ne (productivityBound_le_of_mem ht) fun h => productivityBound_not_mem (h ▸ ht)

/-- `t` is a productive scale iff it exceeds the productivity bound. -/
theorem mem_productiveScales_iff_lt (hM : Nonneg M) {t : ℝ} :
    t ∈ productiveScales M ↔ productivityBound M < t :=
  ⟨productivityBound_lt_of_mem, mem_productiveScales_of_lt hM⟩

/-- **The productivity bound, upper side.**  For every `t` above the productivity bound,
`(1/t) M` is productive. -/
theorem productive_smul_of_productivityBound_lt (hM : Nonneg M) {t : ℝ}
    (ht : productivityBound M < t) : Productive ((1 / t) • M) :=
  (mem_productiveScales_of_lt hM ht).2

/-- **The productivity bound, lower side.**  If the productivity bound `λ` is positive then
`(1/λ) M` is not productive. -/
theorem not_productive_smul_productivityBound (hpos : 0 < productivityBound M) :
    ¬ Productive ((1 / productivityBound M) • M) :=
  fun h => productivityBound_not_mem ⟨hpos, h⟩

/-- **Productivity as a spectral condition.**  A nonnegative matrix is productive iff its
productivity bound (its Perron–Frobenius root, by `exists_nonneg_eigenvector`) is below one. -/
theorem productive_iff_productivityBound_lt_one (hM : Nonneg M) :
    Productive M ↔ productivityBound M < 1 := by
  rw [← mem_productiveScales_iff_lt hM]
  simp [productiveScales]

/-- Productive scales of `Mᵀ` and `M` coincide (self-duality of productivity). -/
lemma productiveScales_transpose (hM : Nonneg M) : productiveScales Mᵀ = productiveScales M := by
  ext t
  change (0 < t ∧ Productive ((1 / t) • Mᵀ)) ↔ (0 < t ∧ Productive ((1 / t) • M))
  refine and_congr_right fun ht => ?_
  rw [← transpose_smul, productive_transpose_iff (hM.smul (by positivity))]

/-- The productivity bound of `Mᵀ` equals that of `M`. -/
theorem productivityBound_transpose (hM : Nonneg M) :
    productivityBound Mᵀ = productivityBound M := by
  rw [productivityBound, productiveScales_transpose hM, productivityBound]

/-- **Monotonicity.**  If `0 ≤ M ≤ N` entrywise then `productivityBound M ≤ productivityBound N`.
Using more of every input can only lower the maximal growth factor. -/
theorem productivityBound_mono (hM : Nonneg M) (hMN : ∀ i j, M i j ≤ N i j) :
    productivityBound M ≤ productivityBound N := by
  have hN : Nonneg N := fun i j => le_trans (hM i j) (hMN i j)
  refine csInf_le_csInf productiveScales_bddBelow (productiveScales_nonempty hN) ?_
  intro t ht
  obtain ⟨ht0, x, hx0, hx⟩ := mem_productiveScales_iff.1 ht
  refine mem_productiveScales_iff.2 ⟨ht0, x, hx0, fun i => lt_of_le_of_lt ?_ (hx i)⟩
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hMN i j) (hx0 j)

end Scales

/-! ## PF1: a nonnegative eigenvector for every nonnegative matrix -/

section PF1

variable {M : Matrix ι ι ℝ}

/-- Productivity gives a nonnegative solution of `y - A y = c` for every `c ≥ 0`. -/
lemma Productive.exists_nonneg_solution {A : Matrix ι ι ℝ} (hA : Nonneg A) (hP : Productive A)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ i, y i - (A *ᵥ y) i = c i := by
  refine ⟨(1 - A)⁻¹ *ᵥ c, hP.inv_mulVec_nonneg hA hc, fun i => ?_⟩
  rw [← one_sub_mulVec_apply, hP.one_sub_mulVec_inv hA]

/-- **Approximate eigenvectors.**  At every productive scale `t` there is a probability vector
`z` whose slack `t z - M z` is a nonnegative constant vector.  (Normalise the Leontief solution
`(1 - M/t)⁻¹ 𝟙`.) -/
lemma exists_approx_eigenvector [Nonempty ι] (hM : Nonneg M) {t : ℝ}
    (ht : t ∈ productiveScales M) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1) ∧ ∑ i, z i = 1 ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ i, t * z i - (M *ᵥ z) i = c := by
  obtain ⟨ht0, hP⟩ := ht
  have hA : Nonneg ((1 / t) • M) := hM.smul (by positivity)
  obtain ⟨y, hy0, hy⟩ := hP.exists_nonneg_solution hA (c := fun _ => 1) fun _ => zero_le_one
  have hy' : ∀ i, t * y i - (M *ᵥ y) i = t := fun i => by
    have := hy i
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at this
    field_simp at this
    linarith
  have hy1 : ∀ i, 1 ≤ y i := fun i => by
    have h1 := hy i
    have h2 : 0 ≤ (((1 / t) • M) *ᵥ y) i := mulVec_nonneg hA hy0 i
    linarith
  set s := ∑ i, y i with hs
  have hyle : ∀ i, y i ≤ s := fun i =>
    Finset.single_le_sum (f := y) (fun j _ => hy0 j) (Finset.mem_univ i)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith [hy1 i₀]) (hyle i₀)
  refine ⟨fun i => s⁻¹ * y i, fun i => mul_nonneg (inv_nonneg.2 hs0.le) (hy0 i), fun i => ?_,
    ?_, s⁻¹ * t, mul_nonneg (inv_nonneg.2 hs0.le) ht0.le, fun i => ?_⟩
  · rw [inv_mul_le_iff₀ hs0, mul_one]; exact hyle i
  · rw [← Finset.mul_sum, ← hs, inv_mul_cancel₀ hs0.ne']
  · rw [mulVec_const_mul]; beta_reduce; linear_combination s⁻¹ * hy' i

/-- **Perron–Frobenius from Leontief (PF1).**  Every nonnegative square matrix `M` on a nonempty
index type has a nonnegative, nonzero eigenvector `M x = λ x` whose eigenvalue is the
productivity bound `λ = productivityBound M ≥ 0`.

The proof uses only inverse positivity of `1 - A` for productive `A` and compactness: for
`tₙ = λ + 1/(n+1)` the normalised Leontief solutions `zₙ` satisfy `tₙ zₙ - M zₙ = cₙ 𝟙` with
`cₙ ≥ 0`; a limit point `z` satisfies `λ z - M z = c 𝟙`, `c ≥ 0`, and `c > 0` would make `λ` a
productive scale. -/
theorem exists_nonneg_eigenvector [Nonempty ι] (hM : Nonneg M) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ M *ᵥ x = productivityBound M • x := by
  set μ := productivityBound M with hμ
  have hmem : ∀ n : ℕ, μ + 1 / ((n : ℝ) + 1) ∈ productiveScales M := fun n =>
    mem_productiveScales_of_lt hM (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                      linarith)
  choose z hz0 hz1 hzsum c hc0 hzc using fun n => exists_approx_eigenvector hM (hmem n)
  obtain ⟨w, hw, φ, hφ, hlim⟩ :=
    (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).tendsto_subseq
      (x := z) fun n => ⟨fun i => hz0 n i, fun i => hz1 n i⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i => hw.1 i
  have hcoord : ∀ i, Tendsto (fun n => z (φ n) i) atTop (𝓝 (w i)) := fun i =>
    ((continuous_apply i).tendsto w).comp hlim
  have hMcoord : ∀ i, Tendsto (fun n => (M *ᵥ z (φ n)) i) atTop (𝓝 ((M *ᵥ w) i)) := fun i =>
    (((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).tendsto w).comp
      hlim
  have htl : Tendsto (fun n => μ + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 μ) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using (tendsto_const_nhds (x := μ)).add this
  have hslack : ∀ i, Tendsto (fun n => c (φ n)) atTop (𝓝 (μ * w i - (M *ᵥ w) i)) := fun i =>
    ((htl.mul (hcoord i)).sub (hMcoord i)).congr fun n => hzc (φ n) i
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hconst : ∀ i, μ * w i - (M *ᵥ w) i = μ * w i₀ - (M *ᵥ w) i₀ := fun i =>
    tendsto_nhds_unique (hslack i) (hslack i₀)
  have hc₀ : 0 ≤ μ * w i₀ - (M *ᵥ w) i₀ := ge_of_tendsto' (hslack i₀) fun n => hc0 (φ n)
  have hwsum : ∑ i, w i = 1 := by
    have h1 : Tendsto (fun n => ∑ i, z (φ n) i) atTop (𝓝 (∑ i, w i)) :=
      tendsto_finsetSum _ fun i _ => hcoord i
    have h2 : (fun n => ∑ i, z (φ n) i) = fun _ => (1 : ℝ) := funext fun n => hzsum (φ n)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hzero : μ * w i₀ - (M *ᵥ w) i₀ = 0 := by
    by_contra hne
    have hpos : 0 < μ * w i₀ - (M *ᵥ w) i₀ := lt_of_le_of_ne hc₀ (Ne.symm hne)
    have hlt : ∀ i, (M *ᵥ w) i < μ * w i := fun i => by linarith [hconst i]
    have hμpos : 0 < μ := by
      by_contra hle
      push Not at hle
      have h1 := hlt i₀
      have h2 := mulVec_nonneg hM hw0 i₀
      nlinarith [hw0 i₀]
    exact productivityBound_not_mem (mem_productiveScales_iff.2 ⟨hμpos, w, hw0, hlt⟩)
  refine ⟨w, hw0, fun h => ?_, funext fun i => ?_⟩
  · rw [h] at hwsum; simp at hwsum
  · rw [Pi.smul_apply, smul_eq_mul]; linarith [hconst i]

/-- **PF1, packaged.**  A nonnegative square matrix on a nonempty index type has an eigenvalue
`λ ≥ 0` with a nonnegative nonzero eigenvector, and `λ` is the productivity bound: `(1/t) M` is
productive for every `t > λ`, and `(1/λ) M` is not productive when `λ > 0`. -/
theorem perron_frobenius_nonneg [Nonempty ι] (hM : Nonneg M) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ M *ᵥ x = μ • x) ∧
      (∀ t, μ < t → Productive ((1 / t) • M)) ∧ (0 < μ → ¬ Productive ((1 / μ) • M)) :=
  ⟨productivityBound M, productivityBound_nonneg, exists_nonneg_eigenvector hM,
    fun _ ht => productive_smul_of_productivityBound_lt hM ht,
    not_productive_smul_productivityBound⟩

/-- **PF1, left version.**  A nonnegative nonzero row vector `p ≥ 0` with
`p M = λ p`, `λ = productivityBound M`. -/
theorem exists_nonneg_left_eigenvector [Nonempty ι] (hM : Nonneg M) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ p ≠ 0 ∧ p ᵥ* M = productivityBound M • p := by
  obtain ⟨p, hp0, hp, hpM⟩ := exists_nonneg_eigenvector hM.transpose
  refine ⟨p, hp0, hp, ?_⟩
  rw [← mulVec_transpose, hpM, productivityBound_transpose hM]

end PF1

/-! ## Collatz–Wielandt bounds and the eigenvalue of a positive eigenvector -/

section CollatzWielandt

variable {M : Matrix ι ι ℝ}

/-- **Collatz–Wielandt upper bound.**  If `x > 0` and `M x ≤ μ x` then
`productivityBound M ≤ μ`. -/
theorem productivityBound_le_of_mulVec_le [Nonempty ι] (hM : Nonneg M) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {μ : ℝ} (h : ∀ i, (M *ᵥ x) i ≤ μ * x i) : productivityBound M ≤ μ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hμ : 0 ≤ μ := by
    have h1 := h i₀
    have h2 := mulVec_nonneg hM (fun i => (hx i).le) i₀
    by_contra hneg; push Not at hneg
    nlinarith [hx i₀]
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => productivityBound_le_of_mem ?_
  refine mem_productiveScales_iff.2 ⟨by linarith, x, fun i => (hx i).le, fun i => ?_⟩
  exact lt_of_le_of_lt (h i) (mul_lt_mul_of_pos_right ht (hx i))

/-- **Collatz–Wielandt lower bound.**  If `x ≥ 0`, `x ≠ 0` and `μ x ≤ M x` then
`μ ≤ productivityBound M`. -/
theorem le_productivityBound_of_le_mulVec (hM : Nonneg M) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : x ≠ 0) {μ : ℝ} (h : ∀ i, μ * x i ≤ (M *ᵥ x) i) : μ ≤ productivityBound M := by
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  -- `t` is a productive scale of `Mᵀ`: a row vector `q ≥ 0` with `q M < t q`.
  have htT : t ∈ productiveScales Mᵀ := by
    rw [productiveScales_transpose hM]; exact mem_productiveScales_of_lt hM ht
  obtain ⟨ht0, q, hq0, hq⟩ := mem_productiveScales_iff.1 htT
  simp only [mulVec_transpose] at hq
  have hqpos : ∀ i, 0 < q i := fun i => by
    have h1 := hq i
    have h2 := vecMul_nonneg hM hq0 i
    by_contra hle; push Not at hle
    nlinarith [hq0 i]
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  have hxj : 0 < x j := lt_of_le_of_ne (hx0 j) (Ne.symm hj)
  -- `μ (q⬝x) ≤ q⬝(M x) = (q M)⬝x < t (q⬝x)`
  have e1 : μ * (q ⬝ᵥ x) ≤ q ⬝ᵥ (M *ᵥ x) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h i, hq0 i]
  have e2 : (q ᵥ* M) ⬝ᵥ x < t * (q ⬝ᵥ x) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · nlinarith [hq i, hx0 i]
    · nlinarith [hq j]
  rw [dotProduct_mulVec] at e1
  have hqx : 0 < q ⬝ᵥ x :=
    lt_of_lt_of_le (mul_pos (hqpos j) hxj)
      (Finset.single_le_sum (f := fun i => q i * x i)
        (fun i _ => mul_nonneg (hq0 i) (hx0 i)) (Finset.mem_univ j))
  have : μ * (q ⬝ᵥ x) < t * (q ⬝ᵥ x) := lt_of_le_of_lt e1 e2
  exact (lt_of_mul_lt_mul_right this hqx.le).le

/-- **The eigenvalue of a positive right eigenvector is the productivity bound.**  If `x > 0`
and `M x = μ x` for nonnegative `M`, then `μ = productivityBound M`.  No irreducibility is
needed. -/
theorem eq_productivityBound_of_pos_right_eigenvector [Nonempty ι] (hM : Nonneg M)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) {μ : ℝ} (h : M *ᵥ x = μ • x) :
    μ = productivityBound M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcoord : ∀ i, (M *ᵥ x) i = μ * x i := fun i => by
    rw [h, Pi.smul_apply, smul_eq_mul]
  have hne : x ≠ 0 := fun h0 => by have := hx i₀; rw [h0] at this; exact lt_irrefl _ this
  exact le_antisymm
    (le_productivityBound_of_le_mulVec hM (fun i => (hx i).le) hne fun i => (hcoord i).ge)
    (productivityBound_le_of_mulVec_le hM hx fun i => (hcoord i).le)

/-- **The eigenvalue of a positive left eigenvector is the productivity bound.**  If `p > 0`
and `p M = μ p` for nonnegative `M`, then `μ = productivityBound M`. -/
theorem eq_productivityBound_of_pos_left_eigenvector [Nonempty ι] (hM : Nonneg M)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) {μ : ℝ} (h : p ᵥ* M = μ • p) :
    μ = productivityBound M := by
  rw [← productivityBound_transpose hM]
  exact eq_productivityBound_of_pos_right_eigenvector hM.transpose hp
    (by rw [mulVec_transpose]; exact h)

end CollatzWielandt

/-! ## PF2: positivity under input-connectedness -/

section PF2

variable {M : Matrix ι ι ℝ}

/-- **PF2, left version.**  For a nonnegative input-connected matrix, every nonnegative nonzero
left eigenvector `p M = μ p` is strictly positive.  (If `S = {i | p i = 0}` were a nonempty
proper subset, input-connectedness gives `i ∈ S`, `k ∉ S` with `M k i > 0`, and then
`0 = μ p i = (p M) i ≥ p k M k i > 0`.) -/
theorem pos_of_vecMul_eq_smul (hM : Nonneg M) (hirr : InputConnected M) {p : ι → ℝ} {μ : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp : p ≠ 0) (h : p ᵥ* M = μ • p) (i : ι) : 0 < p i := by
  by_contra hneg
  have hpi : p i = 0 := le_antisymm (not_lt.mp hneg) (hp0 i)
  set S := Finset.univ.filter (fun k => p k = 0) with hS
  have hSne : S.Nonempty := ⟨i, by simp [hS, hpi]⟩
  have hSu : S ≠ Finset.univ := by
    intro hSu
    apply hp
    funext k
    have : k ∈ S := hSu ▸ Finset.mem_univ k
    simpa [hS] using this
  obtain ⟨j, hj, k, hk, hMkj⟩ := hirr S hSne hSu
  have hpj : p j = 0 := by simpa [hS] using hj
  have hpk : p k ≠ 0 := by simpa [hS] using hk
  have hpkpos : 0 < p k := lt_of_le_of_ne (hp0 k) (Ne.symm hpk)
  have e : (p ᵥ* M) j = 0 := by rw [h, Pi.smul_apply, hpj, smul_zero]
  have hle : p k * M k j ≤ (p ᵥ* M) j :=
    Finset.single_le_sum (f := fun m => p m * M m j) (fun m _ => mul_nonneg (hp0 m) (hM m j))
      (Finset.mem_univ k)
  have := mul_pos hpkpos hMkj
  linarith

/-- **PF2, right version.**  If `Mᵀ` is input-connected, every nonnegative nonzero right
eigenvector `M x = μ x` is strictly positive. -/
theorem pos_of_mulVec_eq_smul (hM : Nonneg M) (hirr : InputConnected Mᵀ) {x : ι → ℝ} {μ : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0) (h : M *ᵥ x = μ • x) (i : ι) : 0 < x i :=
  pos_of_vecMul_eq_smul hM.transpose hirr hx0 hx (by rw [vecMul_transpose]; exact h) i

/-- The transpose of an irreducible matrix is input-connected. -/
theorem inputConnected_transpose_of_isIrreducible (h : M.IsIrreducible) : InputConnected Mᵀ :=
  inputConnected_of_isIrreducible h.transpose

/-- **PF2 for irreducible matrices, left version.** -/
theorem pos_of_vecMul_eq_smul_of_isIrreducible (h : M.IsIrreducible) {p : ι → ℝ} {μ : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp : p ≠ 0) (hpM : p ᵥ* M = μ • p) (i : ι) : 0 < p i :=
  pos_of_vecMul_eq_smul h.nonneg (inputConnected_of_isIrreducible h) hp0 hp hpM i

/-- **PF2 for irreducible matrices, right version.** -/
theorem pos_of_mulVec_eq_smul_of_isIrreducible (h : M.IsIrreducible) {x : ι → ℝ} {μ : ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0) (hxM : M *ᵥ x = μ • x) (i : ι) : 0 < x i :=
  pos_of_mulVec_eq_smul h.nonneg (inputConnected_transpose_of_isIrreducible h) hx0 hx hxM i

/-- An irreducible matrix (in Mathlib's sense: strictly strongly connected) on a nonempty index
type has a strictly positive entry; even a `1 × 1` irreducible matrix needs a positive loop. -/
theorem exists_pos_entry_of_isIrreducible [Nonempty ι] (h : M.IsIrreducible) :
    ∃ i j, 0 < M i j := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let : Quiver ι := Matrix.toQuiver M
  obtain ⟨p, hp⟩ := h.connected i i
  cases p with
  | nil => simp at hp
  | cons q e => exact ⟨_, _, e.down⟩

end PF2

/-! ## PF3: strictly positive eigenvectors of irreducible matrices -/

section PF3

variable [Nonempty ι] {M : Matrix ι ι ℝ}

/-- **PF3, right version.**  An irreducible matrix has a strictly positive right eigenvector
for the eigenvalue `productivityBound M`. -/
theorem exists_pos_right_eigenvector_productivityBound (h : M.IsIrreducible) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = productivityBound M • x := by
  obtain ⟨x, hx0, hx, hxM⟩ := exists_nonneg_eigenvector (M := M) h.nonneg
  exact ⟨x, pos_of_mulVec_eq_smul_of_isIrreducible h hx0 hx hxM, hxM⟩

/-- **PF3, left version.**  An irreducible matrix has a strictly positive left eigenvector for
the eigenvalue `productivityBound M` (the same number as on the right). -/
theorem exists_pos_left_eigenvector_productivityBound (h : M.IsIrreducible) :
    ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ p ᵥ* M = productivityBound M • p := by
  obtain ⟨p, hp0, hp, hpM⟩ := exists_nonneg_left_eigenvector (M := M) h.nonneg
  exact ⟨p, pos_of_vecMul_eq_smul_of_isIrreducible h hp0 hp hpM, hpM⟩

/-- **The Perron–Frobenius root of an irreducible matrix is positive.**  (A positive right
eigenvector `x` and a positive entry `M i j` give `λ x i = (M x) i ≥ M i j x j > 0`.) -/
theorem productivityBound_pos (h : M.IsIrreducible) : 0 < productivityBound M := by
  obtain ⟨x, hx, hxM⟩ := exists_pos_right_eigenvector_productivityBound h
  obtain ⟨i, j, hij⟩ := exists_pos_entry_of_isIrreducible h
  have e : (M *ᵥ x) i = productivityBound M * x i := by rw [hxM, Pi.smul_apply, smul_eq_mul]
  have hle : M i j * x j ≤ (M *ᵥ x) i :=
    Finset.single_le_sum (f := fun k => M i k * x k)
      (fun k _ => mul_nonneg (h.nonneg i k) (hx k).le) (Finset.mem_univ j)
  have h1 := mul_pos hij (hx j)
  have h2 : 0 < productivityBound M * x i := by linarith
  exact pos_of_mul_pos_left h2 (hx i).le

/-- **PF3 (left).**  An irreducible matrix has a strictly positive left eigenvector `p M = λ p`
with `λ > 0`. -/
theorem exists_pos_left_eigenvector (h : M.IsIrreducible) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ p ᵥ* M = μ • p :=
  ⟨productivityBound M, productivityBound_pos h, exists_pos_left_eigenvector_productivityBound h⟩

/-- **PF3 (right).**  An irreducible matrix has a strictly positive right eigenvector
`M x = λ x` with `λ > 0`. -/
theorem exists_pos_right_eigenvector (h : M.IsIrreducible) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = μ • x :=
  ⟨productivityBound M, productivityBound_pos h, exists_pos_right_eigenvector_productivityBound h⟩

/-- **Left and right Perron roots coincide.**  If `p > 0` is a left and `x > 0` a right
eigenvector of a nonnegative matrix, their eigenvalues are equal (both are the productivity
bound). -/
theorem left_right_eigenvalue_eq (hM : Nonneg M) {p x : ι → ℝ} {μ ν : ℝ} (hp : ∀ i, 0 < p i)
    (hpM : p ᵥ* M = μ • p) (hx : ∀ i, 0 < x i) (hxM : M *ᵥ x = ν • x) : μ = ν := by
  rw [eq_productivityBound_of_pos_left_eigenvector hM hp hpM,
    eq_productivityBound_of_pos_right_eigenvector hM hx hxM]

/-- **Uniqueness of the Perron vector (left).**  For irreducible `M`, if `p > 0` is a left
eigenvector, every nonnegative left eigenvector `q` (for any eigenvalue) is a nonnegative
multiple of `p`. -/
theorem eq_smul_of_left_eigenvector (h : M.IsIrreducible) {p q : ι → ℝ} {μ ν : ℝ}
    (hp : ∀ i, 0 < p i) (hpM : p ᵥ* M = μ • p) (hq0 : ∀ i, 0 ≤ q i) (hqM : q ᵥ* M = ν • q) :
    ∃ c : ℝ, 0 ≤ c ∧ q = c • p := by
  by_cases hq : q = 0
  · exact ⟨0, le_rfl, by rw [hq, zero_smul]⟩
  have hqpos := pos_of_vecMul_eq_smul_of_isIrreducible h hq0 hq hqM
  have hμν : ν = μ := by
    rw [eq_productivityBound_of_pos_left_eigenvector h.nonneg hp hpM,
      eq_productivityBound_of_pos_left_eigenvector h.nonneg hqpos hqM]
  subst hμν
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun i => q i / p i) Finset.univ_nonempty
  set s := q k / p k with hs_def
  have hs : 0 < s := div_pos (hqpos k) (hp k)
  have hle : ∀ i, s * p i ≤ q i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [le_div_iff₀ (hp i)] at this
  set d := q - s • p with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hle i]
  have hdk : d k = 0 := by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs_def]
    field_simp [(hp k).ne']; ring
  have hdM : d ᵥ* M = ν • d := by
    rw [hd, sub_vecMul, smul_vecMul, hpM, hqM, smul_sub, smul_comm ν s]
  by_cases hdz : d = 0
  · refine ⟨s, hs.le, ?_⟩
    rw [hd, sub_eq_zero] at hdz
    exact hdz
  · exact absurd hdk (pos_of_vecMul_eq_smul_of_isIrreducible h hd0 hdz hdM k).ne'

/-- **Uniqueness of the Perron vector (right).**  For irreducible `M`, if `x > 0` is a right
eigenvector, every nonnegative right eigenvector `y` (for any eigenvalue) is a nonnegative
multiple of `x`. -/
theorem eq_smul_of_right_eigenvector (h : M.IsIrreducible) {x y : ι → ℝ} {μ ν : ℝ}
    (hx : ∀ i, 0 < x i) (hxM : M *ᵥ x = μ • x) (hy0 : ∀ i, 0 ≤ y i) (hyM : M *ᵥ y = ν • y) :
    ∃ c : ℝ, 0 ≤ c ∧ y = c • x :=
  eq_smul_of_left_eigenvector h.transpose hx (by rw [vecMul_transpose]; exact hxM) hy0
    (by rw [vecMul_transpose]; exact hyM)

end PF3

/-! ## The productivity bound is the spectral radius -/

section Spectrum

variable {M : Matrix ι ι ℝ}

/-- **Real eigenvalues are dominated by the Perron root.**  If `M ≥ 0` and `M v = ν v` for some
real `v ≠ 0` (of any sign), then `|ν| ≤ productivityBound M`.  (Apply the Collatz–Wielandt lower
bound to `|v|`: `|ν| |v| ≤ M |v|`.) -/
theorem abs_le_productivityBound_of_mulVec_eq_smul (hM : Nonneg M) {v : ι → ℝ} (hv : v ≠ 0)
    {ν : ℝ} (h : M *ᵥ v = ν • v) : |ν| ≤ productivityBound M := by
  refine le_productivityBound_of_le_mulVec hM (x := fun i => |v i|) (fun i => abs_nonneg _)
    (fun h0 => hv (funext fun i => abs_eq_zero.mp (congrFun h0 i))) fun i => ?_
  have e : ν * v i = ∑ j, M i j * v j := by
    have := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; rfl
  calc |ν| * |v i| = |ν * v i| := (abs_mul _ _).symm
    _ = |∑ j, M i j * v j| := by rw [e]
    _ ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = (M *ᵥ fun i => |v i|) i :=
        Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hM i j)]

/-- **Complex eigenvalues are dominated by the Perron root.**  If `M ≥ 0` and `M v = ν v` for a
complex vector `v ≠ 0`, then `‖ν‖ ≤ productivityBound M`. -/
theorem norm_le_productivityBound_of_mulVec_eq_smul (hM : Nonneg M) {v : ι → ℂ} (hv : v ≠ 0)
    {ν : ℂ} (h : M.map (fun a : ℝ => (a : ℂ)) *ᵥ v = ν • v) : ‖ν‖ ≤ productivityBound M := by
  refine le_productivityBound_of_le_mulVec hM (x := fun i => ‖v i‖) (fun i => norm_nonneg _)
    (fun h0 => hv (funext fun i => norm_eq_zero.mp (congrFun h0 i))) fun i => ?_
  have e : ν * v i = ∑ j, (M i j : ℂ) * v j := by
    have := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]; rfl
  calc ‖ν‖ * ‖v i‖ = ‖ν * v i‖ := (norm_mul _ _).symm
    _ = ‖∑ j, (M i j : ℂ) * v j‖ := by rw [e]
    _ ≤ ∑ j, ‖(M i j : ℂ) * v j‖ := norm_sum_le _ _
    _ = (M *ᵥ fun i => ‖v i‖) i :=
        Finset.sum_congr rfl fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i j)]

/-- A point of the spectrum of a complex matrix is an eigenvalue. -/
lemma exists_eigenvector_of_mem_spectrum {N : Matrix ι ι ℂ} {ν : ℂ} (h : ν ∈ spectrum ℂ N) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ N *ᵥ v = ν • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v, hv, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv0
  exact hv0.symm

/-- **The Perron root bounds the spectrum.**  Every point `ν` of the complex spectrum of a
nonnegative matrix `M` satisfies `‖ν‖ ≤ productivityBound M`. -/
theorem norm_le_productivityBound_of_mem_spectrum (hM : Nonneg M) {ν : ℂ}
    (h : ν ∈ spectrum ℂ (M.map (fun a : ℝ => (a : ℂ)))) : ‖ν‖ ≤ productivityBound M := by
  obtain ⟨v, hv, hvM⟩ := exists_eigenvector_of_mem_spectrum h
  exact norm_le_productivityBound_of_mulVec_eq_smul hM hv hvM

/-- **The Perron root is in the spectrum.**  Together with
`norm_le_productivityBound_of_mem_spectrum`: the productivity bound of a nonnegative matrix is its
spectral radius, and it is attained by a real nonnegative eigenvalue. -/
theorem productivityBound_mem_spectrum [Nonempty ι] (hM : Nonneg M) :
    (productivityBound M : ℂ) ∈ spectrum ℂ (M.map (fun a : ℝ => (a : ℂ))) := by
  obtain ⟨x, -, hx, hxM⟩ := exists_nonneg_eigenvector hM
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun i => (x i : ℂ), fun h0 => hx (funext fun i => by
    simpa using congrFun h0 i), ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  funext i
  have := congrFun hxM i
  rw [Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.map_apply]
  rw [← Complex.ofReal_mul, ← this]
  simp [mulVec, dotProduct]

end Spectrum

/-! ## Irreducibility is needed for a positive root -/

/-- **A positive entry does not force a positive Perron root.**  The nilpotent matrix
`!![0, 1; 0, 0]` has a positive entry but productivity bound `0`: every `t > 0` is a productive
scale, witnessed by `x = (1, t/2)`.  So `productivityBound_pos` needs irreducibility. -/
theorem productivityBound_nilpotent :
    productivityBound (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht => productivityBound_le_of_mem ?_)
    productivityBound_nonneg
  refine mem_productiveScales_iff.2 ⟨ht, ![1, t / 2], fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> simp; linarith
  · fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

/-- **Nor does it force a positive eigenvector.**  The nilpotent matrix `!![0, 1; 0, 0]` has no
strictly positive right eigenvector and no strictly positive left eigenvector, for any
eigenvalue.  So the positive Perron vectors of
`exists_pos_right_eigenvector_productivityBound` and
`exists_pos_left_eigenvector_productivityBound` need irreducibility too. -/
theorem nilpotent_no_pos_eigenvector :
    (¬ ∃ (x : Fin 2 → ℝ) (μ : ℝ), (∀ i, 0 < x i) ∧
        (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x = μ • x) ∧
      ¬ ∃ (p : Fin 2 → ℝ) (μ : ℝ), (∀ i, 0 < p i) ∧
        p ᵥ* (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = μ • p := by
  constructor
  · rintro ⟨x, μ, hx, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hμ : μ = 0 := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd h1 (hx 1).ne'
    rw [hμ, zero_mul] at h0
    exact (hx 1).ne' h0
  · rintro ⟨p, μ, hp, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    have hμ : μ = 0 := by
      rcases h0 with h0 | h0
      · exact h0
      · exact absurd h0 (hp 0).ne'
    rw [hμ, zero_mul] at h1
    exact (hp 0).ne' h1

end Grundrisse
