import Grundrisse.PerronFrobenius
import Grundrisse.Transformation

/-!
# Existence of equilibria: the economic payoff of Perron–Frobenius

`Grundrisse.Equilibrium` and `Grundrisse.Transformation` take uniform-rate equilibria and
balanced-growth proportions as hypotheses.  With `Grundrisse.PerronFrobenius` these hypotheses
can now be discharged for indecomposable (irreducible) economies.

## General facts (no irreducibility)

* `IsEquilibrium.productivityBound_eq`: at **any** equilibrium `(p, r)` of a nonnegative `M`,
  `1 / (1 + r)` is the productivity bound (Perron–Frobenius root) of `M`.  So the equilibrium
  rate of profit is a function of the technique alone: `r = 1 / λ(M) - 1`
  (`IsEquilibrium.rate_eq`).
* `IsEquilibrium.pos_rate_iff`: at any equilibrium, `r > 0` iff `M` is productive.
* `growth_rate_eq_profit_rate`: a positive balanced-growth vector grows at the equilibrium rate
  of profit.
* `IsEquilibrium.smul`: positive multiples of equilibrium prices are equilibrium prices.
* `exists_semipositive_equilibrium`: without irreducibility, a nonnegative nonzero price vector
  with a uniform rate still exists when the productivity bound is positive.
* `IsEquilibrium.one_add_rate_mul_productivityBound_le` bounds the rate of profit by the
  maximal rate `1 / λ(A) - 1`.  (The wage–profit trade-off, which needs no Perron–Frobenius
  theory, is in `Grundrisse/OkishioBasic.lean`.)

## Irreducible economies

* E1 `exists_equilibrium`, `exists_equilibrium_pos_rate_iff`: an equilibrium exists, and one
  with a positive rate exists iff `M` is productive.  Equilibrium prices are unique up to scale
  (`IsEquilibrium.eq_smul`).
* E2 `fmt_indecomposable`: the classical uniform-rate Fundamental Marxian Theorem.
* E3 `okishio_exists`, `okishio_strict_exists`: Okishio's theorem with the new equilibrium
  supplied rather than assumed.
* E4 `exists_balanced_growth`: balanced-growth proportions exist and are unique up to scale
  (`balanced_growth_unique`).
* E5 `transformation_indecomposable`: an output vector and an equilibrium price vector at which
  total price equals total value and total profit equals total surplus value.
* `exists_standard_proportions`: Sraffa's standard proportions of an irreducible productive `A`
  exist; `IsEquilibrium.rate_le_standard_ratio`: the Marxian rate of profit never exceeds the
  standard ratio.

Irreducibility is Mathlib's `Matrix.IsIrreducible` (nonnegative, with a strongly connected graph
of positive entries, paths of positive length).  It already implies `Nonneg` and, on a nonempty
index type, a positive entry (`exists_pos_entry_of_isIrreducible`), so those hypotheses are not
repeated below.
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Equilibria and the productivity bound (no irreducibility) -/

section General

variable {M : Matrix ι ι ℝ} {p : ι → ℝ} {r : ℝ}

/-- Positive multiples of equilibrium prices are equilibrium prices (with the same rate). -/
theorem IsEquilibrium.smul (h : IsEquilibrium M p r) {c : ℝ} (hc : 0 < c) :
    IsEquilibrium M (c • p) r := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul]; exact mul_pos hc (h.1 i)
  · rw [smul_vecMul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h.2 j]; ring

/-- A strictly positive left eigenvector `p M = μ p` with `μ > 0` is an equilibrium price vector
with rate of profit `1/μ - 1`. -/
theorem isEquilibrium_of_left_eigenvector {μ : ℝ} (hp : ∀ i, 0 < p i) (hμ : 0 < μ)
    (hpM : p ᵥ* M = μ • p) : IsEquilibrium M p (1 / μ - 1) := by
  refine ⟨hp, fun j => ?_⟩
  rw [hpM, Pi.smul_apply, smul_eq_mul, show 1 + (1 / μ - 1) = μ⁻¹ by ring,
    inv_mul_cancel_left₀ hμ.ne']

/-- Equilibrium prices are a left eigenvector: `p M = (1/(1+r)) p`. -/
lemma IsEquilibrium.vecMul_eq_smul [Nonempty ι] (hM : Nonneg M) (h : IsEquilibrium M p r) :
    p ᵥ* M = (1 / (1 + r)) • p := by
  have hr := h.one_add_pos hM
  funext j
  rw [Pi.smul_apply, smul_eq_mul, h.2 j, one_div, inv_mul_cancel_left₀ hr.ne']

/-- **The equilibrium rate of profit is determined by the productivity bound.**  At any
uniform-rate equilibrium `(p, r)` of a nonnegative matrix `M`, `1 / (1 + r)` equals
`productivityBound M`, the Perron–Frobenius root of `M`.  No irreducibility is needed. -/
theorem IsEquilibrium.productivityBound_eq [Nonempty ι] (hM : Nonneg M)
    (h : IsEquilibrium M p r) : productivityBound M = 1 / (1 + r) :=
  (eq_productivityBound_of_pos_left_eigenvector hM h.1 (h.vecMul_eq_smul hM)).symm

/-- **Formula for the rate of profit.**  `r = 1 / λ(M) - 1` at every equilibrium. -/
theorem IsEquilibrium.rate_eq [Nonempty ι] (hM : Nonneg M) (h : IsEquilibrium M p r) :
    r = 1 / productivityBound M - 1 := by
  rw [h.productivityBound_eq hM, one_div_one_div]; ring

/-- **Positive profits iff productive.**  At any equilibrium of a nonnegative matrix, the rate
of profit is strictly positive iff the (augmented) input matrix is productive.  No
irreducibility is needed. -/
theorem IsEquilibrium.pos_rate_iff [Nonempty ι] (hM : Nonneg M) (h : IsEquilibrium M p r) :
    0 < r ↔ Productive M := by
  have hr := h.one_add_pos hM
  rw [productive_iff_productivityBound_lt_one hM, h.productivityBound_eq hM, div_lt_one hr]
  constructor <;> intro <;> linarith

/-- **Growth rate equals profit rate.**  If `M x = x / (1 + g)` for some `x > 0` (balanced growth
at rate `g`, all of the surplus reinvested) and `(p, r)` is an equilibrium, then `g = r`.
No irreducibility is needed. -/
theorem growth_rate_eq_profit_rate [Nonempty ι] (hM : Nonneg M) (h : IsEquilibrium M p r)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) {g : ℝ} (hxM : M *ᵥ x = (1 / (1 + g)) • x) : g = r := by
  have h1 := eq_productivityBound_of_pos_right_eigenvector hM hx hxM
  rw [h.productivityBound_eq hM, one_div, one_div] at h1
  have := inv_injective h1
  linarith

/-- **Decomposable economies: semi-positive prices.**  Without irreducibility, a nonnegative
matrix with positive productivity bound `λ` still has a nonnegative, nonzero price vector `p` with
`p = (1 + r) p M` at `r = 1 / λ - 1`; some prices (of non-basic goods) may vanish. -/
theorem exists_semipositive_equilibrium [Nonempty ι] (hM : Nonneg M)
    (hpos : 0 < productivityBound M) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ p ≠ 0 ∧
      ∀ j, p j = (1 + (1 / productivityBound M - 1)) * (p ᵥ* M) j := by
  obtain ⟨p, hp0, hp, hpM⟩ := exists_nonneg_left_eigenvector hM
  refine ⟨p, hp0, hp, fun j => ?_⟩
  rw [hpM, Pi.smul_apply, smul_eq_mul, show 1 + (1 / productivityBound M - 1) =
    (productivityBound M)⁻¹ by ring, inv_mul_cancel_left₀ hpos.ne']

end General

/-! ## Irreducible economies: existence -/

section Irreducible

variable [Nonempty ι] {M : Matrix ι ι ℝ}

/-- **E1, with the rate made explicit.**  An irreducible matrix `M` has an equilibrium with
rate of profit `1 / λ(M) - 1`, where `λ(M) = productivityBound M > 0`. -/
theorem exists_equilibrium_productivityBound (h : M.IsIrreducible) :
    ∃ p : ι → ℝ, IsEquilibrium M p (1 / productivityBound M - 1) := by
  obtain ⟨p, hp, hpM⟩ := exists_pos_left_eigenvector_productivityBound h
  exact ⟨p, isEquilibrium_of_left_eigenvector hp (productivityBound_pos h) hpM⟩

/-- **E1: existence of a uniform-rate equilibrium.**  Every irreducible (indecomposable)
nonnegative matrix admits a strictly positive price vector `p` and a rate `r` with
`p = (1 + r) p M`. -/
theorem exists_equilibrium (h : M.IsIrreducible) : ∃ (p : ι → ℝ) (r : ℝ), IsEquilibrium M p r :=
  let ⟨p, hp⟩ := exists_equilibrium_productivityBound h
  ⟨p, _, hp⟩

/-- **E1: positive profits.**  For an irreducible matrix `M`, an equilibrium with a strictly
positive rate of profit exists iff `M` is productive. -/
theorem exists_equilibrium_pos_rate_iff (h : M.IsIrreducible) :
    (∃ (p : ι → ℝ) (r : ℝ), IsEquilibrium M p r ∧ 0 < r) ↔ Productive M := by
  constructor
  · rintro ⟨p, r, hE, hr⟩
    exact (hE.pos_rate_iff h.nonneg).1 hr
  · intro hP
    obtain ⟨p, r, hE⟩ := exists_equilibrium h
    exact ⟨p, r, hE, (hE.pos_rate_iff h.nonneg).2 hP⟩

/-- **Uniqueness of equilibrium prices.**  For an irreducible matrix any two equilibria have the
same rate, and their price vectors are proportional: relative prices of production are uniquely
determined by the technique. -/
theorem IsEquilibrium.eq_smul (h : M.IsIrreducible) {p q : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M q r') :
    r = r' ∧ ∃ c : ℝ, 0 < c ∧ q = c • p := by
  refine ⟨hE.rate_unique h.nonneg hE', ?_⟩
  obtain ⟨c, hc, hqc⟩ := eq_smul_of_left_eigenvector h hE.1 (hE.vecMul_eq_smul h.nonneg)
    (fun i => (hE'.1 i).le) (hE'.vecMul_eq_smul h.nonneg)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨c, lt_of_le_of_ne hc fun hc0 => ?_, hqc⟩
  have := hE'.1 i₀
  rw [hqc, ← hc0, zero_smul] at this
  exact lt_irrefl _ this

/-- **E4: balanced-growth proportions exist.**  If `M` is irreducible and `(p, r)` is an
equilibrium, there is a strictly positive output vector `x` with `M x = x / (1 + r)`: the economy
can grow in balance at the rate of profit.  (The right Perron eigenvalue is `1 / (1 + r)` because
`p (M x) = (p M) x` and `p ⬝ x > 0`.) -/
theorem exists_balanced_growth (h : M.IsIrreducible) {p : ι → ℝ} {r : ℝ}
    (hE : IsEquilibrium M p r) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ M *ᵥ x = (1 / (1 + r)) • x := by
  obtain ⟨x, hx, hxM⟩ := exists_pos_right_eigenvector_productivityBound h
  exact ⟨x, hx, by rw [hxM, hE.productivityBound_eq h.nonneg]⟩

/-- **Balanced-growth proportions are unique up to scale.**  For irreducible `M`, any two
nonnegative balanced-growth vectors are proportional. -/
theorem balanced_growth_unique (h : M.IsIrreducible) {x y : ι → ℝ} {μ ν : ℝ}
    (hx : ∀ i, 0 < x i) (hxM : M *ᵥ x = μ • x) (hy0 : ∀ i, 0 ≤ y i) (hyM : M *ᵥ y = ν • y) :
    ∃ c : ℝ, 0 ≤ c ∧ y = c • x :=
  eq_smul_of_right_eigenvector h hx hxM hy0 hyM

/-- **E3: Okishio's theorem with existence.**  Let `(p, r)` be an equilibrium of the old
technique `M ≥ 0`, and let the new technique `M'` be irreducible.  If the new technique does not
raise any unit cost at the old prices, then the new technique *has* an equilibrium, and its rate
of profit is at least `r`. -/
theorem okishio_exists {M' : Matrix ι ι ℝ} (hM : Nonneg M) (hirr : M'.IsIrreducible)
    {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium M p r) (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) :
    ∃ (p' : ι → ℝ) (r' : ℝ), IsEquilibrium M' p' r' ∧ r ≤ r' := by
  obtain ⟨p', r', hE'⟩ := exists_equilibrium hirr
  exact ⟨p', r', hE', okishio hM hirr.nonneg hE hE' hcost⟩

/-- **E3, strict form.**  If moreover some unit cost strictly falls at the old prices, the new
equilibrium rate of profit is strictly higher. -/
theorem okishio_strict_exists {M' : Matrix ι ι ℝ} (hM : Nonneg M) (hirr : M'.IsIrreducible)
    {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium M p r) (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j)
    (j₀ : ι) (hj₀ : (p ᵥ* M') j₀ < (p ᵥ* M) j₀) :
    ∃ (p' : ι → ℝ) (r' : ℝ), IsEquilibrium M' p' r' ∧ r < r' := by
  obtain ⟨p', r', hE'⟩ := exists_equilibrium hirr
  exact ⟨p', r', hE', okishio_strict_of_isIrreducible hM hirr hE hE' hcost j₀ hj₀⟩

end Irreducible

/-! ## The Fundamental Marxian Theorem and the transformation problem -/

section Marx

variable [Nonempty ι] {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- **E2: the Fundamental Marxian Theorem, uniform-rate form, with existence**
(Okishio 1963; Morishima 1973, *Marx's Economics*).  Let `A ≥ 0` be productive, `b, l ≥ 0`,
and the augmented matrix `A + b l` irreducible.  Then a uniform-rate equilibrium with a strictly
positive rate of profit exists iff the labour embodied in the wage bundle is less than one hour
(`Λ ⬝ b < 1`), i.e. iff labour is exploited. -/
theorem fmt_indecomposable (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) (hirr : (augmented A b l).IsIrreducible) :
    (∃ (p : ι → ℝ) (r : ℝ), IsEquilibrium (augmented A b l) p r ∧ 0 < r) ↔
      labourValue A l ⬝ᵥ b < 1 := by
  rw [exists_equilibrium_pos_rate_iff hirr, fmt hA hP hb hl]

/-- **E5: the transformation problem, resolved for indecomposable economies.**  Let `A ≥ 0` be
productive, `b, l ≥ 0` with some `l i > 0`, and `A + b l` irreducible.  Then there are a strictly
positive gross output vector `x` (in balanced-growth proportions, `M x = x / (1 + r)`) and an
equilibrium `(p, r)` such that total price equals total value and total profit equals total
surplus value.

The hypothesis `∃ i, 0 < l i` cannot be dropped: with `l = 0` all labour values vanish, so total
price `p ⬝ x > 0` can never equal total value `0`. -/
theorem transformation_indecomposable (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) (hl₀ : ∃ i, 0 < l i) (hirr : (augmented A b l).IsIrreducible) :
    ∃ (x p : ι → ℝ) (r : ℝ), (∀ i, 0 < x i) ∧ IsEquilibrium (augmented A b l) p r ∧
      augmented A b l *ᵥ x = (1 / (1 + r)) • x ∧
      totalPrice p x = totalValue A l x ∧
      totalProfit A b l p r x = totalSurplusValue A b l x := by
  obtain ⟨p₀, r, hE₀⟩ := exists_equilibrium hirr
  obtain ⟨x, hx, hxM⟩ := exists_balanced_growth hirr hE₀
  have hΛx : 0 < labourValue A l ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := hl₀
    have h1 : l i ≤ labourValue A l i := le_labourValue hA hP hl i
    have h2 : labourValue A l i * x i ≤ labourValue A l ⬝ᵥ x :=
      Finset.single_le_sum (f := fun j => labourValue A l j * x j)
        (fun j _ => mul_nonneg (labourValue_nonneg hA hP hl j) (hx j).le) (Finset.mem_univ i)
    have h3 := mul_pos (lt_of_lt_of_le hi h1) (hx i)
    linarith
  have hpx : 0 < p₀ ⬝ᵥ x :=
    Finset.sum_pos (fun i _ => mul_pos (hE₀.1 i) (hx i)) Finset.univ_nonempty
  set c := (labourValue A l ⬝ᵥ x) / (p₀ ⬝ᵥ x) with hc_def
  have hc : 0 < c := div_pos hΛx hpx
  have hE := hE₀.smul hc
  have hnorm : totalPrice (c • p₀) x = totalValue A l x := by
    rw [totalPrice, totalValue, smul_dotProduct, smul_eq_mul, hc_def,
      div_mul_cancel₀ _ hpx.ne']
  exact ⟨x, c • p₀, r, hx, hE, hxM, hnorm,
    balanced_growth_invariance hA hP hb hl hE hxM hnorm⟩

/-- `A ≤ A + b l` and the augmented matrix grows with the wage. -/
lemma augmented_le_augmented {b b' : ι → ℝ} (hbb' : ∀ i, b i ≤ b' i) (hl : ∀ i, 0 ≤ l i)
    (i j : ι) : augmented A b l i j ≤ augmented A b' l i j := by
  simp only [augmented, Matrix.add_apply, vecMulVec_apply]
  have := mul_le_mul_of_nonneg_right (hbb' i) (hl j)
  linarith

/-- **The maximal rate of profit.**  At any equilibrium `(p, r)` of the augmented matrix,
`(1 + r) λ(A) ≤ 1`: the rate of profit cannot exceed `1 / λ(A) - 1`, the rate obtained when the
whole net product goes to profits. -/
theorem IsEquilibrium.one_add_rate_mul_productivityBound_le (hA : Nonneg A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r) :
    (1 + r) * productivityBound A ≤ 1 := by
  have hM := augmented_nonneg hA hb hl
  have hr := hE.one_add_pos hM
  have hmono : productivityBound A ≤ productivityBound (augmented A b l) := by
    refine productivityBound_mono hA fun i j => ?_
    simpa [augmented, vecMulVec_apply] using mul_nonneg (hb i) (hl j)
  rw [hE.productivityBound_eq hM] at hmono
  calc (1 + r) * productivityBound A ≤ (1 + r) * (1 / (1 + r)) :=
        mul_le_mul_of_nonneg_left hmono hr.le
    _ = 1 := by field_simp

/-- **Standard proportions exist.**  If the (unaugmented) input matrix `A` is irreducible and
productive, there are a strictly positive activity vector `x` and a ratio `R > 0` with
`A x = x / (1 + R)`: Sraffa's standard proportions (Sraffa 1960, *Production of Commodities by
Means of Commodities*, ch. IV), with standard ratio `R = 1 / λ(A) - 1`.  The conclusion has the
shape of `IsStandard A x R` in `Grundrisse/Sraffa.lean`. -/
theorem exists_standard_proportions (hirr : A.IsIrreducible) (hP : Productive A) :
    ∃ (x : ι → ℝ) (R : ℝ), 0 < R ∧ (∀ i, 0 < x i) ∧ A *ᵥ x = (1 / (1 + R)) • x := by
  obtain ⟨x, hx, hxA⟩ := exists_pos_right_eigenvector_productivityBound hirr
  have hpos := productivityBound_pos hirr
  have hlt := (productive_iff_productivityBound_lt_one hirr.nonneg).1 hP
  refine ⟨x, 1 / productivityBound A - 1, ?_, hx, ?_⟩
  · rw [sub_pos, lt_div_iff₀ hpos, one_mul]; exact hlt
  · rw [hxA, show 1 + (1 / productivityBound A - 1) = 1 / productivityBound A by ring,
      one_div_one_div]

/-- **The Marxian rate of profit is bounded by the standard ratio.**  If `A x = x / (1 + R)` for
some `x > 0` (standard proportions, `1 + R > 0`), then every equilibrium rate of profit `r` of
the augmented matrix `A + b l` satisfies `r ≤ R`.  No irreducibility is needed. -/
theorem IsEquilibrium.rate_le_standard_ratio (hA : Nonneg A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) {x : ι → ℝ} {R : ℝ} (hx : ∀ i, 0 < x i) (hR : 0 < 1 + R)
    (hxA : A *ᵥ x = (1 / (1 + R)) • x) {p : ι → ℝ} {r : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) : r ≤ R := by
  have h1 := hE.one_add_rate_mul_productivityBound_le hA hb hl
  rw [← eq_productivityBound_of_pos_right_eigenvector hA hx hxA, ← div_eq_mul_one_div,
    div_le_one hR] at h1
  linarith

end Marx

end Grundrisse
