import Grundrisse.Transformation
import Grundrisse.ProfitRate

/-!
# Sraffa's standard commodity

Sraffa (1960, *Production of Commodities by Means of Commodities*, Cambridge University Press,
ch. II–V) writes the price equations with wages paid *post factum*, out of the product:

  `p = (1 + r) p A + w l`,

with `p` the price row vector, `r` the uniform rate of profit (earned on the means of production
only), `w` the wage per unit of labour and `l` direct labour.  The rest of this library follows
Marx's convention that wages are *advanced*, which turns the real wage `b` into an input and gives
the augmented matrix `A + b l` (`Grundrisse.augmented`).  The two conventions are kept apart here.

* The **standard system** is a strictly positive right eigenvector of `A` itself,
  `A x = x / (1 + R)` (`IsStandard`).  It is *not* the balanced-growth vector of the augmented
  matrix `A + b l` used in `Grundrisse/Transformation.lean`.  `R` is the **standard ratio**: for
  *every* price vector the value of the standard net product is `R` times the value of the
  standard means of production (`IsStandard.standard_ratio`).
* **S1** `wage_profit_linear`: with the standard net product as numéraire and the labour of the
  standard system as unit, `r = R (1 − w)`.
* **S2** `sraffaPrice_isSraffaPrice`, `sraffaPrice_nonneg`, `sraffaPrice_pos`,
  `IsSraffaPrice.eq_sraffaPrice`: below the maximum rate the price equation has the unique solution
  `p = w l (1 − (1 + r) A)⁻¹`, which is nonnegative (positive if `w > 0`, `l > 0`).
* **S3** `IsStandard.productive_smul_iff`: `(1 + r) A` is productive iff `r < R`, so `R` is the
  maximum rate of profit.  Corollaries: `R` is the same for every standard system
  (`IsStandard.rate_unique`), no price system exists at `r = R` with a positive wage
  (`no_sraffaPrice_at_max_rate`), and with nonnegative prices and wages `r ≤ R`
  (`IsSraffaPrice.rate_le_max`).
* **S4** `standard_distribution`: in the standard system wages are `w`, profits are `r / R`,
  they add up to the standard net product `1`, and the profit share is `r / R`.  The values of
  the standard gross product and of its means of production do not depend on distribution
  (`standard_gross_product`, `standard_means_of_production`).
* **S5** `rate_of_profit_eq_exploitation`: if the wage bundle is the fraction `w` of the standard
  net product, its labour value is `w` (`labourValue_standardWage`), the rate of exploitation is
  `e = (1 − w) / w` (`exploitationRate_standardWage`), and `r = R e / (1 + e)`; equivalently
  `e = r / (R − r)` and `r / R` is the share of surplus labour (Eatwell 1975, "Mr. Sraffa's
  Standard Commodity and the Rate of Exploitation", Quarterly Journal of Economics 89(4)).  At
  `r = 0` Sraffa prices in the standard numéraire are labour values
  (`IsSraffaPrice.eq_labourValue_of_rate_zero`), and `r > 0` iff surplus labour is positive
  (`sraffa_fmt_standard`).
* **Marx and Sraffa side by side** (`marx_rate_standard`, `marx_rate_eq_sraffa_rate_div`): with
  the same real wage advanced instead of paid post factum, the standard system is also a
  balanced-growth vector of `A + b l`, the Marxian equilibrium rate is `ρ = r / (1 + w R)`, and it
  equals Marx's value rate of profit `s / (c + v)` computed in the standard system
  (`profitRate_standard`), while Sraffa's `r` equals `s / c`.  Both invariance postulates hold
  there (`standard_invariance`).
* **S6** `wageFrontier_strictAntiOn`: for any numéraire `d ≥ 0` with `0 < l⬝(A d)`, the
  wage–profit frontier `w(r)` is strictly decreasing on the rates `r ≥ 0` at which `(1 + r) A` is
  productive; for the standard numéraire it is the straight line `w(r) = 1 − r / R`
  (`wageFrontier_standard`).
* **Examples.**  A two-sector economy with `R = 1` in which, at `w = 1/2`, Sraffa's rate is `1/2`
  and the Marxian rate for the same real wage is `1/3` (`SraffaExample.s_rates`); for a wage
  bundle not proportional to the standard net product the standard system is not an eigenvector
  of `A + b l` (`SraffaExample.s_not_augmented_eigenvector`); and the balanced-growth vector of
  the example in `Grundrisse/Transformation.lean` is not a standard system
  (`exXb_not_isStandard`).

Nothing here uses the Perron–Frobenius theorem: the existence of a standard system is a
hypothesis wherever it is used.
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sraffa's price equations**, wages paid post factum: `p_j = (1 + r) (p A)_j + w l_j`.  The
rate of profit `r` is earned on the value of the means of production only. -/
def IsSraffaPrice (A : Matrix ι ι ℝ) (l p : ι → ℝ) (r w : ℝ) : Prop :=
  ∀ j, p j = (1 + r) * (p ᵥ* A) j + w * l j

/-- **Standard proportions.**  `x` is a strictly positive activity vector with
`A x = x / (1 + R)`: every commodity is produced in the same proportion `1 + R` to the amount of
it used as a means of production.  `R` is Sraffa's standard ratio (the maximum rate of profit,
`IsStandard.productive_smul_iff`).  This is an eigenvector of `A`, not of the augmented matrix
`A + b l`. -/
def IsStandard (A : Matrix ι ι ℝ) (x : ι → ℝ) (R : ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ A *ᵥ x = (1 / (1 + R)) • x

/-! ## Basic identities -/

section Identities

variable {A : Matrix ι ι ℝ} {l p x : ι → ℝ} {r w R : ℝ}

private lemma nonneg_smul_sraffa (hA : Nonneg A) {c : ℝ} (hc : 0 ≤ c) : Nonneg (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hc (hA i j)

/-- Valued at Sraffa prices, any activity vector `y` costs `(1 + r)` times its means of production
plus the wages of its labour. -/
lemma IsSraffaPrice.dotProduct_eq (h : IsSraffaPrice A l p r w) (y : ι → ℝ) :
    p ⬝ᵥ y = (1 + r) * (p ⬝ᵥ (A *ᵥ y)) + w * (l ⬝ᵥ y) := by
  rw [dotProduct_mulVec]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h j]; ring

/-- **Value added = profits + wages.**  For any activity vector `y`, the value of the net product
`y − A y` is profits `r · p⬝(A y)` plus wages `w · l⬝y`. -/
theorem IsSraffaPrice.netProduct_eq (h : IsSraffaPrice A l p r w) (y : ι → ℝ) :
    p ⬝ᵥ (y - A *ᵥ y) = r * (p ⬝ᵥ (A *ᵥ y)) + w * (l ⬝ᵥ y) := by
  rw [dotProduct_sub, h.dotProduct_eq y]; ring

lemma IsStandard.mulVec_apply (hx : IsStandard A x R) (i : ι) :
    (A *ᵥ x) i = x i / (1 + R) := by
  rw [hx.2, Pi.smul_apply, smul_eq_mul]; ring

lemma IsStandard.mulVec_pos (hx : IsStandard A x R) (hR : 0 < 1 + R) (i : ι) :
    0 < (A *ᵥ x) i := by
  rw [hx.mulVec_apply]; exact div_pos (hx.1 i) hR

/-- The standard net product is `R` times the standard means of production, commodity by
commodity: `x − A x = R · A x`. -/
lemma IsStandard.sub_mulVec (hx : IsStandard A x R) (hR : 1 + R ≠ 0) :
    x - A *ᵥ x = R • (A *ᵥ x) := by
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx.mulVec_apply]
  field_simp
  ring

/-- **The standard ratio.**  Whatever the prices, the value of the standard net product is `R`
times the value of the standard means of production: `p⬝(x − A x) = R · p⬝(A x)`. -/
theorem IsStandard.standard_ratio (hx : IsStandard A x R) (hR : 1 + R ≠ 0) (p : ι → ℝ) :
    p ⬝ᵥ (x - A *ᵥ x) = R * (p ⬝ᵥ (A *ᵥ x)) := by
  rw [hx.sub_mulVec hR, dotProduct_smul, smul_eq_mul]

/-- **The basic identity of the standard system.**  At any Sraffa price system,
`(R − r) · p⬝(A x) = w · l⬝x`: the excess of the standard ratio over the rate of profit, applied to
the means of production of the standard system, pays its wage bill. -/
theorem sraffa_standard_identity (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R)
    (hR : 1 + R ≠ 0) : (R - r) * (p ⬝ᵥ (A *ᵥ x)) = w * (l ⬝ᵥ x) := by
  have h1 := hp.netProduct_eq x
  rw [hx.standard_ratio hR] at h1
  linarith

end Identities

/-! ## S1. The linear wage–profit relation -/

section WageProfit

variable {A : Matrix ι ι ℝ} {l p x : ι → ℝ} {r w R : ℝ}

/-- With the standard net product as numéraire, the value of the standard means of production is
`1 / R`. -/
theorem standard_means_of_production (hx : IsStandard A x R) (hR : 0 < R)
    (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) : p ⬝ᵥ (A *ᵥ x) = 1 / R := by
  have h := hx.standard_ratio (by linarith) p
  rw [hnum] at h
  rw [eq_div_iff hR.ne']
  linarith

/-- The wage–profit relation in the standard numéraire, without normalising labour:
`r = R (1 − w · l⬝x)`. -/
theorem wage_profit_standard (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R)
    (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) : r = R * (1 - w * (l ⬝ᵥ x)) := by
  have h1 := hx.standard_ratio (by linarith) p
  rw [hnum] at h1
  have h2 := sraffa_standard_identity hp hx (by linarith)
  linear_combination (r - R) * h1 - R * h2

/-- **S1. Sraffa's linear wage–profit relation.**  Let `(p, r, w)` satisfy Sraffa's price
equations and let `x` be a standard system with standard ratio `R > 0`.  If prices are measured
in the standard net product (`p⬝(x − A x) = 1`) and the labour of the standard system is the unit
of labour (`l⬝x = 1`), then `r = R (1 − w)`. -/
theorem wage_profit_linear (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R) (hR : 0 < R)
    (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1) : r = R * (1 - w) := by
  have h := wage_profit_standard hp hx hR hnum
  rwa [hlab, mul_one] at h

/-- At `w = 0` all of value added is profit: `p_j − (p A)_j = r (p A)_j`. -/
theorem isSraffaPrice_zero_wage_iff :
    IsSraffaPrice A l p r 0 ↔ ∀ j, p j - (p ᵥ* A) j = r * (p ᵥ* A) j := by
  refine forall_congr' fun j => ?_
  constructor <;> intro h <;> linarith

end WageProfit

/-! ## S2. Existence, positivity and uniqueness of Sraffa prices -/

section Existence

variable {A : Matrix ι ι ℝ} {l p : ι → ℝ} {r w : ℝ}

/-- Prices in wage units at the rate of profit `r`: `l (1 − (1 + r) A)⁻¹`.  These are the
Sraffa prices at `w = 1`. -/
noncomputable def wagePrice (A : Matrix ι ι ℝ) (l : ι → ℝ) (r : ℝ) : ι → ℝ :=
  l ᵥ* (1 - (1 + r) • A)⁻¹

/-- **Sraffa prices** at the rate of profit `r` and wage `w`: `p = w · l (1 − (1 + r) A)⁻¹`. -/
noncomputable def sraffaPrice (A : Matrix ι ι ℝ) (l : ι → ℝ) (r w : ℝ) : ι → ℝ :=
  w • (l ᵥ* (1 - (1 + r) • A)⁻¹)

lemma sraffaPrice_eq_smul_wagePrice : sraffaPrice A l r w = w • wagePrice A l r := rfl

/-- The wage-unit prices solve `q = (1 + r) q A + l`. -/
lemma wagePrice_eq (hA : Nonneg A) (hr : 0 ≤ 1 + r) (hP : Productive ((1 + r) • A)) :
    wagePrice A l r = (1 + r) • (wagePrice A l r ᵥ* A) + l := by
  have h := hP.vecMul_inv_one_sub (nonneg_smul_sraffa hA hr) l
  rw [vecMul_sub, vecMul_one, vecMul_smul, sub_eq_iff_eq_add'] at h
  exact h

lemma wagePrice_eq_apply (hA : Nonneg A) (hr : 0 ≤ 1 + r) (hP : Productive ((1 + r) • A))
    (j : ι) : wagePrice A l r j = (1 + r) * (wagePrice A l r ᵥ* A) j + l j := by
  have h := congrFun (wagePrice_eq (l := l) hA hr hP) j
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

lemma wagePrice_nonneg (hA : Nonneg A) (hr : 0 ≤ 1 + r) (hP : Productive ((1 + r) • A))
    (hl : ∀ i, 0 ≤ l i) (j : ι) : 0 ≤ wagePrice A l r j :=
  hP.vecMul_inv_nonneg (nonneg_smul_sraffa hA hr) hl j

/-- Prices in wage units are at least direct labour costs. -/
lemma le_wagePrice (hA : Nonneg A) (hr : 0 ≤ 1 + r) (hP : Productive ((1 + r) • A))
    (hl : ∀ i, 0 ≤ l i) (j : ι) : l j ≤ wagePrice A l r j := by
  have h := wagePrice_eq_apply (l := l) hA hr hP j
  have := vecMul_nonneg hA (wagePrice_nonneg hA hr hP hl) j
  nlinarith [mul_nonneg hr this]

/-- **S2 (existence).**  If `A ≥ 0`, `0 ≤ 1 + r` and `(1 + r) A` is productive, then
`p = w · l (1 − (1 + r) A)⁻¹` satisfies Sraffa's price equations at `(r, w)`. -/
theorem sraffaPrice_isSraffaPrice (hA : Nonneg A) (hr : 0 ≤ 1 + r)
    (hP : Productive ((1 + r) • A)) :
    IsSraffaPrice A l (w • (l ᵥ* (1 - (1 + r) • A)⁻¹)) r w := by
  intro j
  have h := wagePrice_eq_apply (l := l) hA hr hP j
  unfold wagePrice at h
  rw [smul_vecMul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h]; ring

/-- **S2 (nonnegativity).**  With `A ≥ 0`, `l ≥ 0`, `w ≥ 0`, `0 ≤ 1 + r` and `(1 + r) A`
productive, the Sraffa prices `w · l (1 − (1 + r) A)⁻¹` are nonnegative. -/
theorem sraffaPrice_nonneg (hA : Nonneg A) (hl : ∀ i, 0 ≤ l i) (hw : 0 ≤ w) (hr : 0 ≤ 1 + r)
    (hP : Productive ((1 + r) • A)) (j : ι) :
    0 ≤ (w • (l ᵥ* (1 - (1 + r) • A)⁻¹)) j := by
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hw (wagePrice_nonneg hA hr hP hl j)

/-- **S2 (positivity).**  If moreover `w > 0` and every commodity needs direct labour
(`l > 0`), the Sraffa prices are strictly positive. -/
theorem sraffaPrice_pos (hA : Nonneg A) (hl : ∀ i, 0 < l i) (hw : 0 < w) (hr : 0 ≤ 1 + r)
    (hP : Productive ((1 + r) • A)) (j : ι) :
    0 < (w • (l ᵥ* (1 - (1 + r) • A)⁻¹)) j := by
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_pos hw (lt_of_lt_of_le (hl j) (le_wagePrice hA hr hP (fun i => (hl i).le) j))

/-- **S2 (uniqueness).**  Below the maximum rate the price equations determine prices
completely: any solution of `p = (1 + r) p A + w l` equals `w · l (1 − (1 + r) A)⁻¹`. -/
theorem IsSraffaPrice.eq_sraffaPrice (hA : Nonneg A) (hr : 0 ≤ 1 + r)
    (hP : Productive ((1 + r) • A)) (h : IsSraffaPrice A l p r w) :
    p = w • (l ᵥ* (1 - (1 + r) • A)⁻¹) := by
  have hB := nonneg_smul_sraffa hA hr
  have h1 : p ᵥ* (1 - (1 + r) • A) = w • l := by
    funext j
    rw [vecMul_sub, vecMul_one, vecMul_smul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [h j]
  calc p = (p ᵥ* (1 - (1 + r) • A)) ᵥ* (1 - (1 + r) • A)⁻¹ := by
        rw [vecMul_vecMul, mul_nonsing_inv _ (hP.isUnit_det hB), vecMul_one]
    _ = w • (l ᵥ* (1 - (1 + r) • A)⁻¹) := by rw [h1, smul_vecMul]

end Existence

/-! ## S3. `R` is the maximum rate of profit -/

section MaxRate

variable {A : Matrix ι ι ℝ} {l p x : ι → ℝ} {r w R : ℝ}

/-- Below the standard ratio the standard system itself witnesses productivity of `(1 + r) A`. -/
theorem IsStandard.productive_smul_of_lt (hx : IsStandard A x R) (hR : 0 < 1 + R) (hr : r < R) :
    Productive ((1 + r) • A) := by
  refine ⟨x, fun i => (hx.1 i).le, fun i => ?_⟩
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, hx.mulVec_apply, mul_div_assoc',
    div_lt_iff₀ hR]
  nlinarith [mul_pos (hx.1 i) (sub_pos.mpr hr)]

/-- A matrix with a standard system of ratio `R > 0` is productive. -/
theorem IsStandard.productive (hx : IsStandard A x R) (hR : 0 < R) : Productive A := by
  have h := hx.productive_smul_of_lt (r := 0) (by linarith) hR
  simpa using h

/-- If `(1 + r) A` is productive then `r < R`: take a price vector at which every sector is
strictly profitable and evaluate the standard system at it. -/
theorem IsStandard.lt_of_productive_smul [Nonempty ι] (hA : Nonneg A) (hx : IsStandard A x R)
    (hR : 0 < 1 + R) (hP : Productive ((1 + r) • A)) : r < R := by
  by_contra hle
  rw [not_lt] at hle
  have hr : 0 ≤ 1 + r := by linarith
  obtain ⟨q, hq, hqB⟩ := (productive_iff_exists_price (nonneg_smul_sraffa hA hr)).mp hP
  have hlt : (q ᵥ* ((1 + r) • A)) ⬝ᵥ x < q ⬝ᵥ x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      mul_lt_mul_of_pos_right (hqB i) (hx.1 i)
  rw [← dotProduct_mulVec, smul_mulVec, hx.2, smul_smul, dotProduct_smul, smul_eq_mul] at hlt
  have hqx : 0 < q ⬝ᵥ x :=
    Finset.sum_pos (fun i _ => mul_pos (hq i) (hx.1 i)) Finset.univ_nonempty
  have hc : 1 ≤ (1 + r) * (1 / (1 + R)) := by
    rw [mul_one_div, le_div_iff₀ hR]; linarith
  nlinarith [mul_le_mul_of_nonneg_right hc hqx.le]

/-- **S3. `R` is the maximum rate of profit.**  Let `A ≥ 0` have a standard system `x` with
standard ratio `R > 0`.  Then for every `r`, the matrix `(1 + r) A` is productive — so that the
price equations have a nonnegative solution for every nonnegative wage (S2) — iff `r < R`.
(The commodity set must be nonempty; for `1 + r < 0` both sides hold trivially.) -/
theorem IsStandard.productive_smul_iff [Nonempty ι] (hA : Nonneg A) (hx : IsStandard A x R)
    (hR : 0 < R) (r : ℝ) : Productive ((1 + r) • A) ↔ r < R :=
  ⟨fun h => hx.lt_of_productive_smul hA (by linarith) h,
    fun h => hx.productive_smul_of_lt (by linarith) h⟩

/-- **Uniqueness of the standard ratio.**  Two standard systems of the same nonnegative matrix
have the same ratio (whether or not the vectors are proportional). -/
theorem IsStandard.rate_unique [Nonempty ι] (hA : Nonneg A) {y : ι → ℝ} {R' : ℝ}
    (hx : IsStandard A x R) (hy : IsStandard A y R') (hR : 0 < R) (hR' : 0 < R') : R = R' := by
  rcases lt_trichotomy R R' with h | h | h
  · exact absurd (hx.lt_of_productive_smul hA (by linarith)
      (hy.productive_smul_of_lt (by linarith) h)) (lt_irrefl _)
  · exact h
  · exact absurd (hy.lt_of_productive_smul hA (by linarith)
      (hx.productive_smul_of_lt (by linarith) h)) (lt_irrefl _)

/-- At the maximum rate `r = R` the wage bill of the standard system vanishes:
`w · l⬝x = 0`, for any price vector whatsoever. -/
theorem IsSraffaPrice.wage_mul_labour_eq_zero (hp : IsSraffaPrice A l p R w)
    (hx : IsStandard A x R) (hR : 0 < R) : w * (l ⬝ᵥ x) = 0 := by
  have h := sraffa_standard_identity hp hx (by linarith)
  rw [sub_self, zero_mul] at h
  exact h.symm

private lemma dotProduct_pos_of_pos_right {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hu' : ∃ i, 0 < u i)
    (hv : ∀ i, 0 < v i) : 0 < u ⬝ᵥ v := by
  obtain ⟨k, hk⟩ := hu'
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hu i) (hv i).le)
    ⟨k, Finset.mem_univ _, mul_pos hk (hv k)⟩

/-- **S3 (corollary): no price system at the maximum rate with a positive wage.**  If labour is
used somewhere (`l ≥ 0`, `l ≠ 0`) and `w > 0`, the price equations at `r = R` have no solution
at all — positive or not. -/
theorem no_sraffaPrice_at_max_rate (hx : IsStandard A x R) (hR : 0 < R) (hl : ∀ i, 0 ≤ l i)
    (hl' : ∃ j, 0 < l j) (hw : 0 < w) : ¬ ∃ p, IsSraffaPrice A l p R w := by
  rintro ⟨p, hp⟩
  have h := hp.wage_mul_labour_eq_zero hx hR
  have := mul_pos hw (dotProduct_pos_of_pos_right hl hl' hx.1)
  linarith

/-- **S3 (corollary): prices are pure profit at the maximum rate.**  At `r = R` the wage is zero
(if labour is used), and then each price is the cost of its means of production plus profit at
the rate `R` on it: `p_j − (p A)_j = R (p A)_j`. -/
theorem IsSraffaPrice.pure_profit_at_max_rate (hp : IsSraffaPrice A l p R w)
    (hx : IsStandard A x R) (hR : 0 < R) (hl : ∀ i, 0 ≤ l i) (hl' : ∃ j, 0 < l j) :
    w = 0 ∧ ∀ j, p j - (p ᵥ* A) j = R * (p ᵥ* A) j := by
  have h := hp.wage_mul_labour_eq_zero hx hR
  have hL := dotProduct_pos_of_pos_right hl hl' hx.1
  have hw : w = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hL.ne'
  subst hw
  exact ⟨rfl, isSraffaPrice_zero_wage_iff.mp hp⟩

/-- **S3 (price form): `R` bounds the rate of profit.**  If `(p, r, w)` solves the price
equations with nonnegative, nonzero prices, a nonnegative wage and nonnegative labour, then
`r ≤ R`. -/
theorem IsSraffaPrice.rate_le_max (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R)
    (hR : 0 < R) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∃ i, 0 < p i) (hw : 0 ≤ w) (hl : ∀ i, 0 ≤ l i) :
    r ≤ R := by
  have hid := sraffa_standard_identity hp hx (by linarith)
  have hP := dotProduct_pos_of_pos_right hp0 hp1 (hx.mulVec_pos (by linarith))
  have hL : 0 ≤ l ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hx.1 i).le
  by_contra h
  rw [not_le] at h
  have : (R - r) * (p ⬝ᵥ (A *ᵥ x)) < 0 := mul_neg_of_neg_of_pos (by linarith) hP
  nlinarith [mul_nonneg hw hL]

/-- **S3 (price form, strict).**  With a positive wage and some direct labour, `r < R`. -/
theorem IsSraffaPrice.rate_lt_max (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R)
    (hR : 0 < R) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∃ i, 0 < p i) (hw : 0 < w) (hl : ∀ i, 0 ≤ l i)
    (hl' : ∃ j, 0 < l j) : r < R := by
  have hid := sraffa_standard_identity hp hx (by linarith)
  have hP := dotProduct_pos_of_pos_right hp0 hp1 (hx.mulVec_pos (by linarith))
  have hL := dotProduct_pos_of_pos_right hl hl' hx.1
  by_contra h
  rw [not_lt] at h
  have : (R - r) * (p ⬝ᵥ (A *ᵥ x)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hP.le
  nlinarith [mul_pos hw hL]

end MaxRate

/-! ## S4. Distribution in the standard system -/

section Distribution

variable {A : Matrix ι ι ℝ} {l p x : ι → ℝ} {r w R : ℝ}

/-- **S4. Distribution in the standard system.**  Under the hypotheses of S1 (Sraffa prices,
standard system with `R > 0`, standard net product as numéraire, labour of the standard system as
unit):
* total wages are `w · l⬝x = w`;
* total profits are `r · p⬝(A x) = r / R`;
* wages and profits add up to the standard net product `p⬝(x − A x)`, which is `1`;
* the profit share of the standard net product is `r / R`. -/
theorem standard_distribution (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R)
    (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1) :
    w * (l ⬝ᵥ x) = w ∧
    r * (p ⬝ᵥ (A *ᵥ x)) = r / R ∧
    w * (l ⬝ᵥ x) + r * (p ⬝ᵥ (A *ᵥ x)) = p ⬝ᵥ (x - A *ᵥ x) ∧
    w * (l ⬝ᵥ x) + r * (p ⬝ᵥ (A *ᵥ x)) = 1 ∧
    r * (p ⬝ᵥ (A *ᵥ x)) / p ⬝ᵥ (x - A *ᵥ x) = r / R := by
  have hmp := standard_means_of_production hx hR hnum
  have hsum := hp.netProduct_eq x
  refine ⟨by rw [hlab, mul_one], by rw [hmp, mul_one_div], by linarith, by linarith, ?_⟩
  rw [hnum, div_one, hmp, mul_one_div]

/-- The profit share of the standard net product is `r / R = 1 − w`, and the wage share is `w`. -/
theorem standard_shares (hp : IsSraffaPrice A l p r w) (hx : IsStandard A x R) (hR : 0 < R)
    (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1) :
    r * (p ⬝ᵥ (A *ᵥ x)) / p ⬝ᵥ (x - A *ᵥ x) = 1 - w ∧
    w * (l ⬝ᵥ x) / p ⬝ᵥ (x - A *ᵥ x) = w := by
  obtain ⟨-, -, -, -, h⟩ := standard_distribution hp hx hR hnum hlab
  refine ⟨?_, by rw [hlab, hnum, mul_one, div_one]⟩
  rw [h, wage_profit_linear hp hx hR hnum hlab]
  field_simp

/-- **The standard commodity as an invariable measure.**  In the standard numéraire the value of
the standard gross product is `(1 + R) / R` and that of its means of production `1 / R`,
whatever the rate of profit and the wage. -/
theorem standard_gross_product (hx : IsStandard A x R) (hR : 0 < R)
    (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) : p ⬝ᵥ x = (1 + R) / R := by
  have h := standard_means_of_production hx hR hnum
  have h2 : p ⬝ᵥ (x - A *ᵥ x) = p ⬝ᵥ x - p ⬝ᵥ (A *ᵥ x) := dotProduct_sub _ _ _
  rw [hnum, h] at h2
  have h3 : p ⬝ᵥ x = 1 + 1 / R := by linarith
  rw [h3]
  field_simp
  ring

end Distribution

/-! ## S5. The rate of exploitation in the standard system -/

section Exploitation

variable {A : Matrix ι ι ℝ} {l p x : ι → ℝ} {r w R : ℝ}

/-- The **standard wage bundle**: the fraction `w` of the standard net product,
`b = w (x − A x)`.  In the standard system with `l⬝x = 1`, workers receive `b` per unit of
labour. -/
def standardWage (A : Matrix ι ι ℝ) (x : ι → ℝ) (w : ℝ) : ι → ℝ := w • (x - A *ᵥ x)

/-- **Surplus labour** per unit of living labour when the wage bundle per unit of labour is `b`:
`1 − Λ⬝b`, with `Λ = labourValue A l`. -/
noncomputable def surplusLabour (A : Matrix ι ι ℝ) (l b : ι → ℝ) : ℝ :=
  1 - labourValue A l ⬝ᵥ b

/-- The **rate of exploitation** (rate of surplus value) `e = (1 − Λ⬝b) / (Λ⬝b)`: surplus labour
divided by necessary labour, `Grundrisse.rateOfSurplusValue` with `v = Λ⬝b` and
`s = 1 − Λ⬝b`. -/
noncomputable def exploitationRate (A : Matrix ι ι ℝ) (l b : ι → ℝ) : ℝ :=
  rateOfSurplusValue (labourValue A l ⬝ᵥ b) (surplusLabour A l b)

lemma exploitationRate_eq (b : ι → ℝ) :
    exploitationRate A l b = (1 - labourValue A l ⬝ᵥ b) / (labourValue A l ⬝ᵥ b) := rfl

/-- The labour embodied in the net product of any activity vector `y` is the direct labour
`l⬝y` that produced it: `Λ⬝(y − A y) = l⬝y` (from `Λ (1 − A) = l`). -/
theorem labourValue_dotProduct_net (hA : Nonneg A) (hP : Productive A) (y : ι → ℝ) :
    labourValue A l ⬝ᵥ (y - A *ᵥ y) = l ⬝ᵥ y := by
  have h := congrArg (· ⬝ᵥ y) (labourValue_eq hA hP l)
  simp only [add_dotProduct] at h
  rw [dotProduct_sub, dotProduct_mulVec]
  linarith

/-- The labour value of the standard wage bundle is `w · l⬝x`. -/
theorem labourValue_standardWage' (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R) :
    labourValue A l ⬝ᵥ standardWage A x w = w * (l ⬝ᵥ x) := by
  unfold standardWage
  rw [dotProduct_smul, labourValue_dotProduct_net hA (hx.productive hR), smul_eq_mul]

/-- **S5 (necessary labour).**  If the labour of the standard system is the unit
(`l⬝x = 1`), the labour value of the wage bundle `w (x − A x)` is `w`.  (`A` is productive
because it has a standard system with `R > 0`, so labour values are well defined.) -/
theorem labourValue_standardWage (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) : labourValue A l ⬝ᵥ standardWage A x w = w := by
  rw [labourValue_standardWage' hA hx hR, hlab, mul_one]

/-- In the standard numéraire the wage `w` buys exactly the standard wage bundle. -/
theorem price_standardWage (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) :
    p ⬝ᵥ standardWage A x w = w := by
  unfold standardWage; rw [dotProduct_smul, hnum, smul_eq_mul, mul_one]

/-- **S5 (surplus labour).**  Surplus labour per unit of labour is `1 − w`. -/
theorem surplusLabour_standardWage (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) : surplusLabour A l (standardWage A x w) = 1 - w := by
  unfold surplusLabour; rw [labourValue_standardWage hA hx hR hlab]

/-- **S5 (rate of exploitation).**  For `0 < w` the rate of exploitation is `e = (1 − w) / w`,
and `1 + e = 1 / w` (living labour per unit of necessary labour). -/
theorem exploitationRate_standardWage (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) (hw : 0 < w) :
    exploitationRate A l (standardWage A x w) = (1 - w) / w ∧
      1 + exploitationRate A l (standardWage A x w) = 1 / w := by
  rw [exploitationRate_eq, labourValue_standardWage hA hx hR hlab]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

/-- **S5. The rate of profit and the rate of exploitation** (the theme of Eatwell 1975, "Mr.
Sraffa's Standard Commodity and the Rate of Exploitation", Quarterly Journal of Economics 89(4)).
Under the hypotheses of S1, with `A ≥ 0` and `0 < w`, let the wage bundle be the fraction `w` of
the standard net product and `e` the resulting rate of exploitation.  Then `r = R e / (1 + e)`:
in the standard system the rate of profit is the standard ratio times the share of surplus labour
in living labour. -/
theorem rate_of_profit_eq_exploitation (hA : Nonneg A) (hp : IsSraffaPrice A l p r w)
    (hx : IsStandard A x R) (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1)
    (hw : 0 < w) :
    r = R * exploitationRate A l (standardWage A x w) /
      (1 + exploitationRate A l (standardWage A x w)) := by
  obtain ⟨he, he1⟩ := exploitationRate_standardWage hA hx hR hlab hw
  rw [he1, he, wage_profit_linear hp hx hR hnum hlab]
  field_simp

/-- **S5 (shares).**  The profit share of the standard net product equals surplus labour per
unit of living labour: `r / R = 1 − Λ⬝b`. -/
theorem profitShare_eq_surplusLabour (hA : Nonneg A) (hp : IsSraffaPrice A l p r w)
    (hx : IsStandard A x R) (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1) :
    r / R = surplusLabour A l (standardWage A x w) := by
  rw [surplusLabour_standardWage hA hx hR hlab, wage_profit_linear hp hx hR hnum hlab]
  field_simp

/-- **S5 (inverted).**  For `0 < w` the rate of exploitation is `e = r / (R − r)`; the
denominator is `R − r = R w > 0`. -/
theorem exploitationRate_eq_rate_div (hA : Nonneg A) (hp : IsSraffaPrice A l p r w)
    (hx : IsStandard A x R) (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1)
    (hw : 0 < w) : exploitationRate A l (standardWage A x w) = r / (R - r) := by
  rw [(exploitationRate_standardWage hA hx hR hlab hw).1, wage_profit_linear hp hx hR hnum hlab]
  have h : R - R * (1 - w) = R * w := by ring
  rw [h]
  field_simp

/-- **Positive profits and surplus labour in the standard system.**  Under the hypotheses of S1,
the rate of profit is positive iff surplus labour is positive (iff `w < 1`).  Compare the
Fundamental Marxian Theorem `Grundrisse.fmt`, where wages are advanced. -/
theorem sraffa_fmt_standard (hA : Nonneg A) (hp : IsSraffaPrice A l p r w)
    (hx : IsStandard A x R) (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1) :
    0 < r ↔ 0 < surplusLabour A l (standardWage A x w) := by
  rw [surplusLabour_standardWage hA hx hR hlab, wage_profit_linear hp hx hR hnum hlab]
  exact mul_pos_iff_of_pos_left hR

/-- **At `r = 0` Sraffa prices in the standard numéraire are labour values.**  Under the
hypotheses of S1 with `A ≥ 0`, if the rate of profit is zero then `w = 1` and `p = Λ`. -/
theorem IsSraffaPrice.eq_labourValue_of_rate_zero (hA : Nonneg A)
    (hp : IsSraffaPrice A l p 0 w) (hx : IsStandard A x R) (hR : 0 < R)
    (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1) : w = 1 ∧ p = labourValue A l := by
  have hw : w = 1 := by
    have h := (wage_profit_linear hp hx hR hnum hlab).symm
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith
  have hP : Productive (((1 : ℝ) + 0) • A) := by simpa using hx.productive hR
  refine ⟨hw, ?_⟩
  rw [hp.eq_sraffaPrice hA (by norm_num) hP, hw, one_smul]
  simp [labourValue]

end Exploitation

/-! ## Marx and Sraffa side by side

Keep the real wage `b = w (x − A x)` of S5 but let it be *advanced*, as in the rest of the library.
Then the input matrix is the augmented matrix `A + b l`.  The standard system happens to be a
balanced-growth vector of `A + b l` too, because `b` is proportional to the standard net product;
for a general real wage this fails.  The Marxian equilibrium rate `ρ` differs from Sraffa's `r`:
`ρ = r / (1 + w R)`. -/

section MarxSraffa

variable {A : Matrix ι ι ℝ} {l p x : ι → ℝ} {r w R : ℝ}

lemma IsStandard.net_pos (hx : IsStandard A x R) (hR : 0 < R) (i : ι) :
    0 < (x - A *ᵥ x) i := by
  rw [Pi.sub_apply, hx.mulVec_apply, sub_pos, div_lt_iff₀ (by linarith)]
  nlinarith [hx.1 i]

lemma standardWage_nonneg (hx : IsStandard A x R) (hR : 0 < R) (hw : 0 ≤ w) (i : ι) :
    0 ≤ standardWage A x w i := by
  unfold standardWage
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hw (hx.net_pos hR i).le

/-- **The standard system under advanced wages.**  If the real wage per unit of labour is the
fraction `w` of the standard net product and `l⬝x = 1`, then `x` is a right eigenvector of the
augmented matrix `A + b l`: `(A + b l) x = (1 + w R) / (1 + R) · x`. -/
theorem augmented_standardWage_mulVec (hx : IsStandard A x R) (hR : 0 < R) (hlab : l ⬝ᵥ x = 1) :
    augmented A (standardWage A x w) l *ᵥ x = ((1 + w * R) / (1 + R)) • x := by
  funext i
  rw [augmented_mulVec, hlab, mul_one, Pi.smul_apply, smul_eq_mul]
  simp only [standardWage, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hx.mulVec_apply]
  have : (1 + R) ≠ 0 := by linarith
  field_simp
  ring

/-- **The Marxian rate of profit in the standard system.**  With the standard wage bundle
advanced (wages as part of capital), every uniform-profit-rate equilibrium of the augmented
matrix `A + b l` has rate `ρ = R (1 − w) / (1 + w R)`. -/
theorem marx_rate_standard [Nonempty ι] (hx : IsStandard A x R) (hR : 0 < R) (hlab : l ⬝ᵥ x = 1)
    (hw : 0 ≤ w) {q : ι → ℝ} {ρ : ℝ}
    (hE : IsEquilibrium (augmented A (standardWage A x w) l) q ρ) :
    ρ = R * (1 - w) / (1 + w * R) := by
  have h1 := hE.dotProduct_eq x
  rw [augmented_standardWage_mulVec hx hR hlab, dotProduct_smul, smul_eq_mul] at h1
  have hQ : 0 < q ⬝ᵥ x :=
    Finset.sum_pos (fun i _ => mul_pos (hE.1 i) (hx.1 i)) Finset.univ_nonempty
  have hwR : 0 < 1 + w * R := by nlinarith [mul_nonneg hw hR.le]
  have hR1 : (0 : ℝ) < 1 + R := by linarith
  have h2 : (1 + ρ) * ((1 + w * R) / (1 + R)) * (q ⬝ᵥ x) = 1 * (q ⬝ᵥ x) := by
    linear_combination -h1
  have h3 := mul_right_cancel₀ hQ.ne' h2
  rw [mul_div_assoc', div_eq_one_iff_eq hR1.ne'] at h3
  rw [eq_div_iff hwR.ne']
  linear_combination h3

/-- **Sraffa's rate and Marx's rate for the same real wage.**  Under the hypotheses of S1, let the
wage `w` buy the standard wage bundle (it does: `price_standardWage`).  If the same bundle is
advanced, the Marxian equilibrium rate is `ρ = r / (1 + w R)`. -/
theorem marx_rate_eq_sraffa_rate_div [Nonempty ι] (hp : IsSraffaPrice A l p r w)
    (hx : IsStandard A x R) (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1)
    (hw : 0 ≤ w) {q : ι → ℝ} {ρ : ℝ}
    (hE : IsEquilibrium (augmented A (standardWage A x w) l) q ρ) :
    ρ = r / (1 + w * R) := by
  rw [marx_rate_standard hx hR hlab hw hE, wage_profit_linear hp hx hR hnum hlab]

/-- For `0 < w < 1`, advancing the wage strictly lowers the rate of profit: `ρ < r`. -/
theorem marx_rate_lt_sraffa_rate [Nonempty ι] (hp : IsSraffaPrice A l p r w)
    (hx : IsStandard A x R) (hR : 0 < R) (hnum : p ⬝ᵥ (x - A *ᵥ x) = 1) (hlab : l ⬝ᵥ x = 1)
    (hw : 0 < w) (hw1 : w < 1) {q : ι → ℝ} {ρ : ℝ}
    (hE : IsEquilibrium (augmented A (standardWage A x w) l) q ρ) : ρ < r := by
  rw [marx_rate_eq_sraffa_rate_div hp hx hR hnum hlab hw.le hE]
  have hr : 0 < r := by
    rw [wage_profit_linear hp hx hR hnum hlab]; exact mul_pos hR (by linarith)
  rw [div_lt_iff₀ (by nlinarith [mul_pos hw hR])]
  nlinarith [mul_pos (mul_pos hr hw) hR]

/-- Constant capital of the standard system in labour values: `Λ⬝(A x) = 1 / R` when
`l⬝x = 1`. -/
theorem standard_constCap (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) : labourValue A l ⬝ᵥ (A *ᵥ x) = 1 / R := by
  have h1 := labourValue_dotProduct_net (l := l) hA (hx.productive hR) x
  rw [hx.standard_ratio (by linarith), hlab] at h1
  rw [eq_div_iff hR.ne']
  linarith

/-- **Value magnitudes of the standard system.**  With `l⬝x = 1` and the standard wage bundle,
constant capital is `c = 1 / R`, variable capital `v = w`, surplus value `s = 1 − w`.  Marx's
maximum rate of profit `(v + s) / c` (`Grundrisse.maxProfitRate`) is the standard ratio `R`, and
Sraffa's rate `R (1 − w)` is `s / c`. -/
theorem standard_value_magnitudes (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) :
    maxProfitRate (labourValue A l ⬝ᵥ (A *ᵥ x)) (labourValue A l ⬝ᵥ standardWage A x w)
        (surplusLabour A l (standardWage A x w)) = R ∧
      surplusLabour A l (standardWage A x w) / (labourValue A l ⬝ᵥ (A *ᵥ x)) =
        R * (1 - w) := by
  rw [standard_constCap hA hx hR hlab, labourValue_standardWage hA hx hR hlab,
    surplusLabour_standardWage hA hx hR hlab]
  unfold maxProfitRate
  refine ⟨?_, by field_simp⟩
  field_simp
  ring

/-- **Marx's value rate of profit in the standard system** `s / (c + v)` equals
`R (1 − w) / (1 + w R)`, the Marxian equilibrium rate `marx_rate_standard`: in the standard
system the value rate and the price rate of profit coincide. -/
theorem profitRate_standard (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) (hw : 0 ≤ w) :
    profitRate (labourValue A l ⬝ᵥ (A *ᵥ x)) (labourValue A l ⬝ᵥ standardWage A x w)
        (surplusLabour A l (standardWage A x w)) = R * (1 - w) / (1 + w * R) := by
  rw [standard_constCap hA hx hR hlab, labourValue_standardWage hA hx hR hlab,
    surplusLabour_standardWage hA hx hR hlab]
  unfold profitRate
  have hwR : 0 < 1 + w * R := by nlinarith [mul_nonneg hw hR.le]
  rw [div_eq_div_iff (by positivity) hwR.ne']
  field_simp

/-- **Both invariance postulates hold in the standard system.**  With the standard wage bundle
advanced and output in standard proportions, at any Marxian equilibrium normalised so that total
price equals total value, total profit equals total surplus value.  (A corollary of
`balanced_growth_invariance`, since the standard system is a balanced-growth vector of `A + b l`
for this wage bundle.) -/
theorem standard_invariance [Nonempty ι] (hA : Nonneg A) (hl : ∀ i, 0 ≤ l i)
    (hx : IsStandard A x R) (hR : 0 < R) (hlab : l ⬝ᵥ x = 1) (hw : 0 ≤ w) {q : ι → ℝ} {ρ : ℝ}
    (hE : IsEquilibrium (augmented A (standardWage A x w) l) q ρ)
    (hnorm : totalPrice q x = totalValue A l x) :
    totalProfit A (standardWage A x w) l q ρ x = totalSurplusValue A (standardWage A x w) l x := by
  refine balanced_growth_invariance hA (hx.productive hR) (standardWage_nonneg hx hR hw) hl hE ?_
    hnorm
  rw [augmented_standardWage_mulVec hx hR hlab, marx_rate_standard hx hR hlab hw hE]
  have hwR : 0 < 1 + w * R := by nlinarith [mul_nonneg hw hR.le]
  have h1ρ : 1 + R * (1 - w) / (1 + w * R) = (1 + R) / (1 + w * R) := by
    field_simp; ring
  rw [h1ρ, one_div_div]

end MarxSraffa

/-! ## S6. The wage–profit frontier for an arbitrary numéraire -/

section Frontier

variable {A : Matrix ι ι ℝ} {l d x : ι → ℝ} {r R : ℝ}

/-- At `r = 0` Sraffa prices are proportional to labour values: `p = w Λ`. -/
theorem sraffaPrice_zero_rate (w : ℝ) : sraffaPrice A l 0 w = w • labourValue A l := by
  simp [sraffaPrice, labourValue]

/-- Productivity of `(1 + r) A` is inherited by lower rates. -/
theorem productive_smul_of_rate_le (hA : Nonneg A) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (hP : Productive ((1 + r₂) • A)) : Productive ((1 + r₁) • A) := by
  obtain ⟨y, hy0, hy⟩ := hP
  refine ⟨y, hy0, fun i => ?_⟩
  have h := hy i
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at h ⊢
  have hAy := mulVec_nonneg hA hy0 i
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 + r₁ ≤ 1 + r₂) hAy]

/-- The **wage–profit frontier** for the numéraire `d`: the wage `w(r) = 1 / (q(r)⬝d)` with
`q(r) = l (1 − (1 + r) A)⁻¹` the prices in wage units.  It is the wage at which the Sraffa prices
at rate `r` value `d` at one (`wageFrontier_spec`, `IsSraffaPrice.eq_wageFrontier`). -/
noncomputable def wageFrontier (A : Matrix ι ι ℝ) (l d : ι → ℝ) (r : ℝ) : ℝ :=
  1 / (wagePrice A l r ⬝ᵥ d)

/-- At `r = 0` prices in wage units are labour values, so `w(0) = 1 / Λ⬝d`: the wage commands
the amount of the numéraire that embodies one unit of labour. -/
theorem wagePrice_zero : wagePrice A l 0 = labourValue A l := by
  unfold wagePrice labourValue
  rw [add_zero, one_smul]

/-- `w(r)` and the Sraffa prices at `(r, w(r))` solve the price equations and value the
numéraire at one. -/
theorem wageFrontier_spec (hA : Nonneg A) (hr : 0 ≤ 1 + r) (hP : Productive ((1 + r) • A))
    (hd : wagePrice A l r ⬝ᵥ d ≠ 0) :
    IsSraffaPrice A l (sraffaPrice A l r (wageFrontier A l d r)) r (wageFrontier A l d r) ∧
      sraffaPrice A l r (wageFrontier A l d r) ⬝ᵥ d = 1 := by
  refine ⟨sraffaPrice_isSraffaPrice hA hr hP, ?_⟩
  rw [sraffaPrice_eq_smul_wagePrice, smul_dotProduct, smul_eq_mul, wageFrontier,
    one_div_mul_cancel hd]

/-- Conversely, below the maximum rate every Sraffa price system with `p⬝d = 1` has the wage
`w(r)`. -/
theorem IsSraffaPrice.eq_wageFrontier (hA : Nonneg A) (hr : 0 ≤ 1 + r)
    (hP : Productive ((1 + r) • A)) {p : ι → ℝ} {w : ℝ} (h : IsSraffaPrice A l p r w)
    (hd : p ⬝ᵥ d = 1) : w = wageFrontier A l d r := by
  rw [h.eq_sraffaPrice hA hr hP, smul_dotProduct, smul_eq_mul] at hd
  unfold wageFrontier wagePrice
  have hne : (l ᵥ* (1 - (1 + r) • A)⁻¹) ⬝ᵥ d ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd; exact zero_ne_one hd
  rw [eq_div_iff hne]
  exact hd

/-- The value of the numéraire in wage units is positive at nonnegative rates of profit, if `d`
uses (directly) some input whose production needs direct labour: `0 < l⬝(A d)`. -/
theorem wagePrice_dotProduct_pos (hA : Nonneg A) (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, 0 ≤ d i)
    (hlAd : 0 < l ⬝ᵥ (A *ᵥ d)) (hr : 0 < 1 + r) (hP : Productive ((1 + r) • A)) :
    0 < wagePrice A l r ⬝ᵥ d := by
  have e := congrArg (· ⬝ᵥ d) (wagePrice_eq (l := l) hA hr.le hP)
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec] at e
  have hAd : ∀ i, 0 ≤ (A *ᵥ d) i := mulVec_nonneg hA hd
  have hlq : l ⬝ᵥ (A *ᵥ d) ≤ wagePrice A l r ⬝ᵥ (A *ᵥ d) := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_wagePrice hA hr.le hP hl i) (hAd i)
  have hld : 0 ≤ l ⬝ᵥ d := Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hd i)
  nlinarith [mul_pos hr (lt_of_lt_of_le hlAd hlq)]

/-- The value of the numéraire in wage units strictly increases with the rate of profit. -/
theorem wagePrice_dotProduct_lt (hA : Nonneg A) (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, 0 ≤ d i)
    (hlAd : 0 < l ⬝ᵥ (A *ᵥ d)) {r₁ r₂ : ℝ} (h1 : 0 ≤ 1 + r₁) (h12 : r₁ < r₂)
    (hP : Productive ((1 + r₂) • A)) :
    wagePrice A l r₁ ⬝ᵥ d < wagePrice A l r₂ ⬝ᵥ d := by
  have h2 : 0 ≤ 1 + r₂ := by linarith
  have hP1 := productive_smul_of_rate_le hA h12.le hP
  have hB1 := nonneg_smul_sraffa hA h1
  have e1 := wagePrice_eq_apply (l := l) hA h1 hP1
  have e2 := wagePrice_eq_apply (l := l) hA h2 hP
  have hq₂ : ∀ i, 0 ≤ wagePrice A l r₂ i := wagePrice_nonneg hA h2 hP hl
  -- `z = q₂ − q₁` solves `z (1 − (1 + r₁) A) = c` with `c = (r₂ − r₁) q₂ A ≥ 0`
  have hc : ∀ i, 0 ≤ ((r₂ - r₁) • (wagePrice A l r₂ ᵥ* A)) i := fun i => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith) (vecMul_nonneg hA hq₂ i)
  have hz : (wagePrice A l r₂ - wagePrice A l r₁) ᵥ* (1 - (1 + r₁) • A) =
      (r₂ - r₁) • (wagePrice A l r₂ ᵥ* A) := by
    funext j
    rw [vecMul_sub, vecMul_one, vecMul_smul, sub_vecMul]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e2 j - e1 j
  have hzeq : wagePrice A l r₂ - wagePrice A l r₁ =
      ((r₂ - r₁) • (wagePrice A l r₂ ᵥ* A)) ᵥ* (1 - (1 + r₁) • A)⁻¹ := by
    rw [← hz, vecMul_vecMul, mul_nonsing_inv _ (hP1.isUnit_det hB1), vecMul_one]
  have hz0 : ∀ i, 0 ≤ (wagePrice A l r₂ - wagePrice A l r₁) i := fun i => by
    rw [hzeq]; exact hP1.vecMul_inv_nonneg hB1 hc i
  have hzc : ∀ i, ((r₂ - r₁) • (wagePrice A l r₂ ᵥ* A)) i ≤
      (wagePrice A l r₂ - wagePrice A l r₁) i := fun i => by
    have h := congrFun hz i
    rw [vecMul_sub, vecMul_one, Pi.sub_apply] at h
    have := vecMul_nonneg hB1 hz0 i
    linarith
  have hzd : ((r₂ - r₁) • (wagePrice A l r₂ ᵥ* A)) ⬝ᵥ d ≤
      (wagePrice A l r₂ - wagePrice A l r₁) ⬝ᵥ d :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hzc i) (hd i)
  rw [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec, sub_dotProduct] at hzd
  have hAd : ∀ i, 0 ≤ (A *ᵥ d) i := mulVec_nonneg hA hd
  have hlq : l ⬝ᵥ (A *ᵥ d) ≤ wagePrice A l r₂ ⬝ᵥ (A *ᵥ d) := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_wagePrice hA h2 hP hl i) (hAd i)
  nlinarith [mul_pos (sub_pos.mpr h12) (lt_of_lt_of_le hlAd hlq)]

/-- **S6. The wage–profit frontier is strictly decreasing.**  Let `A ≥ 0`, `l ≥ 0`, and let the
numéraire `d ≥ 0` use directly some produced input whose production needs direct labour,
`0 < l⬝(A d)` (this holds, e.g., if `l > 0` and `A d ≠ 0`).  Then on the set of rates `r ≥ 0` at
which `(1 + r) A` is productive, the wage `w(r)` that makes the Sraffa prices value `d` at one is
strictly decreasing.  Some such condition is needed: if `d` were produced by unassisted labour
(`A d = 0`), its price would be `w l⬝d` at every `r`, and `w(r)` would be constant. -/
theorem wageFrontier_strictAntiOn (hA : Nonneg A) (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, 0 ≤ d i)
    (hlAd : 0 < l ⬝ᵥ (A *ᵥ d)) :
    StrictAntiOn (wageFrontier A l d) {r | 0 ≤ r ∧ Productive ((1 + r) • A)} := by
  rintro r₁ ⟨h1, -⟩ r₂ ⟨-, hP2⟩ h12
  have hP1 := productive_smul_of_rate_le hA h12.le hP2
  have hpos := wagePrice_dotProduct_pos hA hl hd hlAd (by linarith : (0 : ℝ) < 1 + r₁) hP1
  have hlt := wagePrice_dotProduct_lt hA hl hd hlAd (by linarith) h12 hP2
  exact one_div_lt_one_div_of_lt hpos hlt

/-- **The frontier in the standard numéraire is a straight line.**  If `x` is a standard system
with ratio `R > 0` and `l⬝x = 1`, then for `−1 ≤ r < R` the wage in terms of the standard net
product is `w(r) = 1 − r / R`. -/
theorem wageFrontier_standard (hA : Nonneg A) (hx : IsStandard A x R) (hR : 0 < R)
    (hlab : l ⬝ᵥ x = 1) (hr : 0 ≤ 1 + r) (hrR : r < R) :
    wageFrontier A l (x - A *ᵥ x) r = 1 - r / R := by
  have hP := hx.productive_smul_of_lt (by linarith) hrR
  have hq : IsSraffaPrice A l (wagePrice A l r) r 1 := by
    have h := sraffaPrice_isSraffaPrice (l := l) (w := 1) hA hr hP
    rwa [one_smul] at h
  have hid := sraffa_standard_identity hq hx (by linarith)
  rw [hlab, one_mul] at hid
  have hQ : wagePrice A l r ⬝ᵥ (A *ᵥ x) = 1 / (R - r) := by
    rw [eq_div_iff (sub_pos.mpr hrR).ne']; linarith
  unfold wageFrontier
  rw [hx.standard_ratio (by linarith), hQ]
  have : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
  field_simp

end Frontier

/-! ## Examples

A two-sector economy with a standard system, `A = [[1/4, 1/4], [1/8, 3/8]]`, `x = (1, 1)`,
`R = 1`, `l = (1/2, 1/2)`.  At the wage `w = 1/2` of the standard net product, Sraffa's rate of
profit is `r = 1/2`; with the same real wage advanced, the Marxian rate is `ρ = 1/3`. -/

namespace SraffaExample

open Matrix

/-- Input matrix. -/
noncomputable def sA : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 1 / 4; 1 / 8, 3 / 8]

/-- Standard proportions. -/
noncomputable def sX : Fin 2 → ℝ := ![1, 1]

/-- Direct labour. -/
noncomputable def sL : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Sraffa prices at `r = 1/2`, `w = 1/2`. -/
noncomputable def sP : Fin 2 → ℝ := ![10 / 13, 16 / 13]

/-- Marxian equilibrium prices of `A + b l` with `b = (1/2)(x − A x)`. -/
noncomputable def sQ : Fin 2 → ℝ := ![2, 3]

theorem sA_nonneg : Nonneg sA := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [sA]

/-- `x = (1, 1)` is a standard system with `R = 1`. -/
theorem s_isStandard : IsStandard sA sX 1 := by
  refine ⟨fun i => by fin_cases i <;> norm_num [sX], ?_⟩
  funext i
  fin_cases i <;> simp [sA, sX, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

theorem s_labour : sL ⬝ᵥ sX = 1 := by
  simp [sL, sX, dotProduct, Fin.sum_univ_two]; norm_num

/-- `(10/13, 16/13)` are Sraffa prices at `r = 1/2`, `w = 1/2`, in the standard numéraire. -/
theorem s_sraffaPrice :
    IsSraffaPrice sA sL sP (1 / 2) (1 / 2) ∧ sP ⬝ᵥ (sX - sA *ᵥ sX) = 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [sA, sL, sP, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [sA, sX, sP, dotProduct, Fin.sum_univ_two]; norm_num

/-- The standard wage bundle at `w = 1/2` is `b = (1/4, 1/4)`. -/
theorem s_standardWage : standardWage sA sX (1 / 2) = ![1 / 4, 1 / 4] := by
  rw [standardWage, s_isStandard.2]
  funext i
  fin_cases i <;> simp [sX] <;> norm_num

/-- `(2, 3)` is a Marxian equilibrium of `A + b l` at `ρ = 1/3`, with `b = (1/2)(x − A x)`. -/
theorem s_marx_equilibrium :
    IsEquilibrium (augmented sA (standardWage sA sX (1 / 2)) sL) sQ (1 / 3) := by
  refine ⟨fun i => by fin_cases i <;> norm_num [sQ], fun j => ?_⟩
  rw [s_standardWage, augmented_vecMul]
  fin_cases j <;> simp [sA, sL, sQ, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- **The two conventions give different rates for the same real wage.**  In this economy every
Sraffa price system in the standard numéraire with `w = 1/2` has `r = 1/2`, and every Marxian
equilibrium with the same real wage advanced has `ρ = 1/3 = r / (1 + w R)`. -/
theorem s_rates {p q : Fin 2 → ℝ} {r ρ : ℝ} (hp : IsSraffaPrice sA sL p r (1 / 2))
    (hnum : p ⬝ᵥ (sX - sA *ᵥ sX) = 1)
    (hE : IsEquilibrium (augmented sA (standardWage sA sX (1 / 2)) sL) q ρ) :
    r = 1 / 2 ∧ ρ = 1 / 3 := by
  have h1 := wage_profit_linear hp s_isStandard one_pos hnum s_labour
  have h2 := marx_rate_standard s_isStandard one_pos s_labour (by norm_num) hE
  constructor
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- **The standard system is not a balanced-growth vector of `A + b l` in general.**  For the
wage bundle `b = (0, 1/2)`, which is not proportional to the standard net product, `x` is not an
eigenvector of `A + b l`. -/
theorem s_not_augmented_eigenvector :
    ¬ ∃ μ : ℝ, augmented sA ![0, 1 / 2] sL *ᵥ sX = μ • sX := by
  rintro ⟨μ, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [augmented_mulVec] at h0 h1
  simp [sA, sX, sL, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  linarith

end SraffaExample

/-- **The balanced-growth vector of `Grundrisse/Transformation.lean` is not a standard system.**
In the example economy of that file, the output vector `(1, 3)` is a right eigenvector of the
augmented matrix `A + b l` (`Bortkiewicz.exXb_balanced`), but it is not an eigenvector of `A`, so
it is not Sraffa's standard system for any `R`. -/
theorem exXb_not_isStandard : ¬ ∃ R : ℝ, IsStandard Bortkiewicz.exA Bortkiewicz.exXb R := by
  rintro ⟨R, -, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Bortkiewicz.exA, Bortkiewicz.exXb, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  linarith

end Grundrisse
