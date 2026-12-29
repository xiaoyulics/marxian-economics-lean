import Grundrisse.Equilibrium
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The transformation problem

Marx (*Capital* Vol. III, Part II) claimed that the transformation of labour values into prices
of production preserves two aggregates: total price equals total value, and total profit equals
total surplus value.  Bortkiewicz showed that in general the two "invariance postulates" cannot
hold together.  This file makes the aggregate statements precise in the linear model of
`Grundrisse.Basic` and proves:

* `totalValue_sub_cost`: the aggregate value identity `Λ⬝x − Λ⬝(M x) = S` (total value minus
  value of the capital advanced equals total surplus value), derived from `Λ = Λ A + l`;
* `invariance_iff`: at an equilibrium normalised so that total price equals total value, total
  profit equals total surplus value **iff** the aggregate value rate of profit
  `S / Λ⬝(M x)` equals the price rate `r`;
* (a) `balanced_growth_invariance`: both postulates hold when gross output is in the
  balanced-growth proportions of the augmented matrix, `M x = x / (1 + r)` (the proportions in
  which the economy grows at the rate of profit when all profits are reinvested).  This is not
  Sraffa's standard system, which is an eigenvector of `A` with wages paid post factum;
* (b) `new_interpretation`: the accounting identity of the Duménil–Foley New Interpretation,
  which needs no equilibrium;
* (c) `equal_composition_invariance`: both postulates hold for *every* output vector when all
  sectors have equal value compositions (no proportionality of prices and values is needed);
* (d) `bortkiewicz_impossibility`: an explicit two-sector economy with rational data in which no
  equilibrium price vector satisfies both postulates; in the same economy with output in
  balanced-growth proportions both hold (`ex_balanced_growth_invariance`).

Conventions are those of `Grundrisse.Basic`: `M = augmented A b l = A + b l`, quantities are
column vectors, prices and values are row vectors.
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Aggregates -/

section Aggregates

/-- Total value `Λ ⬝ x` of the gross output vector `x`. -/
noncomputable def totalValue (A : Matrix ι ι ℝ) (l x : ι → ℝ) : ℝ := labourValue A l ⬝ᵥ x

/-- Total price `p ⬝ x` of the gross output vector `x`. -/
noncomputable def totalPrice (p x : ι → ℝ) : ℝ := p ⬝ᵥ x

/-- Total surplus value `S = Σ_j s_j x_j` produced with the gross output vector `x`. -/
noncomputable def totalSurplusValue (A : Matrix ι ι ℝ) (b l x : ι → ℝ) : ℝ :=
  ∑ j, surplusValue A b l j * x j

/-- Total profit `Π = r · p ⬝ (M x)`: the profit rate times the price of the capital advanced
(means of production and wage goods). -/
noncomputable def totalProfit (A : Matrix ι ι ℝ) (b l p : ι → ℝ) (r : ℝ) (x : ι → ℝ) : ℝ :=
  r * (p ⬝ᵥ (augmented A b l *ᵥ x))

variable {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- Total surplus value is surplus labour per hour times total living labour:
`S = (1 − Λ⬝b)(l⬝x)`. -/
theorem totalSurplusValue_eq (x : ι → ℝ) :
    totalSurplusValue A b l x = (1 - labourValue A l ⬝ᵥ b) * (l ⬝ᵥ x) := by
  unfold totalSurplusValue surplusValue
  generalize (1 - labourValue A l ⬝ᵥ b) = σ
  rw [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The capital advanced, valued at labour values, is `Λ M = Λ A + (Λ⬝b) l`. -/
lemma labourValue_vecMul_augmented :
    labourValue A l ᵥ* augmented A b l =
      labourValue A l ᵥ* A + (labourValue A l ⬝ᵥ b) • l := by
  funext j
  rw [augmented_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **Aggregate value identity.**  Total value minus the value of the capital advanced equals
total surplus value: `Λ⬝x − Λ⬝(M x) = S`.  This is the aggregate form of Marx's
decomposition `Λ_j = c_j + v_j + s_j` (*Capital* Vol. I, Part III), and follows from
`Λ = Λ A + l`. -/
theorem totalValue_sub_cost (hA : Nonneg A) (hP : Productive A) (x : ι → ℝ) :
    labourValue A l ⬝ᵥ x - labourValue A l ⬝ᵥ (augmented A b l *ᵥ x) =
      totalSurplusValue A b l x := by
  have hΛ : labourValue A l ⬝ᵥ x = (labourValue A l ᵥ* A) ⬝ᵥ x + l ⬝ᵥ x := by
    have := congrArg (· ⬝ᵥ x) (labourValue_eq hA hP l)
    simpa only [add_dotProduct] using this
  rw [totalSurplusValue_eq, dotProduct_mulVec, labourValue_vecMul_augmented, add_dotProduct,
    smul_dotProduct, smul_eq_mul, hΛ]
  ring

/-- At an equilibrium the price of any output vector is `(1 + r)` times the price of the capital
advanced to produce it: `p⬝x = (1 + r) p⬝(M x)`. -/
lemma IsEquilibrium.dotProduct_eq {M : Matrix ι ι ℝ} {p : ι → ℝ} {r : ℝ}
    (hE : IsEquilibrium M p r) (x : ι → ℝ) :
    p ⬝ᵥ x = (1 + r) * (p ⬝ᵥ (M *ᵥ x)) := by
  have hp : p = (1 + r) • (p ᵥ* M) := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul]; exact hE.2 j
  conv_lhs => rw [hp]
  rw [smul_dotProduct, dotProduct_mulVec, smul_eq_mul]

/-- At an equilibrium, total profit is the share `r / (1 + r)` of total price:
`(1 + r) Π = r · p⬝x`. -/
theorem IsEquilibrium.totalProfit_mul {p : ι → ℝ} {r : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (x : ι → ℝ) :
    (1 + r) * totalProfit A b l p r x = r * totalPrice p x := by
  rw [totalProfit, totalPrice, hE.dotProduct_eq x]; ring

/-- **When do the two invariance postulates hold together?**  Take an equilibrium `(p, r)` and
normalise prices so that total price equals total value (`p⬝x = Λ⬝x`).  Then total profit
equals total surplus value iff `(1 + r) Λ⬝(M x) = Λ⬝x`, i.e. iff the aggregate *value* rate of
profit `S / Λ⬝(M x)` equals the *price* rate of profit `r`.

This is the aggregate form of the problem raised by Bortkiewicz (1907, "Zur Berichtigung der
grundlegenden theoretischen Konstruktion von Marx im dritten Band des *Kapital*") and analysed by
Seton (1957, "The 'transformation problem'", Review of Economic Studies 24). -/
theorem invariance_iff [Nonempty ι] (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r)
    {x : ι → ℝ} (hnorm : totalPrice p x = totalValue A l x) :
    totalProfit A b l p r x = totalSurplusValue A b l x ↔
      (1 + r) * (labourValue A l ⬝ᵥ (augmented A b l *ᵥ x)) = labourValue A l ⬝ᵥ x := by
  have hr : 0 < 1 + r := hE.one_add_pos (augmented_nonneg hA hb hl)
  have h1 := hE.totalProfit_mul x
  rw [hnorm, totalValue] at h1
  have h2 := (totalValue_sub_cost (b := b) (l := l) hA hP x).symm
  constructor
  · intro h
    linear_combination -h1 + (1 + r) * h + (1 + r) * h2
  · intro h
    apply mul_left_cancel₀ hr.ne'
    linear_combination h1 - (1 + r) * h2 + h

end Aggregates

/-! ## (a) Balanced-growth proportions of the augmented matrix -/

section BalancedGrowth

variable [Nonempty ι] {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- In balanced-growth proportions the aggregate value rate of profit equals the equilibrium
rate: `S = r · Λ⬝(M x)` whenever `M x = x / (1 + r)`.  No price normalisation is needed. -/
theorem balanced_growth_value_rate (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r)
    {x : ι → ℝ} (hx : augmented A b l *ᵥ x = (1 / (1 + r)) • x) :
    totalSurplusValue A b l x = r * (labourValue A l ⬝ᵥ (augmented A b l *ᵥ x)) := by
  have hr : 0 < 1 + r := hE.one_add_pos (augmented_nonneg hA hb hl)
  rw [← totalValue_sub_cost hA hP x, hx, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- **Invariance in balanced-growth proportions.**  If gross output `x` is a right eigenvector
of the augmented matrix for the equilibrium rate, `M x = x / (1 + r)` (the economy reproduces
itself on an expanded scale at the rate `r`, as when all profits are reinvested), and prices are
normalised so that total price equals total value, then total profit equals total surplus value.
Such an `x` exists when the augmented matrix is irreducible (`exists_balanced_growth` and
`transformation_indecomposable` in `Grundrisse/Existence.lean`).  Sraffa's standard system
(Sraffa 1960, ch. IV) is a different object: an eigenvector of `A`, with wages paid post factum;
see `Grundrisse/Sraffa.lean`. -/
theorem balanced_growth_invariance (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r)
    {x : ι → ℝ} (hx : augmented A b l *ᵥ x = (1 / (1 + r)) • x)
    (hnorm : totalPrice p x = totalValue A l x) :
    totalProfit A b l p r x = totalSurplusValue A b l x := by
  have hr : 0 < 1 + r := hE.one_add_pos (augmented_nonneg hA hb hl)
  refine (invariance_iff hA hP hb hl hE hnorm).mpr ?_
  rw [hx, dotProduct_smul, smul_eq_mul]
  field_simp

end BalancedGrowth

/-! ## (b) The New Interpretation -/

section NewInterpretation

/-- Net product `y = x − A x`. -/
def netProduct (A : Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ := x - A *ᵥ x

/-- The monetary expression of labour time (MELT) `μ = p⬝y / Λ⬝y`: money value added per hour
of living labour. -/
noncomputable def melt (A : Matrix ι ι ℝ) (l p x : ι → ℝ) : ℝ :=
  (p ⬝ᵥ netProduct A x) / (labourValue A l ⬝ᵥ netProduct A x)

/-- The money wage per hour, `w = p⬝b`. -/
noncomputable def moneyWage (p b : ι → ℝ) : ℝ := p ⬝ᵥ b

variable {A : Matrix ι ι ℝ} {l : ι → ℝ}

/-- The labour value of the net product is total living labour: `Λ⬝(x − A x) = l⬝x`. -/
theorem labourValue_dot_netProduct (hA : Nonneg A) (hP : Productive A) (x : ι → ℝ) :
    labourValue A l ⬝ᵥ netProduct A x = l ⬝ᵥ x := by
  have hΛ : labourValue A l ⬝ᵥ x = (labourValue A l ᵥ* A) ⬝ᵥ x + l ⬝ᵥ x := by
    have := congrArg (· ⬝ᵥ x) (labourValue_eq hA hP l)
    simpa only [add_dotProduct] using this
  rw [netProduct, dotProduct_sub, dotProduct_mulVec, hΛ]
  ring

/-- The money value of the net product is the MELT times total living labour:
`p⬝y = μ · (l⬝x)`. -/
theorem netProduct_price_eq_melt_mul (hA : Nonneg A) (hP : Productive A) (p x : ι → ℝ)
    (hΛy : labourValue A l ⬝ᵥ netProduct A x ≠ 0) :
    p ⬝ᵥ netProduct A x = melt A l p x * (l ⬝ᵥ x) := by
  rw [melt, ← labourValue_dot_netProduct hA hP x]
  field_simp

/-- **The New Interpretation, accounting identity** (Duménil 1980, *De la valeur aux prix de
production*; Foley 1982, "The value of money, the value of labor power, and the Marxian
transformation problem", Review of Radical Political Economics 14(2)).  This is an identity:
its content lies in the definitions it makes precise.  Let `y = x − A x` be the net product, `μ = p⬝y / Λ⬝y` the MELT and `w = p⬝b` the
money wage.  Define the value of labour power as `w / μ` (the labour time the wage commands) and
surplus value as `l⬝x − (w / μ)(l⬝x)`.  Then aggregate profit (net product minus wages) equals
the MELT times surplus value.  The identity holds for **any** price vector `p`, equilibrium or
not; it needs `μ ≠ 0`, i.e. the net product has nonzero price. -/
theorem new_interpretation (hA : Nonneg A) (hP : Productive A) (b p x : ι → ℝ)
    (hΛy : 0 < labourValue A l ⬝ᵥ netProduct A x) (hpy : p ⬝ᵥ netProduct A x ≠ 0) :
    p ⬝ᵥ netProduct A x - moneyWage p b * (l ⬝ᵥ x) =
      melt A l p x * (l ⬝ᵥ x - (moneyWage p b / melt A l p x) * (l ⬝ᵥ x)) := by
  have hμ : melt A l p x ≠ 0 := div_ne_zero hpy hΛy.ne'
  rw [netProduct_price_eq_melt_mul hA hP p x hΛy.ne', mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hμ]

/-- At an equilibrium, New-Interpretation profit (net product minus wages) is exactly total
profit `r · p⬝(M x)`, for every output vector `x`. -/
theorem IsEquilibrium.netProduct_sub_wages {b : ι → ℝ} {p : ι → ℝ} {r : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (x : ι → ℝ) :
    p ⬝ᵥ netProduct A x - moneyWage p b * (l ⬝ᵥ x) = totalProfit A b l p r x := by
  have hMx : augmented A b l *ᵥ x = A *ᵥ x + (l ⬝ᵥ x) • b := by
    funext i
    rw [augmented_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h := hE.dotProduct_eq x
  rw [hMx, dotProduct_add, dotProduct_smul, smul_eq_mul] at h
  rw [totalProfit, hMx, dotProduct_add, dotProduct_smul, smul_eq_mul, netProduct,
    dotProduct_sub, moneyWage, h]
  ring

/-- **New Interpretation at an equilibrium.**  Total profit `r · p⬝(M x)` equals the MELT times
New-Interpretation surplus value. -/
theorem IsEquilibrium.totalProfit_eq_melt_mul (hA : Nonneg A) (hP : Productive A)
    {b p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r) (x : ι → ℝ)
    (hΛy : 0 < labourValue A l ⬝ᵥ netProduct A x) (hpy : p ⬝ᵥ netProduct A x ≠ 0) :
    totalProfit A b l p r x =
      melt A l p x * (l ⬝ᵥ x - (moneyWage p b / melt A l p x) * (l ⬝ᵥ x)) := by
  rw [← hE.netProduct_sub_wages x, new_interpretation hA hP b p x hΛy hpy]

end NewInterpretation

/-! ## (c) Equal value compositions -/

section EqualComposition

variable [Nonempty ι] {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- With equal value compositions, labour values satisfy `Λ = (1 + ρ) Λ M`. -/
lemma labourValue_eq_of_equal_composition (hA : Nonneg A) (hP : Productive A) {ρ : ℝ}
    (heq : ∀ j, surplusValue A b l j = ρ * (constCap A l j + varCap A b l j)) (j : ι) :
    labourValue A l j = (1 + ρ) * (labourValue A l ᵥ* augmented A b l) j := by
  rw [value_decomposition (b := b) hA hP j, heq j, ← cost_eq_vecMul_augmented]; ring

/-- With equal value compositions and positive direct labour, labour values are themselves
equilibrium prices with profit rate `ρ`. -/
theorem values_isEquilibrium_of_equal_composition (hA : Nonneg A) (hP : Productive A)
    (hl : ∀ i, 0 < l i) {ρ : ℝ}
    (heq : ∀ j, surplusValue A b l j = ρ * (constCap A l j + varCap A b l j)) :
    IsEquilibrium (augmented A b l) (labourValue A l) ρ :=
  ⟨fun i => lt_of_lt_of_le (hl i) (le_labourValue hA hP (fun k => (hl k).le) i),
    labourValue_eq_of_equal_composition hA hP heq⟩

/-- **Equal organic compositions** (Marx, *Capital* Vol. III, ch. 9: when all capitals have the
same composition, prices of production equal values).  If every sector has the same value rate
of profit `ρ`, then at **any** equilibrium `(p, r)` we have `r = ρ`, and for **every** output
vector `x`, normalising `p⬝x = Λ⬝x` makes total profit equal total surplus value.  Proportionality
of `p` and `Λ` is not needed (and without indecomposability it may fail); what matters is that
`p` and `Λ` are both left eigenvectors of `M` for the same eigenvalue `1 / (1 + ρ)`. -/
theorem equal_composition_invariance (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 < l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r)
    {ρ : ℝ} (hρ : 0 < 1 + ρ)
    (heq : ∀ j, surplusValue A b l j = ρ * (constCap A l j + varCap A b l j))
    {x : ι → ℝ} (hnorm : totalPrice p x = totalValue A l x) :
    r = ρ ∧ totalProfit A b l p r x = totalSurplusValue A b l x := by
  have hrρ : r = ρ := price_rate_eq_value_rate hA hP hb hl hE hρ heq
  refine ⟨hrρ, (invariance_iff hA hP hb (fun i => (hl i).le) hE hnorm).mpr ?_⟩
  have hΛ := (values_isEquilibrium_of_equal_composition hA hP hl heq).dotProduct_eq x
  rw [hrρ, hΛ]

end EqualComposition

/-! ## (d) A Bortkiewicz-type impossibility -/

section Uniqueness

variable {A : Matrix ι ι ℝ} {l : ι → ℝ}

/-- Labour values are the unique solution of `Λ (1 − A) = l`. -/
theorem labourValue_eq_of_vecMul (hA : Nonneg A) (hP : Productive A) {Λ₀ : ι → ℝ}
    (h : Λ₀ ᵥ* (1 - A) = l) : labourValue A l = Λ₀ := by
  rw [labourValue, ← h, vecMul_vecMul, mul_nonsing_inv _ (hP.isUnit_det hA), vecMul_one]

end Uniqueness

namespace Bortkiewicz

/-! Two commodities.  Good 1 is produced with `1/2` of good 1 and `1/2` of good 2 per unit, good 2
with `1/10` of good 1 and `3/10` of good 2; each needs `1/2` hour of labour per unit.  Workers
receive `1/2` unit of good 2 per hour.  Then:

* labour values are `Λ = (2, 1)`, value of labour power `Λ⬝b = 1/2`, so the rate of surplus
  value is 100%;
* `p = (5, 2)` with money wage `p⬝b = 1` supports the uniform profit rate `r = 1/4`;
* the value rates of profit are `1/7` in sector 1 and `1/3` in sector 2;
* for gross output `x = (1, 2)` (which more than reproduces its inputs, `M x = (7/10, 37/20)`),
  total value is `4`, the normalised prices are `(20/9, 8/9)`, total profit is `4/5` and total
  surplus value is `3/4`. -/

/-- Input matrix: `exA i j` is the amount of good `i` used per unit of good `j`. -/
noncomputable def exA : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 10; 1 / 2, 3 / 10]
/-- Direct labour per unit of output. -/
noncomputable def exL : Fin 2 → ℝ := ![1 / 2, 1 / 2]
/-- Real wage per hour: workers consume only good 2. -/
noncomputable def exB : Fin 2 → ℝ := ![0, 1 / 2]
/-- Equilibrium prices (money wage `1`). -/
noncomputable def exP : Fin 2 → ℝ := ![5, 2]
/-- Equilibrium prices normalised so that total price equals total value for `exX`. -/
noncomputable def exPn : Fin 2 → ℝ := ![20 / 9, 8 / 9]
/-- The equilibrium rate of profit. -/
noncomputable def exR : ℝ := 1 / 4
/-- Gross output. -/
noncomputable def exX : Fin 2 → ℝ := ![1, 2]

lemma exA_nonneg : Nonneg exA := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [exA]

lemma exA_productive : Productive exA := by
  refine ⟨![1, 1], fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
  fin_cases i <;> simp [exA, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

lemma exB_nonneg : ∀ i, 0 ≤ exB i := by
  intro i; fin_cases i <;> norm_num [exB]

lemma exL_pos : ∀ i, 0 < exL i := by
  intro i; fin_cases i <;> norm_num [exL]

lemma exX_nonneg : ∀ i, 0 ≤ exX i := by
  intro i; fin_cases i <;> norm_num [exX]

/-- Labour values are `(2, 1)`. -/
theorem ex_labourValue : labourValue exA exL = ![2, 1] := by
  refine labourValue_eq_of_vecMul exA_nonneg exA_productive ?_
  funext j
  fin_cases j <;> simp [exA, exL, vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] <;>
    norm_num

/-- `(5, 2)` with `r = 1/4` is an equilibrium. -/
theorem ex_equilibrium : IsEquilibrium (augmented exA exB exL) exP exR := by
  refine ⟨fun i => by fin_cases i <;> norm_num [exP], fun j => ?_⟩
  rw [augmented_vecMul]
  fin_cases j <;> simp [exA, exB, exL, exP, exR, vecMul, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- So are the normalised prices `(20/9, 8/9)`. -/
theorem ex_equilibrium_normalised : IsEquilibrium (augmented exA exB exL) exPn exR := by
  refine ⟨fun i => by fin_cases i <;> norm_num [exPn], fun j => ?_⟩
  rw [augmented_vecMul]
  fin_cases j <;> simp [exA, exB, exL, exPn, exR, vecMul, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- Sectoral value rates of profit are `1/7` and `1/3`: compositions are unequal. -/
theorem ex_value_rates :
    surplusValue exA exB exL 0 = 1 / 7 * (constCap exA exL 0 + varCap exA exB exL 0) ∧
      surplusValue exA exB exL 1 = 1 / 3 * (constCap exA exL 1 + varCap exA exB exL 1) := by
  simp only [surplusValue, constCap, varCap, ex_labourValue]
  constructor <;> simp [exA, exB, exL, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The capital advanced for `x = (1, 2)` is `M x = (7/10, 37/20) ≤ x`. -/
theorem ex_capital : augmented exA exB exL *ᵥ exX = ![7 / 10, 37 / 20] := by
  funext i
  rw [augmented_mulVec]
  fin_cases i <;> simp [exA, exB, exL, exX, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The aggregates: total value `4`, total price `4` (normalised), total profit `4/5`, total
surplus value `3/4`. -/
theorem ex_aggregates :
    totalValue exA exL exX = 4 ∧ totalPrice exPn exX = 4 ∧
      totalProfit exA exB exL exPn exR exX = 4 / 5 ∧
      totalSurplusValue exA exB exL exX = 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [totalValue, ex_labourValue]; simp [exX, dotProduct, Fin.sum_univ_two]; norm_num
  · simp [totalPrice, exPn, exX, dotProduct, Fin.sum_univ_two]; norm_num
  · rw [totalProfit, ex_capital]; simp [exPn, exR, dotProduct, Fin.sum_univ_two]; norm_num
  · rw [totalSurplusValue_eq, ex_labourValue]
    simp [exB, exL, exX, dotProduct, Fin.sum_univ_two]; norm_num

/-- **A Bortkiewicz-type impossibility** (Bortkiewicz 1907, "Zur Berichtigung der grundlegenden
theoretischen Konstruktion von Marx im dritten Band des *Kapital*", Jahrbücher für
Nationalökonomie und Statistik; see also Seton 1957).  In the two-sector economy above, with
gross output `x = (1, 2)`, **no** equilibrium price vector makes total price equal total value
and total profit equal total surplus value at the same time.  The statement quantifies over all
equilibria, so it does not depend on a choice of normalisation. -/
theorem bortkiewicz_impossibility :
    ¬ ∃ (p : Fin 2 → ℝ) (r : ℝ), IsEquilibrium (augmented exA exB exL) p r ∧
      totalPrice p exX = totalValue exA exL exX ∧
      totalProfit exA exB exL p r exX = totalSurplusValue exA exB exL exX := by
  rintro ⟨p, r, hE, hnorm, hinv⟩
  have hM := augmented_nonneg exA_nonneg exB_nonneg (fun i => (exL_pos i).le)
  have hr : r = exR := hE.rate_unique hM ex_equilibrium
  have key := (invariance_iff exA_nonneg exA_productive exB_nonneg (fun i => (exL_pos i).le) hE
    hnorm).mp hinv
  rw [hr, ex_capital, ex_labourValue] at key
  simp [exR, exX, dotProduct, Fin.sum_univ_two] at key
  norm_num at key

/-- The concrete witness: the normalised equilibrium `(20/9, 8/9)` gives equal total price and
total value but total profit `4/5 ≠ 3/4 =` total surplus value. -/
theorem ex_profit_ne_surplus :
    totalPrice exPn exX = totalValue exA exL exX ∧
      totalProfit exA exB exL exPn exR exX ≠ totalSurplusValue exA exB exL exX := by
  obtain ⟨h1, h2, h3, h4⟩ := ex_aggregates
  refine ⟨by rw [h1, h2], by rw [h3, h4]; norm_num⟩

/-! ### The same economy in balanced-growth proportions

With gross output `(1, 3)` the economy reproduces itself at the rate of profit:
`M (1, 3) = (4/5) (1, 3)` and `4/5 = 1 / (1 + 1/4)`.  So the hypothesis of
`balanced_growth_invariance` is met, and both postulates hold, where for `(1, 2)` they cannot. -/

/-- Gross output in balanced-growth proportions. -/
noncomputable def exXb : Fin 2 → ℝ := ![1, 3]

/-- Equilibrium prices normalised so that total price equals total value at `exXb`:
`(5/11) (5, 2)`. -/
noncomputable def exPb : Fin 2 → ℝ := ![25 / 11, 10 / 11]

theorem exXb_balanced : augmented exA exB exL *ᵥ exXb = (1 / (1 + exR)) • exXb := by
  funext i
  rw [augmented_mulVec]
  fin_cases i <;> simp [exA, exB, exL, exXb, exR, mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

theorem exPb_equilibrium : IsEquilibrium (augmented exA exB exL) exPb exR := by
  refine ⟨fun i => by fin_cases i <;> norm_num [exPb], fun j => ?_⟩
  rw [augmented_vecMul]
  fin_cases j <;> simp [exA, exB, exL, exPb, exR, vecMul, dotProduct, Fin.sum_univ_two] <;>
    norm_num

theorem exPb_normalised : totalPrice exPb exXb = totalValue exA exL exXb := by
  rw [totalValue, ex_labourValue]
  simp [totalPrice, exPb, exXb, dotProduct, Fin.sum_univ_two]
  norm_num

/-- In balanced-growth proportions both invariance postulates hold in the Bortkiewicz economy:
total price equals total value (`5`) and total profit equals total surplus value (`1`). -/
theorem ex_balanced_growth_invariance :
    totalPrice exPb exXb = totalValue exA exL exXb ∧
      totalProfit exA exB exL exPb exR exXb = totalSurplusValue exA exB exL exXb ∧
      totalSurplusValue exA exB exL exXb = 1 :=
  ⟨exPb_normalised,
    balanced_growth_invariance exA_nonneg exA_productive exB_nonneg (fun i => (exL_pos i).le)
      exPb_equilibrium exXb_balanced exPb_normalised,
    by rw [totalSurplusValue_eq, ex_labourValue]
       simp [exB, exL, exXb, dotProduct, Fin.sum_univ_two]
       norm_num⟩

end Bortkiewicz

end Grundrisse
