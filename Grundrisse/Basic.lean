import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Linear Marxian economics: productive matrices and labour values

Conventions.  `ι` is a finite set of produced commodities.

* `A : Matrix ι ι ℝ` is the input matrix: `A i j` is the amount of commodity `i` used up in
  producing one unit of commodity `j`.
* `l : ι → ℝ` is direct labour per unit of output (a row vector).
* `b : ι → ℝ` is the real-wage bundle consumed per unit of labour (a column vector).

Quantities are column vectors and act on the right of a matrix (`A *ᵥ x`); labour values and
prices are row vectors and act on the left (`p ᵥ* A`).

Nothing in this file uses the Perron–Frobenius theorem: inverse-positivity of `1 - A` is
proved by a minimum-ratio argument.
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise nonnegative square matrix. -/
def Nonneg (A : Matrix ι ι ℝ) : Prop := ∀ i j, 0 ≤ A i j

/-- A matrix is *productive* if some nonnegative activity vector yields a strictly positive
net product in every commodity. -/
def Productive (A : Matrix ι ι ℝ) : Prop :=
  ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ i, (A *ᵥ x) i < x i

section Basic

variable {A : Matrix ι ι ℝ}

lemma mulVec_apply' (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    (A *ᵥ x) i = ∑ j, A i j * x j := rfl

lemma vecMul_apply' (A : Matrix ι ι ℝ) (p : ι → ℝ) (j : ι) :
    (p ᵥ* A) j = ∑ i, p i * A i j := rfl

lemma Nonneg.transpose (hA : Nonneg A) : Nonneg Aᵀ := fun i j => hA j i

lemma mulVec_nonneg (hA : Nonneg A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    0 ≤ (A *ᵥ x) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hx j)

lemma vecMul_nonneg (hA : Nonneg A) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (j : ι) :
    0 ≤ (p ᵥ* A) j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA i j)

lemma mulVec_mono (hA : Nonneg A) {x y : ι → ℝ} (hxy : ∀ i, x i ≤ y i) (i : ι) :
    (A *ᵥ x) i ≤ (A *ᵥ y) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hA i j)

lemma vecMul_mono (hA : Nonneg A) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) (j : ι) :
    (p ᵥ* A) j ≤ (q ᵥ* A) j :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpq i) (hA i j)

lemma mulVec_const_mul (A : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) (i : ι) :
    (A *ᵥ fun j => t * x j) i = t * (A *ᵥ x) i := by
  simp only [mulVec_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vecMul_const_mul (A : Matrix ι ι ℝ) (t : ℝ) (p : ι → ℝ) (j : ι) :
    ((fun i => t * p i) ᵥ* A) j = t * (p ᵥ* A) j := by
  simp only [vecMul_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma one_sub_mulVec_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    ((1 - A) *ᵥ x) i = x i - (A *ᵥ x) i := by
  rw [sub_mulVec, one_mulVec]; rfl

/-- The activity vector witnessing productivity is strictly positive. -/
lemma pos_of_productive_witness (hA : Nonneg A) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, (A *ᵥ x) i < x i) (i : ι) : 0 < x i :=
  lt_of_le_of_lt (mulVec_nonneg hA hx0 i) (hx i)

/-- **Inverse positivity** (minimum-ratio argument).  If `A ≥ 0` is productive and
`(1 - A) z ≥ 0`, then `z ≥ 0`. -/
theorem Productive.nonneg_of_sub_nonneg (hA : Nonneg A) (hP : Productive A) {z : ι → ℝ}
    (hz : ∀ i, 0 ≤ z i - (A *ᵥ z) i) (i : ι) : 0 ≤ z i := by
  obtain ⟨x, hx0, hx⟩ := hP
  have hxpos := pos_of_productive_witness hA hx0 hx
  by_contra hneg
  push Not at hneg
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun j => z j / x j) ⟨i, Finset.mem_univ _⟩
  set t := z k / x k with ht_def
  have ht : t < 0 :=
    lt_of_le_of_lt (hk i (Finset.mem_univ _)) (div_neg_of_neg_of_pos hneg (hxpos i))
  have hzt : ∀ j, t * x j ≤ z j := fun j => by
    have := hk j (Finset.mem_univ _)
    rwa [le_div_iff₀ (hxpos j)] at this
  have hzk : z k = t * x k := by
    rw [ht_def]; field_simp [(hxpos k).ne']
  have h1 : t * (A *ᵥ x) k ≤ (A *ᵥ z) k := by
    rw [← mulVec_const_mul]; exact mulVec_mono hA hzt k
  have h2 := hz k
  have h3 : t * (x k - (A *ᵥ x) k) < 0 := mul_neg_of_neg_of_pos ht (sub_pos.mpr (hx k))
  rw [mul_sub] at h3
  linarith

/-- A productive nonnegative matrix has `1 - A` invertible. -/
theorem Productive.isUnit_one_sub (hA : Nonneg A) (hP : Productive A) : IsUnit (1 - A) := by
  rw [← mulVec_injective_iff_isUnit]
  intro z w hzw
  have k1 : ∀ i, 0 ≤ (z - w) i - (A *ᵥ (z - w)) i := fun i => by
    rw [← one_sub_mulVec_apply, mulVec_sub, hzw, sub_self]; rfl
  have k2 : ∀ i, 0 ≤ (w - z) i - (A *ᵥ (w - z)) i := fun i => by
    rw [← one_sub_mulVec_apply, mulVec_sub, hzw, sub_self]; rfl
  funext i
  have h1 := hP.nonneg_of_sub_nonneg hA k1 i
  have h2 := hP.nonneg_of_sub_nonneg hA k2 i
  simp only [Pi.sub_apply] at h1 h2
  linarith

lemma Productive.isUnit_det (hA : Nonneg A) (hP : Productive A) : IsUnit (1 - A).det :=
  (isUnit_iff_isUnit_det _).mp (hP.isUnit_one_sub hA)

/-- **Leontief inverse is nonnegative.** -/
theorem Productive.inv_nonneg (hA : Nonneg A) (hP : Productive A) : Nonneg (1 - A)⁻¹ := by
  intro i j
  set L := (1 - A)⁻¹ with hL
  have hmul : (1 - A) * L = 1 := mul_nonsing_inv _ (hP.isUnit_det hA)
  have hmul' : L - A * L = 1 := by rw [← hmul, Matrix.sub_mul, Matrix.one_mul]
  refine hP.nonneg_of_sub_nonneg hA (z := fun k => L k j) (fun k => ?_) i
  have := congrFun (congrFun hmul' k) j
  simp only [Matrix.sub_apply, mul_apply] at this
  show 0 ≤ L k j - ∑ m, A k m * L m j
  rw [this, one_apply]
  split_ifs <;> norm_num

lemma Productive.inv_mulVec_nonneg (hA : Nonneg A) (hP : Productive A) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (i : ι) : 0 ≤ ((1 - A)⁻¹ *ᵥ c) i :=
  mulVec_nonneg (hP.inv_nonneg hA) hc i

lemma Productive.vecMul_inv_nonneg (hA : Nonneg A) (hP : Productive A) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (j : ι) : 0 ≤ (c ᵥ* (1 - A)⁻¹) j :=
  vecMul_nonneg (hP.inv_nonneg hA) hc j

/-- `(1 - A) ((1 - A)⁻¹ c) = c`. -/
lemma Productive.one_sub_mulVec_inv (hA : Nonneg A) (hP : Productive A) (c : ι → ℝ) :
    (1 - A) *ᵥ ((1 - A)⁻¹ *ᵥ c) = c := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (hP.isUnit_det hA), one_mulVec]

/-- `(c (1 - A)⁻¹) (1 - A) = c`. -/
lemma Productive.vecMul_inv_one_sub (hA : Nonneg A) (hP : Productive A) (c : ι → ℝ) :
    (c ᵥ* (1 - A)⁻¹) ᵥ* (1 - A) = c := by
  rw [vecMul_vecMul, nonsing_inv_mul _ (hP.isUnit_det hA), vecMul_one]

/-- Productivity is self-dual: `A` is productive iff `Aᵀ` is (for `A ≥ 0`).
Economically: positive net output is possible iff some positive price vector makes every
sector strictly profitable. -/
theorem Productive.transpose (hA : Nonneg A) (hP : Productive A) : Productive Aᵀ := by
  refine ⟨(fun _ => (1 : ℝ)) ᵥ* (1 - A)⁻¹, hP.vecMul_inv_nonneg hA (fun _ => zero_le_one), ?_⟩
  intro i
  have h := congrFun (hP.vecMul_inv_one_sub hA (fun _ => (1 : ℝ))) i
  rw [vecMul_sub, vecMul_one, Pi.sub_apply] at h
  rw [mulVec_transpose]
  linarith

theorem productive_transpose_iff (hA : Nonneg A) : Productive Aᵀ ↔ Productive A := by
  refine ⟨fun h => ?_, fun h => h.transpose hA⟩
  simpa using h.transpose hA.transpose

/-- Price form of productivity: some strictly positive price vector at which every sector's
unit cost is strictly below its price. -/
theorem productive_iff_exists_price (hA : Nonneg A) :
    Productive A ↔ ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, (p ᵥ* A) j < p j := by
  rw [← productive_transpose_iff hA]
  constructor
  · rintro ⟨p, hp0, hp⟩
    refine ⟨p, fun i => ?_, fun j => by simpa [mulVec_transpose] using hp j⟩
    exact pos_of_productive_witness hA.transpose hp0 hp i
  · rintro ⟨p, hp0, hp⟩
    exact ⟨p, fun i => (hp0 i).le, fun j => by simpa [mulVec_transpose] using hp j⟩

/-- Finitely many strict inequalities `0 < s i` survive a small perturbation `ε c i`. -/
lemma exists_pos_mul_lt {κ : Type*} [Fintype κ] (c s : κ → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ ε > 0, ∀ i, ε * c i < s i := by
  set m := ∑ i, |c i| / s i with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hs i).le
  refine ⟨1 / (m + 1), by positivity, fun i => ?_⟩
  have h1 : |c i| / s i ≤ m :=
    Finset.single_le_sum (f := fun i => |c i| / s i)
      (fun j _ => div_nonneg (abs_nonneg _) (hs j).le) (Finset.mem_univ i)
  have h2 : |c i| ≤ m * s i := by rwa [div_le_iff₀ (hs i)] at h1
  have h3 : c i ≤ |c i| := le_abs_self _
  have hs' := hs i
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith)]
  nlinarith

end Basic

/-! ## Labour values and the Fundamental Marxian Theorem -/

section FMT

variable {A : Matrix ι ι ℝ} {l b : ι → ℝ}

/-- Labour values `Λ = l (1 - A)⁻¹`: direct plus indirect labour embodied in each commodity. -/
noncomputable def labourValue (A : Matrix ι ι ℝ) (l : ι → ℝ) : ι → ℝ := l ᵥ* (1 - A)⁻¹

/-- The value equation `Λ = Λ A + l`. -/
theorem labourValue_eq (hA : Nonneg A) (hP : Productive A) (l : ι → ℝ) :
    labourValue A l = labourValue A l ᵥ* A + l := by
  have h := hP.vecMul_inv_one_sub hA l
  rw [vecMul_sub, vecMul_one, sub_eq_iff_eq_add'] at h
  exact h

lemma labourValue_nonneg (hA : Nonneg A) (hP : Productive A) (hl : ∀ i, 0 ≤ l i) (j : ι) :
    0 ≤ labourValue A l j :=
  hP.vecMul_inv_nonneg hA hl j

/-- Embodied labour dominates direct labour: `Λ ≥ l`. -/
lemma le_labourValue (hA : Nonneg A) (hP : Productive A) (hl : ∀ i, 0 ≤ l i) (j : ι) :
    l j ≤ labourValue A l j := by
  have h := congrFun (labourValue_eq hA hP l) j
  have := vecMul_nonneg hA (labourValue_nonneg hA hP hl) j
  rw [Pi.add_apply] at h
  linarith

/-- The augmented input matrix `M = A + b l`: wage goods are advanced as inputs. -/
def augmented (A : Matrix ι ι ℝ) (b l : ι → ℝ) : Matrix ι ι ℝ := A + vecMulVec b l

lemma augmented_mulVec (x : ι → ℝ) (i : ι) :
    (augmented A b l *ᵥ x) i = (A *ᵥ x) i + b i * (l ⬝ᵥ x) := by
  simp only [augmented, add_mulVec, Pi.add_apply]
  congr 1
  simp only [mulVec_apply', vecMulVec_apply, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma augmented_vecMul (p : ι → ℝ) (j : ι) :
    (p ᵥ* augmented A b l) j = (p ᵥ* A) j + (p ⬝ᵥ b) * l j := by
  simp only [augmented, vecMul_add, Pi.add_apply]
  congr 1
  simp only [vecMul_apply', vecMulVec_apply, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma augmented_nonneg (hA : Nonneg A) (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i) :
    Nonneg (augmented A b l) := fun i j => by
  simp only [augmented, Matrix.add_apply, vecMulVec_apply]
  exact add_nonneg (hA i j) (mul_nonneg (hb i) (hl j))

/-- Labour embodied in `c` equals direct labour needed to produce `c` gross:
`Λ ⬝ c = l ⬝ (1 - A)⁻¹ c`. -/
lemma labourValue_dotProduct (c : ι → ℝ) :
    labourValue A l ⬝ᵥ c = l ⬝ᵥ ((1 - A)⁻¹ *ᵥ c) := by
  unfold labourValue; rw [dotProduct_mulVec]

/-- **Fundamental Marxian Theorem (quantity form)** (Okishio 1963, "A mathematical note on
Marxian theorems", Weltwirtschaftliches Archiv 91; Morishima 1973, *Marx's Economics*, ch. 6;
Roemer 1981, *Analytical Foundations of Marxian Economic Theory*, Theorem 2.11).  With nonnegative data and a productive
input matrix, the augmented matrix `A + b l` is productive — the economy can produce a strictly
positive surplus after replacing means of production and workers' consumption — iff the labour
embodied in the wage bundle is less than one unit, i.e. surplus labour `1 - Λ b` is positive.

No indecomposability and no strict positivity of `l` is assumed. -/
theorem fmt (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i) :
    Productive (augmented A b l) ↔ labourValue A l ⬝ᵥ b < 1 := by
  set Λ := labourValue A l with hΛdef
  have hΛ0 : ∀ i, 0 ≤ Λ i := labourValue_nonneg hA hP hl
  -- `Λ (1 - A) = l`
  have hΛl : Λ ᵥ* (1 - A) = l := hP.vecMul_inv_one_sub hA l
  constructor
  · rintro ⟨x, hx0, hx⟩
    -- slack `d i = x i - (M x) i > 0`
    set d : ι → ℝ := fun i => x i - (A *ᵥ x) i - b i * (l ⬝ᵥ x) with hd
    have hdpos : ∀ i, 0 < d i := fun i => by
      have := hx i; rw [augmented_mulVec] at this; simp only [hd]; linarith
    -- `Λ ⬝ d = (l ⬝ x) (1 - Λ ⬝ b)`
    have key : Λ ⬝ᵥ d = (l ⬝ᵥ x) * (1 - Λ ⬝ᵥ b) := by
      have e1 : Λ ⬝ᵥ ((1 - A) *ᵥ x) = l ⬝ᵥ x := by rw [dotProduct_mulVec, hΛl]
      have e2 : d = (1 - A) *ᵥ x - (l ⬝ᵥ x) • b := by
        funext i; simp only [hd, Pi.sub_apply, one_sub_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e2, dotProduct_sub, e1, dotProduct_smul, smul_eq_mul]; ring
    have hlx : 0 ≤ l ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hx0 i)
    by_contra hcon
    push Not at hcon
    have hle : Λ ⬝ᵥ d ≤ 0 := by
      rw [key]; exact mul_nonpos_of_nonneg_of_nonpos hlx (by linarith)
    have hterms : ∀ i ∈ Finset.univ, 0 ≤ Λ i * d i := fun i _ => mul_nonneg (hΛ0 i) (hdpos i).le
    have hsum : Λ ⬝ᵥ d = 0 := le_antisymm hle (Finset.sum_nonneg hterms)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum
    have hΛz : ∀ i, Λ i = 0 := fun i => by
      have := hzero i (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (hdpos i).ne'
    have : Λ ⬝ᵥ b = 0 := Finset.sum_eq_zero fun i _ => by rw [hΛz i, zero_mul]
    linarith
  · intro hlt
    set c : ℝ := Λ ⬝ᵥ (fun _ => (1 : ℝ)) with hc
    have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ => mul_nonneg (hΛ0 i) zero_le_one
    set s : ℝ := (1 - Λ ⬝ᵥ b) / (c + 1) with hs
    have hspos : 0 < s := div_pos (by linarith) (by linarith)
    set v : ι → ℝ := fun i => b i + s with hv
    set x : ι → ℝ := (1 - A)⁻¹ *ᵥ v with hx
    have hv0 : ∀ i, 0 ≤ v i := fun i => by simp only [hv]; linarith [hb i]
    refine ⟨x, hP.inv_mulVec_nonneg hA hv0, fun i => ?_⟩
    have hnet : ∀ i, x i - (A *ᵥ x) i = b i + s := fun i => by
      rw [← one_sub_mulVec_apply, hx, hP.one_sub_mulVec_inv hA]
    have hlabour : l ⬝ᵥ x = Λ ⬝ᵥ b + s * c := by
      rw [hx, ← labourValue_dotProduct, ← hΛdef]
      have : v = b + s • (fun _ => (1 : ℝ)) := by
        funext i; simp [hv]
      rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul, ← hc]
    have hsc : 1 - (Λ ⬝ᵥ b + s * c) = s := by
      rw [hs]; field_simp; ring
    rw [augmented_mulVec, hlabour]
    have := hnet i
    have hbs : 0 ≤ b i * s := mul_nonneg (hb i) hspos.le
    nlinarith

/-- **Fundamental Marxian Theorem (price form).**  There is a strictly positive price vector at
which every sector earns a strictly positive profit (after paying for inputs and wages) iff
surplus labour is positive. -/
theorem fmt_price (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) :
    (∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, (p ᵥ* augmented A b l) j < p j) ↔
      labourValue A l ⬝ᵥ b < 1 := by
  rw [← productive_iff_exists_price (augmented_nonneg hA hb hl), fmt hA hP hb hl]

end FMT

end Grundrisse
