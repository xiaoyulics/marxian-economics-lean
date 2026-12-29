import Grundrisse.Basic

/-!
# The Generalized Commodity Exploitation Theorem

Labour is not special.  Fix an augmented input matrix `M ≥ 0` and any commodity `k`.  Treat `k`
as if it were a non-produced primary input:

* `eraseRow M k` (written `M⁻ᵏ` in the literature) is `M` with row `k` set to zero;
* `M k` (row `k` of `M`) is the direct use of commodity `k` per unit of each good;
* then `M = M⁻ᵏ + e_k (M k)`, which is exactly the shape `augmented A b l` of the
  Fundamental Marxian Theorem with `A = M⁻ᵏ`, wage bundle `b = e_k` and "labour" `l = M k`.

The **`k`-value** vector `kValue M k = (M k) (1 - M⁻ᵏ)⁻¹` measures the amount of commodity `k`
embodied, directly and indirectly, in one unit of every good.  Commodity `k` is **exploited** if
one unit of `k` embodies less than one unit of `k`: `kValue M k k < 1`.

Main results (all derived from `fmt` / `fmt_price` in `Grundrisse.Basic`):

* `eq_augmented_eraseRow` : `M = augmented M⁻ᵏ e_k (M k)`;
* `productive_eraseRow_iff_submatrix` : `M⁻ᵏ` is productive iff the principal submatrix of `M`
  on the other commodities is productive;
* `gcet`, `gcet_price` : the **Generalized Commodity Exploitation Theorem**;
* `productive_iff_eraseRow_and_exploited`, `Productive.exploited` : in a productive economy every
  commodity is exploited;
* `exploited_iff_exploited` : *labour is not special*;
* `kValue_self_eq_schur`, `productive_iff_bordered` : the `k`-content of `k` is the Schur
  complement term `a + d (1 - B)⁻¹ c` of the bordered matrix, giving the bordering lemma used in
  the Hawkins–Simon theorem;
* `fmt_of_gcet` : the classical FMT is the special case in which `k` is labour power, produced
  from the wage bundle in the bordered economy on `Option ι`.

References: S. Bowles and H. Gintis (1981), "Structure and practice in the labor theory of
value", *Review of Radical Political Economics* 12(4); J. E. Roemer (1982), *A General Theory of
Exploitation and Class*, Harvard University Press.
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Preliminaries -/

section Prelim


/-- Productivity is inherited by entrywise smaller matrices. -/
lemma Productive.of_le {A A' : Matrix ι ι ℝ} (hle : ∀ i j, A' i j ≤ A i j)
    (hP : Productive A) : Productive A' := by
  obtain ⟨x, hx0, hx⟩ := hP
  refine ⟨x, hx0, fun i => lt_of_le_of_lt ?_ (hx i)⟩
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle i j) (hx0 j)

/-- Productivity does not depend on how the commodities are labelled. -/
lemma productive_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ)
    (e : κ ≃ ι) : Productive (M.submatrix e e) ↔ Productive M := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨x ∘ e.symm, fun i => hx0 _, fun i => ?_⟩
    have h := hx (e.symm i)
    rw [submatrix_mulVec_equiv] at h
    simpa using h
  · rintro ⟨x, hx0, hx⟩
    refine ⟨x ∘ e, fun i => hx0 _, fun a => ?_⟩
    rw [submatrix_mulVec_equiv]
    simpa [Function.comp_def] using hx (e a)

/-- Splitting a sum over `ι` into the term at `k` and a sum over a relabelling of `ι ∖ {k}`. -/
lemma sum_split_equiv {κ : Type*} [Fintype κ] {k : ι} (e : κ ≃ {i // i ≠ k}) (g : ι → ℝ) :
    ∑ j, g j = g k + ∑ a, g (e a) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne g k, ← e.sum_comp (fun s => g s.1)]

end Prelim

/-! ## Treating commodity `k` as a primary input -/

section EraseRow

variable {M : Matrix ι ι ℝ} {k : ι}

/-- `M⁻ᵏ`: the input matrix with row `k` set to zero, i.e. commodity `k` regarded as a
non-produced input. -/
def eraseRow (M : Matrix ι ι ℝ) (k : ι) : Matrix ι ι ℝ :=
  fun i j => if i = k then 0 else M i j

@[simp] lemma eraseRow_self (M : Matrix ι ι ℝ) (k j : ι) : eraseRow M k k j = 0 := by
  simp [eraseRow]

lemma eraseRow_of_ne (M : Matrix ι ι ℝ) {i k : ι} (h : i ≠ k) (j : ι) :
    eraseRow M k i j = M i j := by
  simp [eraseRow, h]

lemma Nonneg.eraseRow (hM : Nonneg M) (k : ι) : Nonneg (eraseRow M k) := fun i j => by
  unfold Grundrisse.eraseRow; split_ifs
  · exact le_rfl
  · exact hM i j

lemma eraseRow_le (hM : Nonneg M) (k i j : ι) : eraseRow M k i j ≤ M i j := by
  unfold eraseRow; split_ifs
  · exact hM i j
  · exact le_rfl

/-- If `M` is productive, so is `M⁻ᵏ`. -/
lemma Productive.eraseRow (hM : Nonneg M) (hP : Productive M) (k : ι) :
    Productive (eraseRow M k) :=
  hP.of_le (eraseRow_le hM k)

/-- **(a)** `M = M⁻ᵏ + e_k (M k)`: every augmented input matrix has the shape of the FMT with
commodity `k` in the role of labour and `e_k` in the role of the wage bundle. -/
theorem eq_augmented_eraseRow (M : Matrix ι ι ℝ) (k : ι) :
    M = augmented (eraseRow M k) (Pi.single k 1) (M k) := by
  ext i j
  simp only [augmented, Matrix.add_apply, vecMulVec_apply, eraseRow, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma single_one_nonneg (k i : ι) : (0 : ℝ) ≤ (Pi.single k 1 : ι → ℝ) i := by
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- **(b)** `M⁻ᵏ` is productive iff the principal submatrix of `M` on the commodities other than
`k` is productive.  The other commodities may be relabelled by any `e : κ ≃ {i // i ≠ k}` (for
`Fin (n+1)` and `k = Fin.last n` this lets us use the leading `n × n` block). -/
theorem productive_eraseRow_iff_submatrix (hM : Nonneg M) (k : ι) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (e : κ ≃ {i // i ≠ k}) :
    Productive (eraseRow M k) ↔
      Productive (M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι))) := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨fun a => x (e a), fun a => hx0 _, fun a => ?_⟩
    have h := hx (e a)
    rw [mulVec_apply', sum_split_equiv e] at h
    simp only [eraseRow_of_ne M (e a).2] at h
    have h0 : 0 ≤ M (e a) k * x k := mul_nonneg (hM _ _) (hx0 k)
    show ∑ b, M (e a) (e b) * x (e b) < x (e a)
    linarith
  · rintro ⟨y, hy0, hy⟩
    set B := M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι)) with hB
    obtain ⟨ε, hε, hεs⟩ :=
      exists_pos_mul_lt (fun a => M (e a) k) (fun a => y a - (B *ᵥ y) a)
        (fun a => sub_pos.mpr (hy a))
    set x : ι → ℝ := fun j => if h : j = k then ε else y (e.symm ⟨j, h⟩) with hx
    have hxk : x k = ε := by simp [hx]
    have hxe : ∀ a, x (e a) = y a := fun a => by simp [hx, (e a).2]
    have hx0 : ∀ j, 0 ≤ x j := fun j => by
      by_cases h : j = k
      · subst h; rw [hxk]; exact hε.le
      · simp only [hx, h, dite_false]; exact hy0 _
    refine ⟨x, hx0, fun i => ?_⟩
    by_cases hi : i = k
    · subst hi
      rw [hxk]
      simp only [mulVec_apply', eraseRow_self, zero_mul, Finset.sum_const_zero]
      exact hε
    · obtain ⟨a, rfl⟩ : ∃ a, (e a : ι) = i := ⟨e.symm ⟨i, hi⟩, by simp⟩
      rw [mulVec_apply', sum_split_equiv e]
      simp only [eraseRow_of_ne M (e a).2, hxk, hxe]
      have h1 := hεs a
      have h2 : (B *ᵥ y) a = ∑ b, M (e a) (e b) * y b := rfl
      linarith

/-- **(b)**, unrelabelled form: `M⁻ᵏ` is productive iff the principal submatrix of `M` on
`{i // i ≠ k}` is productive. -/
theorem productive_eraseRow_iff (hM : Nonneg M) (k : ι) :
    Productive (eraseRow M k) ↔
      Productive (M.submatrix (Subtype.val : {i // i ≠ k} → ι) Subtype.val) :=
  productive_eraseRow_iff_submatrix hM k (Equiv.refl _)

end EraseRow

/-! ## Commodity values and the GCET -/

section GCET

variable {M : Matrix ι ι ℝ} {k : ι}

/-- The **`k`-value** vector: `kValue M k j` is the amount of commodity `k` embodied, directly
and indirectly, in one unit of commodity `j`, when `k` is treated as a primary input.  This is
the labour value `labourValue M⁻ᵏ (M k)` of the economy in which commodity `k` plays the role of
labour. -/
noncomputable def kValue (M : Matrix ι ι ℝ) (k : ι) : ι → ℝ := labourValue (eraseRow M k) (M k)

/-- Commodity `k` is **exploited** if one unit of it embodies less than one unit of itself.

The definition does not require `eraseRow M k` to be productive, so when it is not, `kValue` is
computed from Mathlib's junk inverse `0` and the predicate carries no economic meaning; every
theorem below assumes the productivity it needs. -/
def IsExploited (M : Matrix ι ι ℝ) (k : ι) : Prop := kValue M k k < 1

/-- The `k`-value equation `Λᵏ = Λᵏ M⁻ᵏ + M k`. -/
theorem kValue_eq (hM : Nonneg M) (hP : Productive (eraseRow M k)) :
    kValue M k = kValue M k ᵥ* eraseRow M k + M k :=
  labourValue_eq (hM.eraseRow k) hP (M k)

lemma kValue_nonneg (hM : Nonneg M) (hP : Productive (eraseRow M k)) (j : ι) :
    0 ≤ kValue M k j :=
  labourValue_nonneg (hM.eraseRow k) hP (fun i => hM k i) j

/-- **Generalized Commodity Exploitation Theorem** (quantity form).  Let `M ≥ 0` be an augmented
input matrix and `k` any commodity such that the economy with `k` treated as a primary input is
productive.  Then `M` is productive (a strictly positive surplus of every good is feasible) iff
commodity `k` is exploited: one unit of `k` embodies less than one unit of `k`.

This is the FMT `fmt` applied to the decomposition `M = M⁻ᵏ + e_k (M k)`.

Bowles and Gintis (1981), "Structure and practice in the labor theory of value";
Roemer (1982), *A General Theory of Exploitation and Class*. -/
theorem gcet (hM : Nonneg M) (hP : Productive (eraseRow M k)) :
    Productive M ↔ kValue M k k < 1 := by
  have h := fmt (hM.eraseRow k) hP (single_one_nonneg k) (fun j => hM k j)
  rw [← eq_augmented_eraseRow, dotProduct_single, mul_one] at h
  exact h

/-- **Generalized Commodity Exploitation Theorem** (price form).  Under the hypotheses of `gcet`,
there is a strictly positive price vector at which every sector makes a strictly positive profit
iff commodity `k` is exploited.  Derived from `fmt_price`.

Bowles and Gintis (1981); Roemer (1982). -/
theorem gcet_price (hM : Nonneg M) (hP : Productive (eraseRow M k)) :
    (∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ ∀ j, (p ᵥ* M) j < p j) ↔ kValue M k k < 1 := by
  have h := fmt_price (hM.eraseRow k) hP (single_one_nonneg k) (fun j => hM k j)
  rw [← eq_augmented_eraseRow, dotProduct_single, mul_one] at h
  exact h

/-- **GCET without side condition.**  For `M ≥ 0` and any commodity `k`: `M` is productive iff
`M⁻ᵏ` is productive and commodity `k` is exploited.  (The hypothesis of `gcet` is necessary for
productivity of `M`, since `M⁻ᵏ ≤ M`.)

Bowles and Gintis (1981); Roemer (1982). -/
theorem productive_iff_eraseRow_and_exploited (hM : Nonneg M) (k : ι) :
    Productive M ↔ Productive (eraseRow M k) ∧ kValue M k k < 1 :=
  ⟨fun h => ⟨h.eraseRow hM k, (gcet hM (h.eraseRow hM k)).mp h⟩,
    fun h => (gcet hM h.1).mpr h.2⟩

/-- **Every commodity is exploited in a productive economy.**  If `M ≥ 0` is productive (for
instance because profits are positive at some positive prices), then for *every* commodity `k`
one unit of `k` embodies less than one unit of `k`.  The exploitation of labour is the special
case `k = labour power`.

Bowles and Gintis (1981); Roemer (1982). -/
theorem Productive.exploited (hM : Nonneg M) (hP : Productive M) (k : ι) : IsExploited M k :=
  ((productive_iff_eraseRow_and_exploited hM k).mp hP).2

/-- **Labour is not special.**  If both `M⁻ᵏ` and `M⁻ᵏ'` are productive, commodity `k` is
exploited iff commodity `k'` is exploited: both are equivalent to productivity of `M`, so no
commodity is singled out as *the* source of profit.

Bowles and Gintis (1981); Roemer (1982). -/
theorem exploited_iff_exploited (hM : Nonneg M) {k k' : ι} (hP : Productive (eraseRow M k))
    (hP' : Productive (eraseRow M k')) : IsExploited M k ↔ IsExploited M k' := by
  unfold IsExploited
  rw [← gcet hM hP, ← gcet hM hP']

end GCET

/-! ## The Schur complement form and the bordering lemma -/

section Schur

variable {M : Matrix ι ι ℝ} {k : ι} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- On the other commodities, the `k`-values are the labour values of the principal submatrix
`B`, with "labour" coefficients `d` given by row `k` of `M` restricted to the other commodities:
`Λᵏ|_{≠k} = d (1 - B)⁻¹`. -/
theorem kValue_comp_eq_labourValue (hM : Nonneg M) (e : κ ≃ {i // i ≠ k})
    (hP : Productive (eraseRow M k)) :
    (fun a => kValue M k (e a)) =
      labourValue (M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι)))
        (fun a => M k (e a)) := by
  set B := M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι)) with hB
  set Λ := kValue M k with hΛ
  have hBnn : Nonneg B := fun a b => hM _ _
  have hPB : Productive B := (productive_eraseRow_iff_submatrix hM k e).mp hP
  have hval := kValue_eq hM hP
  -- `Λ|_S (1 - B) = d`
  have hS : (fun a => Λ (e a)) ᵥ* (1 - B) = fun a => M k (e a) := by
    funext b
    have h := congrFun hval (e b)
    rw [Pi.add_apply, vecMul_apply', sum_split_equiv e] at h
    simp only [eraseRow_self, mul_zero, zero_add, eraseRow_of_ne M (e _).2] at h
    rw [vecMul_sub, vecMul_one, Pi.sub_apply]
    have : ((fun a => Λ (e a)) ᵥ* B) b = ∑ a, Λ (e a) * M (e a) (e b) := rfl
    rw [this]
    linarith
  unfold labourValue
  rw [← hS, vecMul_vecMul, mul_nonsing_inv _ (hPB.isUnit_det hBnn), vecMul_one]

/-- **The `k`-content of `k` is a Schur complement term.**  Write `M` in bordered form around
`k`: principal block `B` on the other commodities, column `c = M(·, k)`, row `d = M(k, ·)` and
corner `a = M k k`.  Then `Λᵏ_k = a + d (1 - B)⁻¹ c`, i.e. the corner of the Schur complement of
`1 - B` in `1 - M` is `1 - Λᵏ_k`. -/
theorem kValue_self_eq_schur (hM : Nonneg M) (e : κ ≃ {i // i ≠ k})
    (hP : Productive (eraseRow M k)) :
    kValue M k k = M k k +
      labourValue (M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι))) (fun a => M k (e a))
        ⬝ᵥ (fun a => M (e a) k) := by
  rw [← kValue_comp_eq_labourValue hM e hP]
  have h := congrFun (kValue_eq hM hP) k
  rw [Pi.add_apply, vecMul_apply', sum_split_equiv e] at h
  simp only [eraseRow_self, mul_zero, zero_add, eraseRow_of_ne M (e _).2] at h
  rw [h, add_comm]
  rfl

/-- **Bordering lemma.**  For `M ≥ 0` in bordered form around `k` (block `B` on the other
commodities, column `c`, row `d`, corner `a`): `M` is productive iff `B` is productive and
`a + d (1 - B)⁻¹ c < 1`.  This is the inductive step of the Hawkins–Simon theorem, and it is
literally the GCET: the Schur complement `1 - a - d (1 - B)⁻¹ c` is `1 - Λᵏ_k`. -/
theorem productive_iff_bordered (hM : Nonneg M) (k : ι) (e : κ ≃ {i // i ≠ k}) :
    Productive M ↔
      Productive (M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι))) ∧
        M k k + labourValue (M.submatrix (fun a => (e a : ι)) (fun a => (e a : ι)))
          (fun a => M k (e a)) ⬝ᵥ (fun a => M (e a) k) < 1 := by
  rw [productive_iff_eraseRow_and_exploited hM k]
  constructor
  · rintro ⟨hP, hk⟩
    exact ⟨(productive_eraseRow_iff_submatrix hM k e).mp hP,
      kValue_self_eq_schur hM e hP ▸ hk⟩
  · rintro ⟨hPB, hk⟩
    have hP := (productive_eraseRow_iff_submatrix hM k e).mpr hPB
    exact ⟨hP, (kValue_self_eq_schur hM e hP).symm ▸ hk⟩

end Schur

/-! ## The classical FMT as the case `k = labour power` -/

section Labour

variable {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- The bordered economy on `Option ι`: `none` is labour power, "produced" by the household
sector out of the wage bundle `b`, and used at the rate `l` by the other sectors. -/
def borderedEconomy (A : Matrix ι ι ℝ) (b l : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ
  | some i, some j => A i j
  | some i, none => b i
  | none, some j => l j
  | none, none => 0

/-- `ι` relabels the produced commodities `{o : Option ι // o ≠ none}`. -/
def someEquiv : ι ≃ {o : Option ι // o ≠ none} where
  toFun i := ⟨some i, Option.some_ne_none i⟩
  invFun o := o.1.get (Option.ne_none_iff_isSome.mp o.2)
  left_inv _ := rfl
  right_inv o := by
    obtain ⟨o, h⟩ := o
    cases o with
    | none => exact absurd rfl h
    | some i => rfl

lemma borderedEconomy_nonneg (hA : Nonneg A) (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i) :
    Nonneg (borderedEconomy A b l)
  | some i, some j => hA i j
  | some i, none => hb i
  | none, some j => hl j
  | none, none => le_rfl

lemma borderedEconomy_submatrix :
    (borderedEconomy A b l).submatrix (fun a => ((someEquiv a : {o : Option ι // o ≠ none}) :
      Option ι)) (fun a => (someEquiv a : Option ι)) = A := rfl

/-- In the bordered economy the labour-content of labour power is `Λ b`, the labour value of the
wage bundle. -/
theorem kValue_borderedEconomy (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) :
    Productive (eraseRow (borderedEconomy A b l) none) ∧
      kValue (borderedEconomy A b l) none none = labourValue A l ⬝ᵥ b := by
  have hM := borderedEconomy_nonneg hA hb hl
  have hE : Productive (eraseRow (borderedEconomy A b l) none) :=
    (productive_eraseRow_iff_submatrix hM none someEquiv).mpr hP
  refine ⟨hE, ?_⟩
  rw [kValue_self_eq_schur hM someEquiv hE]
  show 0 + labourValue A l ⬝ᵥ b = _
  rw [zero_add]

/-- **The classical FMT is the GCET for `k = labour power`.**  Applying `gcet` to the bordered
economy (labour power produced from the wage bundle) with `k` = labour gives: the bordered
economy is productive iff the labour value of the wage bundle is below one. -/
theorem fmt_of_gcet (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) :
    Productive (borderedEconomy A b l) ↔ labourValue A l ⬝ᵥ b < 1 := by
  obtain ⟨hE, hk⟩ := kValue_borderedEconomy hA hP hb hl
  rw [gcet (borderedEconomy_nonneg hA hb hl) hE, hk]

/-- The bordered economy is productive iff the augmented matrix `A + b l` is. -/
theorem productive_borderedEconomy_iff (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) :
    Productive (borderedEconomy A b l) ↔ Productive (augmented A b l) := by
  rw [fmt_of_gcet hA hP hb hl, fmt hA hP hb hl]

end Labour

/-! ## The side condition of the GCET cannot be dropped -/

section Necessity

/-- An unproductive economy in which commodity `1` nevertheless has `k`-content `0 < 1`.
Here `M = diag(2, 0)`: commodity `0` needs two units of itself per unit, commodity `1` uses
nothing.  `eraseRow M 1` is `M` itself and is not productive, so `gcet` does not apply;
the `k`-value of commodity `1` is `0`, yet `M` is not productive.  Hence the hypothesis
`Productive (eraseRow M k)` in `gcet` is necessary. -/
theorem gcet_side_condition_necessary :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, Nonneg M ∧ kValue M 1 1 < 1 ∧ ¬ Productive M := by
  refine ⟨!![2, 0; 0, 0], fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · have h : (!![2, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 = 0 := by
      funext j; fin_cases j <;> rfl
    simp only [kValue, labourValue, h, zero_vecMul, Pi.zero_apply]
    norm_num
  · rintro ⟨x, hx0, hx⟩
    have h := hx 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h
    linarith [hx0 0]

end Necessity

end Grundrisse
