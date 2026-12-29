import Grundrisse.Equilibrium
import Grundrisse.Irreducible
import Grundrisse.ProfitRate

/-!
# Okishio's theorem for basic commodities, and Okishio versus the falling rate of profit

## 1. Okishio's own condition

`okishio_strict` (in `Grundrisse/Equilibrium.lean`) assumes that the whole new input matrix is
input-connected.  Okishio (1961, "Technical Changes and the Rate of Profit", Kobe University
Economic Review 7) needs less: the cost-reducing innovation must take place in a sector that
produces a *basic* commodity, one that enters directly or indirectly into the production of
every commodity.

* `IsBasic M j₀`: there is a chain of direct-input relations from `j₀` to every commodity.
  The edge relation is `fun i j => 0 < M i j`, read "`i` is a direct input of `j`", so a path
  `j₀ → i₁ → ⋯ → k` says that `j₀` enters the production of `i₁`, which enters the production
  of `i₂`, …, which enters the production of `k`.
* `okishio_strict_basic`: a viable innovation that strictly lowers the cost (at the old prices)
  of a basic commodity strictly raises the equilibrium rate of profit.
* `inputConnected_iff_forall_isBasic`: `InputConnected M` holds iff every commodity is basic;
  `okishio_strict_of_inputConnected` recovers `okishio_strict` in one line, and
  `isBasic_of_isIrreducible` connects to Mathlib's `Matrix.IsIrreducible`.
* `isBasic_augmented_of_wage_good`, `okishio_real_wage_strict_wage_good`: when every sector
  employs labour, every wage good is basic in the augmented matrix, so a strict cost reduction
  in a wage-good sector strictly raises the rate of profit.
* `NonBasicExample.okishio_strict_needs_basic`,
  `NonBasicExample.okishio_real_wage_strict_needs_basic`: the basic-commodity hypothesis cannot be
  dropped; a strict cost reduction in a non-basic (luxury) sector can leave the rate of profit
  unchanged.

## 2. Okishio versus the falling rate of profit

Fix a real wage `b` and a sequence of techniques `(A n, l n)` with equilibria `(p n, r n)`, each
step viable at the old prices (`ViableSequence`).  Then

* `ViableSequence.rate_monotone`: the rate of profit never falls;
* `ViableSequence.exists_valueRate_ge`: at every date some sector has value rate of profit
  `s_j / (c_j + v_j)` at least `r 0`;
* `ViableSequence.exists_sector_dead_living_le` (**Theorem A**): at every date some sector has
  dead-to-living-labour ratio `c_j / (v_j + s_j)` at most `1 / r 0`;
* `ViableSequence.exists_sector_frequently_bounded`: some single sector has this property at
  infinitely many dates;
* `ViableSequence.not_forall_tendsto_deadLiving_atTop` (**Theorem B**): the ratio of dead to
  living labour cannot tend to infinity in every sector;
* `ViableSequence.not_forall_tendsto_profitRate_zero`: Marx's value rate of profit cannot tend to
  zero in every sector.

`okishio_exists_sector_dead_living_le` and `okishio_not_forall_tendsto_deadLiving_atTop` state
Theorems A and B with the hypotheses written out instead of bundled in `ViableSequence`.
`NonBasicExample.lux_viableSequence` checks that the hypotheses can be met by a genuine
innovation.

This formalises the remark at the end of the module docstring of `Grundrisse/ProfitRate.lean`.
-/

open Matrix Filter Topology

namespace Grundrisse

set_option linter.unusedSectionVars false
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Basic commodities -/

section BasicCommodities

/-- Commodity `j₀` is **basic** for the input matrix `M` if it enters, directly or indirectly,
into the production of every commodity: for every `k` there is a chain
`j₀ = i₀, i₁, …, iₙ = k` with `0 < M i_t i_{t+1}`, i.e. each `i_t` is a direct input of
`i_{t+1}`.  (The chain may be empty, so `j₀` trivially "enters" itself.) -/
def IsBasic (M : Matrix ι ι ℝ) (j₀ : ι) : Prop :=
  ∀ k, Relation.ReflTransGen (fun i j => 0 < M i j) j₀ k

variable {M : Matrix ι ι ℝ}

/-- A property of commodities that is closed under taking direct inputs, and holds at the end
of a chain of direct-input relations, holds at its start. -/
theorem mem_of_reflTransGen_of_closed {P : ι → Prop} (hP : ∀ i, P i → ∀ m, 0 < M m i → P m)
    {j₀ k : ι} (h : Relation.ReflTransGen (fun i j => 0 < M i j) j₀ k) (hk : P k) : P j₀ := by
  induction h with
  | refl => exact hk
  | tail _ hbc ih => exact ih (hP _ hk _ hbc)

/-- If `j₀` is basic, every nonempty set of sectors that is closed under taking direct inputs
contains `j₀`. -/
theorem IsBasic.mem_of_closed {j₀ : ι} (h : IsBasic M j₀) {P : ι → Prop}
    (hP : ∀ i, P i → ∀ m, 0 < M m i → P m) {k : ι} (hk : P k) : P j₀ :=
  mem_of_reflTransGen_of_closed hP (h k) hk

/-- A direct input of a basic commodity is basic. -/
theorem IsBasic.of_input {i j : ι} (h : IsBasic M j) (hij : 0 < M i j) : IsBasic M i :=
  fun k => Relation.ReflTransGen.head hij (h k)

/-- **Input-connected matrices have only basic commodities.** -/
theorem isBasic_of_inputConnected (h : InputConnected M) (j : ι) : IsBasic M j := by
  classical
  intro k
  by_contra hk
  -- the set of commodities that `j` does *not* reach
  set T := Finset.univ.filter
    (fun x => ¬ Relation.ReflTransGen (fun i j => 0 < M i j) j x) with hT
  have hTne : T.Nonempty := ⟨k, by simp [hT, hk]⟩
  have hTuniv : T ≠ Finset.univ := by
    intro he
    have hj : j ∈ T := he ▸ Finset.mem_univ j
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hj Relation.ReflTransGen.refl
  obtain ⟨i, hi, m, hm, hpos⟩ := h T hTne hTuniv
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hm
  exact hi (hm.tail hpos)

/-- **Conversely, if every commodity is basic, the matrix is input-connected.**  Along a chain
from a sector outside `S` to a sector inside `S` there is a first edge entering `S`. -/
theorem inputConnected_of_forall_isBasic (h : ∀ j, IsBasic M j) : InputConnected M := by
  intro S hS hne
  obtain ⟨i, hi⟩ := hS
  obtain ⟨k, hk⟩ : ∃ k, k ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_of_forall hall)
  have key : ∀ c, Relation.ReflTransGen (fun i j => 0 < M i j) k c → c ∈ S →
      ∃ i ∈ S, ∃ m ∉ S, 0 < M m i := by
    intro c hc
    induction hc with
    | refl => exact fun h => absurd h hk
    | @tail b c _ hbc ih =>
      intro hcS
      by_cases hb : b ∈ S
      · exact ih hb
      · exact ⟨c, hcS, b, hb, hbc⟩
  exact key i (h k i) hi

/-- **Input-connectedness is exactly "every commodity is basic".** -/
theorem inputConnected_iff_forall_isBasic : InputConnected M ↔ ∀ j, IsBasic M j :=
  ⟨isBasic_of_inputConnected, inputConnected_of_forall_isBasic⟩

/-- In a matrix that is irreducible in Mathlib's sense, every commodity is basic. -/
theorem isBasic_of_isIrreducible (h : M.IsIrreducible) (j : ι) : IsBasic M j :=
  isBasic_of_inputConnected (inputConnected_of_isIrreducible h) j

/-- **Wage goods are basic.**  If every sector employs labour (`l > 0`) and commodity `i` is in
the real wage bundle (`b i > 0`), then `i` is a direct input, through wages, of every commodity
in the augmented matrix `A + b l`. -/
theorem isBasic_augmented_of_wage_good {A : Matrix ι ι ℝ} {b l : ι → ℝ} (hA : Nonneg A)
    {i : ι} (hbi : 0 < b i) (hl : ∀ j, 0 < l j) : IsBasic (augmented A b l) i := by
  intro k
  apply Relation.ReflTransGen.single
  simp only [augmented, Matrix.add_apply, vecMulVec_apply]
  exact add_pos_of_nonneg_of_pos (hA i k) (mul_pos hbi (hl k))

end BasicCommodities

/-! ## Okishio's theorem under Okishio's condition -/

section OkishioBasic

variable [Nonempty ι]

/-- **The maximal-ratio set when the rate does not rise.**  Suppose the new technique `M'` does
not raise any unit cost at the old prices `p`, and old and new equilibria have the *same* rate
`r`.  Let `S` be the set of sectors where the ratio `p'_i / p_i` of new to old prices is
maximal.  Then `S` is nonempty, on `S` the new unit costs at the old prices equal the old unit
costs, and `S` is closed under taking direct inputs of `M'`. -/
theorem okishio_eq_rate_maxSet {M M' : Matrix ι ι ℝ} (hM : Nonneg M) (hM' : Nonneg M')
    {p p' : ι → ℝ} {r : ℝ} (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M' p' r)
    (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) :
    ∃ S : Finset ι, S.Nonempty ∧ (∀ i ∈ S, (p ᵥ* M') i = (p ᵥ* M) i) ∧
      ∀ i ∈ S, ∀ m, 0 < M' m i → m ∈ S := by
  have h1 := hE.one_add_pos hM
  -- `t = max p'/p`, attained on `S`
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun i => p' i / p i) Finset.univ_nonempty
  set t := p' k / p k with ht_def
  have ht : 0 < t := div_pos (hE'.1 k) (hE.1 k)
  have hpt : ∀ i, p' i ≤ t * p i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [div_le_iff₀ (hE.1 i)] at this
  set S := Finset.univ.filter (fun i => p' i = t * p i) with hS
  have hkS : k ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, ht_def]
    field_simp [(hE.1 k).ne']
  -- on `S` the chain `p'ᵢ = t pᵢ ≥ t (1+r) (p M')ᵢ ≥ (1+r) (p' M')ᵢ = p'ᵢ` is all equalities
  have chain : ∀ i ∈ S, (p' ᵥ* M') i = t * (p ᵥ* M') i ∧ (p ᵥ* M') i = (p ᵥ* M) i := by
    intro i hi
    have hi' : p' i = t * p i := by simpa [hS] using hi
    have a1 : (p' ᵥ* M') i ≤ t * (p ᵥ* M') i := by
      rw [← vecMul_const_mul]; exact vecMul_mono hM' hpt i
    have a2 := hcost i
    have a3 := hE'.2 i
    have a4 := hE.2 i
    have b1 : (1 + r) * (p' ᵥ* M') i ≤ (1 + r) * (t * (p ᵥ* M') i) :=
      mul_le_mul_of_nonneg_left a1 h1.le
    have b2 : (1 + r) * t * (p ᵥ* M') i ≤ (1 + r) * t * (p ᵥ* M) i :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have c1 : (1 + r) * (p' ᵥ* M') i = (1 + r) * (t * (p ᵥ* M') i) := by nlinarith
    have c2 : (1 + r) * t * (p ᵥ* M') i = (1 + r) * t * (p ᵥ* M) i := by nlinarith
    exact ⟨mul_left_cancel₀ h1.ne' c1, mul_left_cancel₀ (by positivity) c2⟩
  refine ⟨S, ⟨k, hkS⟩, fun i hi => (chain i hi).2, ?_⟩
  -- `S` is closed under taking inputs
  intro i hi m hm
  have e := (chain i hi).1
  have hterms : ∀ x ∈ Finset.univ, 0 ≤ (t * p x - p' x) * M' x i := fun x _ =>
    mul_nonneg (by linarith [hpt x]) (hM' x i)
  have hsum : ∑ x, (t * p x - p' x) * M' x i = 0 := by
    have : ∑ x, (t * p x - p' x) * M' x i = t * (p ᵥ* M') i - (p' ᵥ* M') i := by
      simp only [vecMul_apply', Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, e]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum m (Finset.mem_univ _)
  rcases mul_eq_zero.mp this with h0 | h0
  · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
  · exact absurd h0 hm.ne'

/-- **Okishio's theorem under Okishio's own condition** (Okishio 1961, "Technical Changes and the
Rate of Profit", Kobe University Economic Review 7).  Let `(p, r)` be an equilibrium for the old
input matrix `M` and `(p', r')` one for the new matrix `M'`.  Suppose the new technique raises no
unit cost at the old prices, strictly lowers the unit cost of commodity `j₀`, and `j₀` is a basic
commodity of the new technique (it enters, directly or indirectly, into the production of every
commodity).  Then the rate of profit rises strictly: `r < r'`. -/
theorem okishio_strict_basic {M M' : Matrix ι ι ℝ} (hM : Nonneg M) (hM' : Nonneg M')
    {p p' : ι → ℝ} {r r' : ℝ} (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M' p' r')
    (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) (j₀ : ι) (hj₀ : (p ᵥ* M') j₀ < (p ᵥ* M) j₀)
    (hbasic : IsBasic M' j₀) : r < r' := by
  rcases (okishio hM hM' hE hE' hcost).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  subst heq
  obtain ⟨S, ⟨k, hk⟩, hcostS, hclosed⟩ := okishio_eq_rate_maxSet hM hM' hE hE' hcost
  have hj₀S : j₀ ∈ S := hbasic.mem_of_closed (P := (· ∈ S)) hclosed hk
  linarith [hcostS j₀ hj₀S]

/-- `okishio_strict` recovered from `okishio_strict_basic`: in an input-connected matrix every
commodity is basic. -/
theorem okishio_strict_of_inputConnected {M M' : Matrix ι ι ℝ} (hM : Nonneg M)
    (hM' : Nonneg M') (hirr : InputConnected M') {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M' p' r')
    (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) (j₀ : ι) (hj₀ : (p ᵥ* M') j₀ < (p ᵥ* M) j₀) :
    r < r' :=
  okishio_strict_basic hM hM' hE hE' hcost j₀ hj₀ (isBasic_of_inputConnected hirr j₀)

/-- **Okishio's theorem with a constant real wage, basic-commodity form.**  The old technique is
`(A, l)`, the new one `(A', l')`, the real wage `b` is unchanged.  If at the old prices the new
technique raises no unit cost (inputs plus wages) and strictly lowers the unit cost of a
commodity `j₀` that is basic in the new augmented matrix, the rate of profit rises strictly. -/
theorem okishio_real_wage_strict_basic {A A' : Matrix ι ι ℝ} {l l' b : ι → ℝ}
    (hA : Nonneg A) (hA' : Nonneg A') (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i)
    (hl' : ∀ i, 0 ≤ l' i) {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (hE' : IsEquilibrium (augmented A' b l') p' r')
    (hcost : ∀ j, (p ᵥ* A') j + (p ⬝ᵥ b) * l' j ≤ (p ᵥ* A) j + (p ⬝ᵥ b) * l j) (j₀ : ι)
    (hj₀ : (p ᵥ* A') j₀ + (p ⬝ᵥ b) * l' j₀ < (p ᵥ* A) j₀ + (p ⬝ᵥ b) * l j₀)
    (hbasic : IsBasic (augmented A' b l') j₀) : r < r' :=
  okishio_strict_basic (augmented_nonneg hA hb hl) (augmented_nonneg hA' hb hl') hE hE'
    (fun j => by rw [augmented_vecMul, augmented_vecMul]; exact hcost j) j₀
    (by rw [augmented_vecMul, augmented_vecMul]; exact hj₀) hbasic

/-- **Innovation in a wage-good sector.**  With a constant real wage `b`, if every sector of the
new technique employs labour (`l' > 0`), then an innovation that raises no unit cost at the old
prices and strictly lowers the unit cost of a wage good (`b j₀ > 0`) strictly raises the rate of
profit: wage goods are basic in the augmented matrix. -/
theorem okishio_real_wage_strict_wage_good {A A' : Matrix ι ι ℝ} {l l' b : ι → ℝ}
    (hA : Nonneg A) (hA' : Nonneg A') (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i)
    (hl' : ∀ i, 0 < l' i) {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (hE' : IsEquilibrium (augmented A' b l') p' r')
    (hcost : ∀ j, (p ᵥ* A') j + (p ⬝ᵥ b) * l' j ≤ (p ᵥ* A) j + (p ⬝ᵥ b) * l j) (j₀ : ι)
    (hwage : 0 < b j₀)
    (hj₀ : (p ᵥ* A') j₀ + (p ⬝ᵥ b) * l' j₀ < (p ᵥ* A) j₀ + (p ⬝ᵥ b) * l j₀) : r < r' :=
  okishio_real_wage_strict_basic hA hA' hb hl (fun i => (hl' i).le) hE hE' hcost j₀ hj₀
    (isBasic_augmented_of_wage_good hA' hwage hl')

end OkishioBasic

/-! ## Pointwise Collatz–Wielandt bounds -/

section Pointwise

variable [Nonempty ι] {M : Matrix ι ι ℝ} {p : ι → ℝ} {r : ℝ}

/-- **Some sector earns at least the equilibrium rate at any test prices.**  For every strictly
positive row vector `q` there is a sector `k` with `(1 + r) (q M)_k ≤ q_k`: at the prices `q`,
sector `k`'s rate of profit is at least `r`.  (Take `k` minimising `p_k / q_k`.) -/
theorem IsEquilibrium.exists_rate_le_at (hM : Nonneg M) (h : IsEquilibrium M p r)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) : ∃ k, (1 + r) * (q ᵥ* M) k ≤ q k := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun i => p i / q i) Finset.univ_nonempty
  refine ⟨k, ?_⟩
  set s := p k / q k with hs_def
  have hs : 0 < s := div_pos (h.1 k) (hq k)
  have hps : ∀ i, s * q i ≤ p i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [le_div_iff₀ (hq i)] at this
  have hpk : p k = s * q k := by rw [hs_def]; field_simp [(hq k).ne']
  have hr := h.one_add_pos hM
  have h1 : s * (q ᵥ* M) k ≤ (p ᵥ* M) k := by
    rw [← vecMul_const_mul]; exact vecMul_mono hM hps k
  have h2 : s * ((1 + r) * (q ᵥ* M) k) ≤ s * q k :=
    calc s * ((1 + r) * (q ᵥ* M) k) = (1 + r) * (s * (q ᵥ* M) k) := by ring
      _ ≤ (1 + r) * (p ᵥ* M) k := mul_le_mul_of_nonneg_left h1 hr.le
      _ = p k := (h.2 k).symm
      _ = s * q k := hpk
  exact le_of_mul_le_mul_left h2 hs

/-- **Some sector earns at most the equilibrium rate at any test prices.**  For every strictly
positive row vector `q` there is a sector `k` with `q_k ≤ (1 + r) (q M)_k`.  (Take `k`
maximising `p_k / q_k`.) -/
theorem IsEquilibrium.exists_le_rate_at (hM : Nonneg M) (h : IsEquilibrium M p r)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) : ∃ k, q k ≤ (1 + r) * (q ᵥ* M) k := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun i => p i / q i) Finset.univ_nonempty
  refine ⟨k, ?_⟩
  set s := p k / q k with hs_def
  have hs : 0 < s := div_pos (h.1 k) (hq k)
  have hps : ∀ i, p i ≤ s * q i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [div_le_iff₀ (hq i)] at this
  have hpk : p k = s * q k := by rw [hs_def]; field_simp [(hq k).ne']
  have hr := h.one_add_pos hM
  have h1 : (p ᵥ* M) k ≤ s * (q ᵥ* M) k := by
    rw [← vecMul_const_mul]; exact vecMul_mono hM hps k
  have h2 : s * q k ≤ s * ((1 + r) * (q ᵥ* M) k) :=
    calc s * q k = p k := hpk.symm
      _ = (1 + r) * (p ᵥ* M) k := h.2 k
      _ ≤ (1 + r) * (s * (q ᵥ* M) k) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = s * ((1 + r) * (q ᵥ* M) k) := by ring
  exact le_of_mul_le_mul_left h2 hs

variable {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- Living labour: `v_j + s_j = l_j`. -/
theorem varCap_add_surplusValue (j : ι) : varCap A b l j + surplusValue A b l j = l j := by
  simp only [varCap, surplusValue]; ring

lemma constCap_nonneg (hA : Nonneg A) (hP : Productive A) (hl : ∀ i, 0 ≤ l i) (j : ι) :
    0 ≤ constCap A l j :=
  vecMul_nonneg hA (labourValue_nonneg hA hP hl) j

lemma varCap_nonneg (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 ≤ l i) (j : ι) : 0 ≤ varCap A b l j :=
  mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (labourValue_nonneg hA hP hl i) (hb i))
    (hl j)

/-- **Pointwise value–price comparison (upper).**  At an equilibrium of the augmented economy,
some sector's value rate of profit `s_j / (c_j + v_j)` is at least the price rate of profit `r`
(stated multiplicatively). -/
theorem exists_valueRate_ge (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 < l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r) :
    ∃ j, r * (constCap A l j + varCap A b l j) ≤ surplusValue A b l j := by
  have hl0 : ∀ i, 0 ≤ l i := fun i => (hl i).le
  have hΛ : ∀ i, 0 < labourValue A l i := fun i =>
    lt_of_lt_of_le (hl i) (le_labourValue hA hP hl0 i)
  obtain ⟨j, hj⟩ := hE.exists_rate_le_at (augmented_nonneg hA hb hl0) hΛ
  refine ⟨j, ?_⟩
  rw [← cost_eq_vecMul_augmented, value_decomposition (b := b) hA hP j] at hj
  linarith

/-- **Pointwise value–price comparison (lower).**  Some sector's value rate of profit is at most
the price rate of profit `r`. -/
theorem exists_valueRate_le (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 < l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r) :
    ∃ j, surplusValue A b l j ≤ r * (constCap A l j + varCap A b l j) := by
  have hl0 : ∀ i, 0 ≤ l i := fun i => (hl i).le
  have hΛ : ∀ i, 0 < labourValue A l i := fun i =>
    lt_of_lt_of_le (hl i) (le_labourValue hA hP hl0 i)
  obtain ⟨j, hj⟩ := hE.exists_le_rate_at (augmented_nonneg hA hb hl0) hΛ
  refine ⟨j, ?_⟩
  rw [← cost_eq_vecMul_augmented, value_decomposition (b := b) hA hP j] at hj
  linarith

end Pointwise

/-! ## Okishio versus the falling rate of profit -/

/-- A sequence of **viable innovations at a constant real wage**.  The real wage bundle `b ≥ 0`
is fixed; at date `n` the technique is `(A n, l n)` with `A n ≥ 0` productive and `l n > 0`, and
`(p n, r n)` is a uniform-rate equilibrium of the augmented matrix `A n + b (l n)`.  Each new
technique is viable at the old prices: it raises no unit cost (inputs plus wages) when costed at
`p n`.  This is the cost criterion of `okishio_real_wage`. -/
structure ViableSequence (A : ℕ → Matrix ι ι ℝ) (b : ι → ℝ) (l : ℕ → ι → ℝ)
    (p : ℕ → ι → ℝ) (r : ℕ → ℝ) : Prop where
  /-- The real wage bundle is nonnegative. -/
  wage_nonneg : ∀ i, 0 ≤ b i
  /-- Every input matrix is nonnegative. -/
  nonneg : ∀ n, Nonneg (A n)
  /-- Every input matrix is productive. -/
  productive : ∀ n, Productive (A n)
  /-- Every sector employs labour at every date. -/
  labour_pos : ∀ n i, 0 < l n i
  /-- `(p n, r n)` is an equilibrium of the augmented matrix at date `n`. -/
  equilibrium : ∀ n, IsEquilibrium (augmented (A n) b (l n)) (p n) (r n)
  /-- Each step is viable at the old prices. -/
  viable : ∀ n j, (p n ᵥ* A (n + 1)) j + (p n ⬝ᵥ b) * l (n + 1) j ≤
    (p n ᵥ* A n) j + (p n ⬝ᵥ b) * l n j

namespace ViableSequence

variable [Nonempty ι] {A : ℕ → Matrix ι ι ℝ} {b : ι → ℝ} {l : ℕ → ι → ℝ} {p : ℕ → ι → ℝ}
  {r : ℕ → ℝ}

/-- **The rate of profit never falls** along a sequence of viable innovations at a constant real
wage (iterating `okishio_real_wage`). -/
theorem rate_monotone (h : ViableSequence A b l p r) : Monotone r :=
  monotone_nat_of_le_succ fun n =>
    okishio_real_wage (h.nonneg n) (h.nonneg (n + 1)) h.wage_nonneg
      (fun i => (h.labour_pos n i).le) (fun i => (h.labour_pos (n + 1) i).le)
      (h.equilibrium n) (h.equilibrium (n + 1)) (h.viable n)

/-- **Some sector keeps a value rate of profit at least `r 0`.**  At every date `n` there is a
sector `j` whose value rate of profit `s_j / (c_j + v_j)` is at least the initial equilibrium
rate `r 0` (stated multiplicatively).  No sign condition on `r 0` is needed. -/
theorem exists_valueRate_ge (h : ViableSequence A b l p r) (n : ℕ) :
    ∃ j, r 0 * (constCap (A n) (l n) j + varCap (A n) b (l n) j) ≤
      surplusValue (A n) b (l n) j := by
  obtain ⟨j, hj⟩ := Grundrisse.exists_valueRate_ge (h.nonneg n) (h.productive n) h.wage_nonneg
    (h.labour_pos n) (h.equilibrium n)
  refine ⟨j, ?_⟩
  have hl0 : ∀ i, 0 ≤ l n i := fun i => (h.labour_pos n i).le
  have hc := constCap_nonneg (h.nonneg n) (h.productive n) hl0 j
  have hv := varCap_nonneg (h.nonneg n) (h.productive n) h.wage_nonneg hl0 j
  have hrn : r 0 ≤ r n := h.rate_monotone (Nat.zero_le n)
  have : r 0 * (constCap (A n) (l n) j + varCap (A n) b (l n) j) ≤
      r n * (constCap (A n) (l n) j + varCap (A n) b (l n) j) :=
    mul_le_mul_of_nonneg_right hrn (add_nonneg hc hv)
  linarith

/-- **Theorem A (Okishio versus the falling rate of profit).**  Along a sequence of viable
innovations at a constant real wage, at every date `n` there is a sector `j` whose ratio of dead
to living labour is at most `1 / r 0`, stated multiplicatively: `r 0 · c_j ≤ v_j + s_j`.

The intended hypothesis `r 0 > 0` is not needed in this multiplicative form: if `r 0 ≤ 0` the
inequality holds in every sector because `c_j ≥ 0` and `v_j + s_j = l_j > 0`.  It is needed for
the ratio form `exists_sector_ratio_le`. -/
theorem exists_sector_dead_living_le (h : ViableSequence A b l p r) (n : ℕ) :
    ∃ j, r 0 * constCap (A n) (l n) j ≤ varCap (A n) b (l n) j + surplusValue (A n) b (l n) j := by
  obtain ⟨j, hj⟩ := h.exists_valueRate_ge n
  refine ⟨j, ?_⟩
  have hl0 : ∀ i, 0 ≤ l n i := fun i => (h.labour_pos n i).le
  have hc := constCap_nonneg (h.nonneg n) (h.productive n) hl0 j
  have hv := varCap_nonneg (h.nonneg n) (h.productive n) h.wage_nonneg hl0 j
  have hL : varCap (A n) b (l n) j + surplusValue (A n) b (l n) j = l n j :=
    varCap_add_surplusValue j
  have hlj := h.labour_pos n j
  rcases le_or_gt 0 (r 0) with hr0 | hr0
  · -- `r 0 c_j ≤ s_j - r 0 v_j ≤ s_j ≤ v_j + s_j`
    have : 0 ≤ r 0 * varCap (A n) b (l n) j := mul_nonneg hr0 hv
    nlinarith
  · -- `r 0 c_j ≤ 0 < l_j`
    nlinarith [mul_nonneg (neg_nonneg.mpr hr0.le) hc]

/-- The dead-to-living-labour form of Theorem A with the division written out: since
`v_j + s_j = l_j > 0`, the ratio `c_j / (v_j + s_j)` is at most `1 / r 0`. -/
theorem exists_sector_ratio_le (h : ViableSequence A b l p r) (hr0 : 0 < r 0) (n : ℕ) :
    ∃ j, constCap (A n) (l n) j / (varCap (A n) b (l n) j + surplusValue (A n) b (l n) j) ≤
      1 / r 0 := by
  obtain ⟨j, hj⟩ := h.exists_sector_dead_living_le n
  refine ⟨j, ?_⟩
  have hpos : 0 < varCap (A n) b (l n) j + surplusValue (A n) b (l n) j := by
    rw [varCap_add_surplusValue]; exact h.labour_pos n j
  rw [div_le_div_iff₀ hpos hr0]
  linarith

/-- **Pigeonhole form of Theorem A.**  Some single sector `j` has dead-to-living-labour ratio
`c_j / (v_j + s_j)` at most `1 / r 0` at infinitely many dates.  (Finitely many sectors share the
infinitely many dates supplied by `exists_sector_ratio_le`; the proof uses
`Filter.eventually_all` over the finite type `ι`.) -/
theorem exists_sector_frequently_bounded (h : ViableSequence A b l p r) (hr0 : 0 < r 0) :
    ∃ j, ∃ᶠ n in atTop,
      constCap (A n) (l n) j / (varCap (A n) b (l n) j + surplusValue (A n) b (l n) j) ≤
        1 / r 0 := by
  by_contra hcon
  simp only [not_exists, Filter.not_frequently, not_le] at hcon
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hcon).exists
  obtain ⟨j, hj⟩ := h.exists_sector_ratio_le hr0 n
  exact (hn j).not_ge hj

/-- **Theorem B (dead labour cannot outgrow living labour in every sector).**  With finitely
many sectors (`ι` finite and nonempty), along a sequence of viable innovations at a constant real
wage with initial rate of profit `r 0 > 0`, it is impossible that the ratio of dead to living
labour `c_j / (v_j + s_j)` tends to infinity in every sector.

Interpretation.  Viable innovations at a constant real wage cannot raise the dead-to-living-labour
ratio without bound in every sector, so the maximum-rate-of-profit argument for Marx's law of the
tendency of the rate of profit to fall (Marx, *Capital* Vol. III, Part III; see
`tendsto_profitRate_zero_atTop`) cannot apply to them (Okishio 1961, "Technical Changes and the
Rate of Profit", Kobe University Economic Review 7).  The division is safe: `v_j + s_j = l_j > 0`
(`varCap_add_surplusValue`). -/
theorem not_forall_tendsto_deadLiving_atTop (h : ViableSequence A b l p r) (hr0 : 0 < r 0) :
    ¬ ∀ j, Tendsto (fun n => constCap (A n) (l n) j /
      (varCap (A n) b (l n) j + surplusValue (A n) b (l n) j)) atTop atTop := by
  intro hall
  obtain ⟨j, hj⟩ := h.exists_sector_frequently_bounded hr0
  obtain ⟨n, hle, hgt⟩ := (hj.and_eventually ((hall j).eventually_gt_atTop (1 / r 0))).exists
  exact hle.not_gt hgt

/-- **Marx's value rate of profit cannot vanish in every sector.**  Along a sequence of viable
innovations at a constant real wage with initial rate of profit `r 0 > 0`, and a real wage that
contains some commodity (`b i > 0` for some `i`), it is impossible that the value rate of profit
`s_j / (c_j + v_j)` tends to `0` in every sector: at every date some sector's value rate is at
least `r 0`.  The hypothesis on `b` makes `c_j + v_j > 0`, so the division is genuine. -/
theorem not_forall_tendsto_profitRate_zero (h : ViableSequence A b l p r) (hr0 : 0 < r 0)
    (hb : ∃ i, 0 < b i) :
    ¬ ∀ j, Tendsto (fun n => profitRate (constCap (A n) (l n) j) (varCap (A n) b (l n) j)
      (surplusValue (A n) b (l n) j)) atTop (𝓝 0) := by
  intro hall
  have hev : ∀ j, ∀ᶠ n in atTop, profitRate (constCap (A n) (l n) j) (varCap (A n) b (l n) j)
      (surplusValue (A n) b (l n) j) < r 0 := fun j =>
    (hall j).eventually (eventually_lt_nhds hr0)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hev).exists
  obtain ⟨j, hj⟩ := h.exists_valueRate_ge n
  have hl0 : ∀ i, 0 ≤ l n i := fun i => (h.labour_pos n i).le
  have hc := constCap_nonneg (h.nonneg n) (h.productive n) hl0 j
  -- `Λ b > 0`, hence `v_j > 0`
  obtain ⟨i₀, hi₀⟩ := hb
  have hΛb : 0 < labourValue (A n) (l n) ⬝ᵥ b := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg
      (labourValue_nonneg (h.nonneg n) (h.productive n) hl0 i) (h.wage_nonneg i))
      ⟨i₀, Finset.mem_univ _, mul_pos ?_ hi₀⟩
    exact lt_of_lt_of_le (h.labour_pos n i₀) (le_labourValue (h.nonneg n) (h.productive n) hl0 i₀)
  have hv : 0 < varCap (A n) b (l n) j := mul_pos hΛb (h.labour_pos n j)
  have hcv : 0 < constCap (A n) (l n) j + varCap (A n) b (l n) j := by linarith
  have hge : r 0 ≤ profitRate (constCap (A n) (l n) j) (varCap (A n) b (l n) j)
      (surplusValue (A n) b (l n) j) := by
    unfold profitRate
    rw [le_div_iff₀ hcv]
    exact hj
  exact (hn j).not_ge hge

/-- A stationary economy is a (trivially) viable sequence. -/
theorem const {A : Matrix ι ι ℝ} {b l p : ι → ℝ} {r : ℝ} (hb : ∀ i, 0 ≤ b i) (hA : Nonneg A)
    (hP : Productive A) (hl : ∀ i, 0 < l i) (hE : IsEquilibrium (augmented A b l) p r) :
    ViableSequence (fun _ => A) b (fun _ => l) (fun _ => p) (fun _ => r) :=
  ⟨hb, fun _ => hA, fun _ => hP, fun _ => hl, fun _ => hE, fun _ _ => le_rfl⟩

end ViableSequence

section Unbundled

variable [Nonempty ι]

/-- **Theorem A (Okishio versus the falling rate of profit), hypotheses written out.**  Fix a
real wage `b ≥ 0` and techniques `(A n, l n)` with `A n ≥ 0` productive and `l n > 0`, with
equilibria `(p n, r n)` of the augmented matrices `A n + b (l n)`, each step viable at the old
prices.  Then at every date `n` some sector `j` satisfies `r 0 · c_j ≤ v_j + s_j`: its ratio of
dead to living labour is at most `1 / r 0` (when `r 0 > 0`).  The condition `r 0 > 0` is not
needed for this multiplicative form (see `ViableSequence.exists_sector_dead_living_le`). -/
theorem okishio_exists_sector_dead_living_le {A : ℕ → Matrix ι ι ℝ} {b : ι → ℝ}
    {l : ℕ → ι → ℝ} {p : ℕ → ι → ℝ} {r : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hA : ∀ n, Nonneg (A n)) (hP : ∀ n, Productive (A n)) (hl : ∀ n i, 0 < l n i)
    (hE : ∀ n, IsEquilibrium (augmented (A n) b (l n)) (p n) (r n))
    (hviable : ∀ n j, (p n ᵥ* A (n + 1)) j + (p n ⬝ᵥ b) * l (n + 1) j ≤
      (p n ᵥ* A n) j + (p n ⬝ᵥ b) * l n j) (n : ℕ) :
    ∃ j, r 0 * constCap (A n) (l n) j ≤ varCap (A n) b (l n) j + surplusValue (A n) b (l n) j :=
  (ViableSequence.mk hb hA hP hl hE hviable).exists_sector_dead_living_le n

/-- **Theorem B (Okishio versus the falling rate of profit), hypotheses written out.**  Under the
hypotheses of `okishio_exists_sector_dead_living_le` and `r 0 > 0`, the ratio of dead to living
labour `c_j / (v_j + s_j)` cannot tend to infinity in every sector.

Viable innovations at a constant real wage cannot raise the dead-to-living-labour ratio without
bound in every sector, so the maximum-rate-of-profit argument for Marx's law of the tendency of
the rate of profit to fall (Marx, *Capital* Vol. III, Part III) cannot apply to them (Okishio
1961, "Technical Changes and the Rate of Profit", Kobe University Economic Review 7). -/
theorem okishio_not_forall_tendsto_deadLiving_atTop {A : ℕ → Matrix ι ι ℝ} {b : ι → ℝ}
    {l : ℕ → ι → ℝ} {p : ℕ → ι → ℝ} {r : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hA : ∀ n, Nonneg (A n)) (hP : ∀ n, Productive (A n)) (hl : ∀ n i, 0 < l n i)
    (hE : ∀ n, IsEquilibrium (augmented (A n) b (l n)) (p n) (r n))
    (hviable : ∀ n j, (p n ᵥ* A (n + 1)) j + (p n ⬝ᵥ b) * l (n + 1) j ≤
      (p n ᵥ* A n) j + (p n ⬝ᵥ b) * l n j) (hr0 : 0 < r 0) :
    ¬ ∀ j, Tendsto (fun n => constCap (A n) (l n) j /
      (varCap (A n) b (l n) j + surplusValue (A n) b (l n) j)) atTop atTop :=
  (ViableSequence.mk hb hA hP hl hE hviable).not_forall_tendsto_deadLiving_atTop hr0

end Unbundled

/-! ## The wage–profit trade-off

Two comparisons of given equilibria, both corollaries of Okishio's theorem: no Perron–Frobenius
theory is needed. -/

section WageProfit

variable [Nonempty ι] {A : Matrix ι ι ℝ} {b l : ι → ℝ}

/-- **Wage–profit trade-off.**  With the technique `(A, l)` fixed, a higher real wage
`b ≤ b'` gives a weakly lower equilibrium rate of profit.  This is a comparison of two given
equilibria and needs no Perron–Frobenius theory: at the high-wage prices `p'` the low-wage
technique costs no more, so the weak Okishio theorem applies. -/
theorem wage_profit_tradeoff (hA : Nonneg A) {b' : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hbb' : ∀ i, b i ≤ b' i) (hl : ∀ i, 0 ≤ l i) {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (hE' : IsEquilibrium (augmented A b' l) p' r') :
    r' ≤ r := by
  have hb' : ∀ i, 0 ≤ b' i := fun i => le_trans (hb i) (hbb' i)
  refine okishio (augmented_nonneg hA hb' hl) (augmented_nonneg hA hb hl) hE' hE fun j => ?_
  rw [augmented_vecMul, augmented_vecMul]
  have hdot : p' ⬝ᵥ b ≤ p' ⬝ᵥ b' :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbb' i) (hE'.1 i).le
  have := mul_le_mul_of_nonneg_right hdot (hl j)
  linarith

/-- **Wage–profit trade-off, strict form.**  If moreover the lower-wage augmented matrix is
irreducible, the wage rises strictly for some good, and some sector employs labour, then the
rate of profit falls strictly. -/
theorem wage_profit_tradeoff_strict (hA : Nonneg A) {b' : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hbb' : ∀ i, b i ≤ b' i) (hl : ∀ i, 0 ≤ l i) (hirr : (augmented A b l).IsIrreducible)
    {j : ι} (hj : b j < b' j) {k : ι} (hk : 0 < l k) {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (hE' : IsEquilibrium (augmented A b' l) p' r') :
    r' < r := by
  have hb' : ∀ i, 0 ≤ b' i := fun i => le_trans (hb i) (hbb' i)
  have hdot : p' ⬝ᵥ b ≤ p' ⬝ᵥ b' :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbb' i) (hE'.1 i).le
  have hdot' : p' ⬝ᵥ b < p' ⬝ᵥ b' :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hbb' i) (hE'.1 i).le)
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hj (hE'.1 j)⟩
  refine okishio_strict_of_isIrreducible (augmented_nonneg hA hb' hl) hirr hE' hE
    (fun i => ?_) k ?_
  · rw [augmented_vecMul, augmented_vecMul]
    have := mul_le_mul_of_nonneg_right hdot (hl i)
    linarith
  · rw [augmented_vecMul, augmented_vecMul]
    have := mul_lt_mul_of_pos_right hdot' hk
    linarith

end WageProfit

/-! ## The basic-commodity hypothesis cannot be dropped

Two commodities; commodity `0` is the only wage good, commodity `1` is a luxury that is used
nowhere, neither as a means of production nor through wages.  Sector `1` adopts a technique that
needs less of commodity `0`; at the old prices its unit cost falls strictly, yet the rate of
profit stays at `100%`. -/

namespace NonBasicExample

/-- Old input matrix: each sector uses `1/4` unit of commodity `0`. -/
noncomputable def luxA : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 1 / 4; 0, 0]
/-- New input matrix: sector `1` no longer uses commodity `0` as a means of production. -/
noncomputable def luxA' : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 4, 0; 0, 0]
/-- Real wage: `1/4` unit of commodity `0` per unit of labour. -/
noncomputable def luxWage : Fin 2 → ℝ := ![1 / 4, 0]
/-- Direct labour, unchanged. -/
def luxL : Fin 2 → ℝ := ![1, 1]
/-- Old prices. -/
def luxP : Fin 2 → ℝ := ![1, 1]
/-- New prices. -/
noncomputable def luxP' : Fin 2 → ℝ := ![1, 1 / 2]

lemma luxA_nonneg : Nonneg luxA := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [luxA]

lemma luxA'_nonneg : Nonneg luxA' := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [luxA']

lemma luxWage_nonneg : ∀ i, 0 ≤ luxWage i := by
  intro i; fin_cases i <;> norm_num [luxWage]

lemma luxL_pos : ∀ i, 0 < luxL i := by
  intro i; fin_cases i <;> norm_num [luxL]

lemma luxA_productive : Productive luxA := by
  refine ⟨![1, 1], fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
  fin_cases i <;> norm_num [luxA, mulVec, dotProduct, Fin.sum_univ_two]

lemma luxA'_productive : Productive luxA' := by
  refine ⟨![1, 1], fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
  fin_cases i <;> norm_num [luxA', mulVec, dotProduct, Fin.sum_univ_two]

/-- The old economy is in equilibrium at prices `(1, 1)` with a `100%` rate of profit. -/
theorem lux_equilibrium : IsEquilibrium (augmented luxA luxWage luxL) luxP 1 := by
  refine ⟨fun i => by fin_cases i <;> norm_num [luxP], fun j => ?_⟩
  rw [augmented_vecMul]
  fin_cases j <;> simp [luxA, luxWage, luxL, luxP, vecMul, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- The new economy is in equilibrium at prices `(1, 1/2)`, again with a `100%` rate of
profit. -/
theorem lux_equilibrium' : IsEquilibrium (augmented luxA' luxWage luxL) luxP' 1 := by
  refine ⟨fun i => by fin_cases i <;> norm_num [luxP'], fun j => ?_⟩
  rw [augmented_vecMul]
  fin_cases j <;> simp [luxA', luxWage, luxL, luxP', vecMul, dotProduct, Fin.sum_univ_two] <;>
    norm_num

/-- At the old prices the new technique raises no unit cost. -/
theorem lux_cost (j : Fin 2) :
    (luxP ᵥ* augmented luxA' luxWage luxL) j ≤ (luxP ᵥ* augmented luxA luxWage luxL) j := by
  rw [augmented_vecMul, augmented_vecMul]
  fin_cases j <;> simp [luxA, luxA', luxWage, luxL, luxP, vecMul, dotProduct, Fin.sum_univ_two]

/-- At the old prices the new technique strictly lowers the unit cost of commodity `1`. -/
theorem lux_cost_strict :
    (luxP ᵥ* augmented luxA' luxWage luxL) 1 < (luxP ᵥ* augmented luxA luxWage luxL) 1 := by
  rw [augmented_vecMul, augmented_vecMul]
  simp [luxA, luxA', luxWage, luxL, luxP, vecMul, dotProduct, Fin.sum_univ_two]

lemma lux_row_one (c : Fin 2) : augmented luxA' luxWage luxL 1 c = 0 := by
  fin_cases c <;> simp [augmented, luxA', luxWage, luxL]

/-- Commodity `1` is not basic in the new technique: it enters nothing but itself. -/
theorem lux_not_basic : ¬ IsBasic (augmented luxA' luxWage luxL) 1 := by
  intro h
  have key : ∀ k, Relation.ReflTransGen
      (fun i j => 0 < augmented luxA' luxWage luxL i j) 1 k → k = 1 := by
    intro k hk
    induction hk with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      rw [lux_row_one] at hbc
      exact absurd hbc (lt_irrefl 0)
  exact absurd (key 0 (h 0)) (by decide)

/-- **The basic-commodity hypothesis of `okishio_strict_basic` cannot be dropped.**  Without it,
a technique that raises no unit cost at the old prices and strictly lowers one of them need not
raise the rate of profit: in the example above the rate stays at `100%`. -/
theorem okishio_strict_needs_basic :
    ¬ ∀ (M M' : Matrix (Fin 2) (Fin 2) ℝ) (p p' : Fin 2 → ℝ) (r r' : ℝ) (j₀ : Fin 2),
      Nonneg M → Nonneg M' → IsEquilibrium M p r → IsEquilibrium M' p' r' →
      (∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) → (p ᵥ* M') j₀ < (p ᵥ* M) j₀ → r < r' := by
  intro h
  have := h _ _ _ _ _ _ 1 (augmented_nonneg luxA_nonneg luxWage_nonneg fun i => (luxL_pos i).le)
    (augmented_nonneg luxA'_nonneg luxWage_nonneg fun i => (luxL_pos i).le)
    lux_equilibrium lux_equilibrium' lux_cost lux_cost_strict
  exact lt_irrefl _ this

/-- **The same in the constant-real-wage form.**  Even with productive input matrices, strictly
positive direct labour and a nonnegative real wage, the conclusion of
`okishio_real_wage_strict_basic` fails without the basic-commodity hypothesis. -/
theorem okishio_real_wage_strict_needs_basic :
    ¬ ∀ (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b l l' p p' : Fin 2 → ℝ) (r r' : ℝ) (j₀ : Fin 2),
      Nonneg A → Nonneg A' → Productive A → Productive A' → (∀ i, 0 ≤ b i) →
      (∀ i, 0 < l i) → (∀ i, 0 < l' i) →
      IsEquilibrium (augmented A b l) p r → IsEquilibrium (augmented A' b l') p' r' →
      (∀ j, (p ᵥ* A') j + (p ⬝ᵥ b) * l' j ≤ (p ᵥ* A) j + (p ⬝ᵥ b) * l j) →
      (p ᵥ* A') j₀ + (p ⬝ᵥ b) * l' j₀ < (p ᵥ* A) j₀ + (p ⬝ᵥ b) * l j₀ → r < r' := by
  intro h
  have hcost : ∀ j, (luxP ᵥ* luxA') j + (luxP ⬝ᵥ luxWage) * luxL j ≤
      (luxP ᵥ* luxA) j + (luxP ⬝ᵥ luxWage) * luxL j := fun j => by
    have := lux_cost j; rwa [augmented_vecMul, augmented_vecMul] at this
  have hstrict : (luxP ᵥ* luxA') 1 + (luxP ⬝ᵥ luxWage) * luxL 1 <
      (luxP ᵥ* luxA) 1 + (luxP ⬝ᵥ luxWage) * luxL 1 := by
    have := lux_cost_strict; rwa [augmented_vecMul, augmented_vecMul] at this
  exact lt_irrefl _ (h _ _ _ _ _ _ _ _ _ 1 luxA_nonneg luxA'_nonneg luxA_productive
    luxA'_productive luxWage_nonneg luxL_pos luxL_pos lux_equilibrium lux_equilibrium' hcost
    hstrict)

/-- The innovation of the example as a sequence of techniques: `luxA` at date `0`, `luxA'`
afterwards. -/
noncomputable def luxSeqA : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => luxA
  | _ + 1 => luxA'

/-- The corresponding equilibrium prices. -/
noncomputable def luxSeqP : ℕ → Fin 2 → ℝ
  | 0 => luxP
  | _ + 1 => luxP'

/-- **Non-vacuity of `ViableSequence`.**  The example's innovation, followed by no further
change, is a viable sequence at a constant real wage with rate of profit `1 > 0` throughout. -/
theorem lux_viableSequence :
    ViableSequence luxSeqA luxWage (fun _ => luxL) luxSeqP (fun _ => 1) where
  wage_nonneg := luxWage_nonneg
  nonneg n := by
    cases n with
    | zero => exact luxA_nonneg
    | succ => exact luxA'_nonneg
  productive n := by
    cases n with
    | zero => exact luxA_productive
    | succ => exact luxA'_productive
  labour_pos _ := luxL_pos
  equilibrium n := by
    cases n with
    | zero => exact lux_equilibrium
    | succ => exact lux_equilibrium'
  viable n j := by
    cases n with
    | zero =>
      have := lux_cost j
      rw [augmented_vecMul, augmented_vecMul] at this
      exact this
    | succ => exact le_rfl

end NonBasicExample

end Grundrisse
