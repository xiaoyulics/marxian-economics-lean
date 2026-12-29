import Grundrisse.Basic

/-!
# Uniform-profit-rate equilibria without Perron–Frobenius

A price equilibrium for an (augmented) input matrix `M` is a strictly positive row vector `p`
and a scalar `r` with `p = (1 + r) p M`.  Perron–Frobenius is what guarantees that such an
equilibrium *exists* (for indecomposable `M`).  Everything in this file is about what follows
*given* an equilibrium, and it needs only a ratio (Collatz–Wielandt type) comparison argument:

* the equilibrium profit rate is unique (`IsEquilibrium.rate_unique`);
* Okishio's theorem: a technical change that does not raise unit costs at the old prices
  cannot lower the equilibrium profit rate (`okishio`), and strictly raises it when the new
  technology is input-connected and some cost strictly falls (`okishio_strict`);
* the equilibrium (price) rate of profit lies between the smallest and the largest sectoral
  value rates of profit `s_j / (c_j + v_j)` (`value_price_sandwich`);
* all of these are instances of one bracket: for any positive test price vector `q`, the
  equilibrium rate lies between the extreme sectoral profit rates computed at `q`
  (`IsEquilibrium.rate_bracket`).
-/

open Matrix

namespace Grundrisse

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `p` is a strictly positive price vector supporting the uniform profit rate `r` on the
(augmented) input matrix `M`: `p = (1 + r) p M`. -/
def IsEquilibrium (M : Matrix ι ι ℝ) (p : ι → ℝ) (r : ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∀ j, p j = (1 + r) * (p ᵥ* M) j

section Comparison

variable [Nonempty ι] {M : Matrix ι ι ℝ} {p : ι → ℝ} {r : ℝ}

lemma IsEquilibrium.one_add_pos (hM : Nonneg M) (h : IsEquilibrium M p r) : 0 < 1 + r := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h1 := h.2 j
  have h2 := h.1 j
  have h3 := vecMul_nonneg hM (fun i => (h.1 i).le) j
  by_contra hneg
  push Not at hneg
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(1 + r)) h3]

/-- **Upper comparison.**  If some strictly positive row vector `q` satisfies
`q ≤ (1 + ρ) q M`, then every equilibrium rate `r` is at most `ρ`. -/
theorem IsEquilibrium.rate_le (hM : Nonneg M) (h : IsEquilibrium M p r) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) {ρ : ℝ} (hρ : 0 < 1 + ρ) (hqM : ∀ j, q j ≤ (1 + ρ) * (q ᵥ* M) j) :
    r ≤ ρ := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun i => p i / q i) Finset.univ_nonempty
  set s := p k / q k with hs_def
  have hs : 0 < s := div_pos (h.1 k) (hq k)
  have hps : ∀ i, s * q i ≤ p i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [le_div_iff₀ (hq i)] at this
  have hpk : p k = s * q k := by rw [hs_def]; field_simp [(hq k).ne']
  have hr := h.one_add_pos hM
  have h1 : s * (q ᵥ* M) k ≤ (p ᵥ* M) k := by
    rw [← vecMul_const_mul]; exact vecMul_mono hM hps k
  have e1 : (1 + ρ) * p k = (1 + ρ) * (1 + r) * (p ᵥ* M) k := by rw [h.2 k]; ring
  have e2 : (1 + ρ) * (1 + r) * (s * (q ᵥ* M) k) ≤ (1 + ρ) * (1 + r) * (p ᵥ* M) k :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e3 : (1 + r) * s * q k ≤ (1 + r) * s * ((1 + ρ) * (q ᵥ* M) k) :=
    mul_le_mul_of_nonneg_left (hqM k) (by positivity)
  have e5 : (1 + r) * p k = (1 + r) * s * q k := by rw [hpk]; ring
  have e4 : (1 + r) * p k ≤ (1 + ρ) * p k := by nlinarith [e1, e2, e3, e5]
  have := le_of_mul_le_mul_right e4 (h.1 k)
  linarith

/-- **Lower comparison.**  If some strictly positive row vector `q` satisfies
`(1 + ρ) q M ≤ q`, then every equilibrium rate `r` is at least `ρ`. -/
theorem IsEquilibrium.le_rate (hM : Nonneg M) (h : IsEquilibrium M p r) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) {ρ : ℝ} (hqM : ∀ j, (1 + ρ) * (q ᵥ* M) j ≤ q j) : ρ ≤ r := by
  have hr := h.one_add_pos hM
  rcases le_or_gt (1 + ρ) 0 with hρ | hρ
  · linarith
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun i => p i / q i) Finset.univ_nonempty
  set s := p k / q k with hs_def
  have hs : 0 < s := div_pos (h.1 k) (hq k)
  have hps : ∀ i, p i ≤ s * q i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [div_le_iff₀ (hq i)] at this
  have hpk : p k = s * q k := by rw [hs_def]; field_simp [(hq k).ne']
  have h1 : (p ᵥ* M) k ≤ s * (q ᵥ* M) k := by
    rw [← vecMul_const_mul]; exact vecMul_mono hM hps k
  have e1 : (1 + ρ) * p k = (1 + ρ) * (1 + r) * (p ᵥ* M) k := by rw [h.2 k]; ring
  have e2 : (1 + ρ) * (1 + r) * (p ᵥ* M) k ≤ (1 + ρ) * (1 + r) * (s * (q ᵥ* M) k) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have e3 : (1 + r) * s * ((1 + ρ) * (q ᵥ* M) k) ≤ (1 + r) * s * q k :=
    mul_le_mul_of_nonneg_left (hqM k) (by positivity)
  have e5 : (1 + r) * p k = (1 + r) * s * q k := by rw [hpk]; ring
  have e4 : (1 + ρ) * p k ≤ (1 + r) * p k := by nlinarith [e1, e2, e3, e5]
  have := le_of_mul_le_mul_right e4 (h.1 k)
  linarith

/-- **Uniqueness of the equilibrium rate of profit** (no Perron–Frobenius needed). -/
theorem IsEquilibrium.rate_unique (hM : Nonneg M) {q : ι → ℝ} {r' : ℝ}
    (h : IsEquilibrium M p r) (h' : IsEquilibrium M q r') : r = r' :=
  le_antisymm
    (h.rate_le hM h'.1 (h'.one_add_pos hM) fun j => (h'.2 j).le)
    (h.le_rate hM h'.1 fun j => (h'.2 j).symm.le)

/-- **Collatz–Wielandt bracket.**  For *any* strictly positive test price vector `q`, if every
sector's profit rate computed at `q`, namely `q_j / (q M)_j - 1`, lies in `[ρlo, ρhi]` (stated
multiplicatively), then the equilibrium rate lies in `[ρlo, ρhi]`.  With `q = Λ` this is the
value–price bracket; with `q` the old prices and `M` a new technique (possibly with a new real
wage) it is a quantitative Okishio theorem. -/
theorem IsEquilibrium.rate_bracket (hM : Nonneg M) (h : IsEquilibrium M p r) {q : ι → ℝ}
    (hq : ∀ i, 0 < q i) {ρlo ρhi : ℝ} (hρ : 0 < 1 + ρhi)
    (hlo : ∀ j, (1 + ρlo) * (q ᵥ* M) j ≤ q j) (hhi : ∀ j, q j ≤ (1 + ρhi) * (q ᵥ* M) j) :
    ρlo ≤ r ∧ r ≤ ρhi :=
  ⟨h.le_rate hM hq hlo, h.rate_le hM hq hρ hhi⟩

end Comparison

/-! ## Okishio's theorem -/

section Okishio

variable [Nonempty ι]

/-- **Okishio's theorem (weak form)** (Okishio 1961, "Technical changes and the rate of profit",
Kobe University Economic Review 7; Roemer 1981, Theorem 4.6).  Let `(p, r)` be an equilibrium for
the old augmented input matrix `M` and `(p', r')` one for the new matrix `M'`.  If the new
technique does not raise any unit cost when evaluated at the *old* prices, then the new profit
rate is no lower.  Both equilibria are hypotheses: their existence is a Perron–Frobenius
statement, which the library does not use. -/
theorem okishio {M M' : Matrix ι ι ℝ} (hM : Nonneg M) (hM' : Nonneg M')
    {p p' : ι → ℝ} {r r' : ℝ} (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M' p' r')
    (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) : r ≤ r' := by
  have h1 := hE.one_add_pos hM
  refine hE'.le_rate hM' hE.1 fun j => ?_
  calc (1 + r) * (p ᵥ* M') j ≤ (1 + r) * (p ᵥ* M) j :=
        mul_le_mul_of_nonneg_left (hcost j) h1.le
    _ = p j := (hE.2 j).symm

/-- Okishio's theorem stated with a constant real wage `b`: the old technique is `(A, l)`, the
new one `(A', l')`, and the cost criterion is applied to input-plus-wage costs at old prices. -/
theorem okishio_real_wage {A A' : Matrix ι ι ℝ} {l l' b : ι → ℝ}
    (hA : Nonneg A) (hA' : Nonneg A') (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i)
    (hl' : ∀ i, 0 ≤ l' i) {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) (hE' : IsEquilibrium (augmented A' b l') p' r')
    (hcost : ∀ j, (p ᵥ* A') j + (p ⬝ᵥ b) * l' j ≤ (p ᵥ* A) j + (p ⬝ᵥ b) * l j) :
    r ≤ r' :=
  okishio (augmented_nonneg hA hb hl) (augmented_nonneg hA' hb hl') hE hE' fun j => by
    rw [augmented_vecMul, augmented_vecMul]; exact hcost j

/-- A matrix is *input-connected* if every nonempty proper set of sectors uses, as an input,
some commodity produced outside the set.  (For nonnegative matrices this is indecomposability:
every commodity is basic.) -/
def InputConnected (M : Matrix ι ι ℝ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ k ∉ S, 0 < M k i

/-- **Okishio's theorem (strict form).**  If moreover the new technique is input-connected and
strictly lowers the unit cost of at least one sector at the old prices, the profit rate rises
strictly.  Input-connectedness of the whole new matrix is stronger than Okishio's own condition
(that the innovating sector produces a basic commodity); it is sufficient. -/
theorem okishio_strict {M M' : Matrix ι ι ℝ} (hM : Nonneg M) (hM' : Nonneg M')
    (hirr : InputConnected M')
    {p p' : ι → ℝ} {r r' : ℝ} (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M' p' r')
    (hcost : ∀ j, (p ᵥ* M') j ≤ (p ᵥ* M) j) (j₀ : ι) (hj₀ : (p ᵥ* M') j₀ < (p ᵥ* M) j₀) :
    r < r' := by
  have hle := okishio hM hM' hE hE' hcost
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  subst heq
  have h1 := hE.one_add_pos hM
  -- `s = max p'/p`, attained on `S`
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun i => p' i / p i) Finset.univ_nonempty
  set s := p' k / p k with hs_def
  have hs : 0 < s := div_pos (hE'.1 k) (hE.1 k)
  have hps : ∀ i, p' i ≤ s * p i := fun i => by
    have := hk i (Finset.mem_univ _); rwa [div_le_iff₀ (hE.1 i)] at this
  set S := Finset.univ.filter (fun i => p' i = s * p i) with hS
  have hkS : k ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, hs_def]
    field_simp [(hE.1 k).ne']
  -- on `S` every inequality in the chain is an equality
  have chain : ∀ i ∈ S, (p' ᵥ* M') i = s * (p ᵥ* M') i ∧ (p ᵥ* M') i = (p ᵥ* M) i := by
    intro i hi
    have hi' : p' i = s * p i := by simpa [hS] using hi
    have a1 : (p' ᵥ* M') i ≤ s * (p ᵥ* M') i := by
      rw [← vecMul_const_mul]; exact vecMul_mono hM' hps i
    have a2 := hcost i
    have a3 := hE'.2 i
    have a4 := hE.2 i
    have b1 : (1 + r) * (p' ᵥ* M') i ≤ (1 + r) * (s * (p ᵥ* M') i) :=
      mul_le_mul_of_nonneg_left a1 h1.le
    have b2 : (1 + r) * s * (p ᵥ* M') i ≤ (1 + r) * s * (p ᵥ* M) i :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    have c1 : (1 + r) * (p' ᵥ* M') i = (1 + r) * (s * (p ᵥ* M') i) := by nlinarith
    have c2 : (1 + r) * s * (p ᵥ* M') i = (1 + r) * s * (p ᵥ* M) i := by nlinarith
    refine ⟨mul_left_cancel₀ h1.ne' c1, mul_left_cancel₀ (by positivity) c2⟩
  -- `S` is closed under taking inputs
  have closed : ∀ i ∈ S, ∀ m, 0 < M' m i → m ∈ S := by
    intro i hi m hm
    have e := (chain i hi).1
    have hterms : ∀ x ∈ Finset.univ, 0 ≤ (s * p x - p' x) * M' x i := fun x _ =>
      mul_nonneg (by linarith [hps x]) (hM' x i)
    have hsum : ∑ x, (s * p x - p' x) * M' x i = 0 := by
      have : ∑ x, (s * p x - p' x) * M' x i = s * (p ᵥ* M') i - (p' ᵥ* M') i := by
        simp only [vecMul_apply', Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [this, e]; ring
    have := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum m (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h0 | h0
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]; linarith
    · exact absurd h0 hm.ne'
  have hSuniv : S = Finset.univ := by
    by_contra hne
    obtain ⟨i, hi, m, hm, hpos⟩ := hirr S ⟨k, hkS⟩ hne
    exact hm (closed i hi m hpos)
  have := (chain j₀ (hSuniv ▸ Finset.mem_univ j₀)).2
  linarith

/-- **Okishio's theorem (quantitative form).**  The new equilibrium rate lies between the least
and the greatest of the rates of profit the new techniques would earn at the *old* prices.  This
allows the real wage to change along with the technique (both changes are inside `M'`). -/
theorem okishio_bracket {M M' : Matrix ι ι ℝ} (hM' : Nonneg M') {p p' : ι → ℝ} {r r' : ℝ}
    (hE : IsEquilibrium M p r) (hE' : IsEquilibrium M' p' r') {ρlo ρhi : ℝ} (hρ : 0 < 1 + ρhi)
    (hlo : ∀ j, (1 + ρlo) * (p ᵥ* M') j ≤ p j) (hhi : ∀ j, p j ≤ (1 + ρhi) * (p ᵥ* M') j) :
    ρlo ≤ r' ∧ r' ≤ ρhi :=
  hE'.rate_bracket hM' hE.1 hρ hlo hhi

end Okishio

/-! ## The equilibrium form of the Fundamental Marxian Theorem -/

section FMTEquilibrium

variable [Nonempty ι]

/-- **Fundamental Marxian Theorem (equilibrium form).**  At any uniform-rate equilibrium of the
augmented economy, the rate of profit is strictly positive iff surplus labour is strictly positive,
`Λ b < 1`.  As elsewhere, the equilibrium is a hypothesis. -/
theorem fmt_equilibrium {A : Matrix ι ι ℝ} {b l : ι → ℝ} (hA : Nonneg A) (hP : Productive A)
    (hb : ∀ i, 0 ≤ b i) (hl : ∀ i, 0 ≤ l i) {p : ι → ℝ} {r : ℝ}
    (hE : IsEquilibrium (augmented A b l) p r) :
    0 < r ↔ labourValue A l ⬝ᵥ b < 1 := by
  have hM := augmented_nonneg hA hb hl
  rw [← fmt_price hA hP hb hl]
  constructor
  · intro hr
    refine ⟨p, hE.1, fun j => ?_⟩
    have h1 := hE.2 j
    have h2 := hE.1 j
    have h3 := vecMul_nonneg hM (fun i => (hE.1 i).le) j
    nlinarith
  · rintro ⟨q, hq, hqM⟩
    obtain ⟨ε, hε, hεs⟩ := exists_pos_mul_lt (fun j => (q ᵥ* augmented A b l) j)
      (fun j => q j - (q ᵥ* augmented A b l) j) (fun j => sub_pos.mpr (hqM j))
    have := hE.le_rate hM hq (ρ := ε) fun j => by have := hεs j; linarith
    linarith

end FMTEquilibrium

/-! ## Values, prices and the rate of profit -/

section Sandwich

variable [Nonempty ι] {A : Matrix ι ι ℝ} {l b : ι → ℝ}

/-- Constant capital per unit of commodity `j` (in labour values). -/
noncomputable def constCap (A : Matrix ι ι ℝ) (l : ι → ℝ) (j : ι) : ℝ :=
  (labourValue A l ᵥ* A) j

/-- Variable capital per unit of commodity `j`: value of the wage goods paid for its labour. -/
noncomputable def varCap (A : Matrix ι ι ℝ) (b l : ι → ℝ) (j : ι) : ℝ :=
  (labourValue A l ⬝ᵥ b) * l j

/-- Surplus value per unit of commodity `j`. -/
noncomputable def surplusValue (A : Matrix ι ι ℝ) (b l : ι → ℝ) (j : ι) : ℝ :=
  (1 - labourValue A l ⬝ᵥ b) * l j

/-- Marx's value decomposition `Λ_j = c_j + v_j + s_j`. -/
theorem value_decomposition (hA : Nonneg A) (hP : Productive A) (j : ι) :
    labourValue A l j = constCap A l j + varCap A b l j + surplusValue A b l j := by
  have h := congrFun (labourValue_eq hA hP l) j
  rw [Pi.add_apply] at h
  simp only [constCap, varCap, surplusValue]
  rw [h]; ring

/-- Cost of production in values equals `Λ M`: `c_j + v_j = (Λ (A + b l))_j`. -/
lemma cost_eq_vecMul_augmented (j : ι) :
    constCap A l j + varCap A b l j = (labourValue A l ᵥ* augmented A b l) j := by
  rw [augmented_vecMul]; rfl

/-- **Value–price sandwich.**  If every sector's value rate of profit `s_j / (c_j + v_j)` lies
in `[ρlo, ρhi]` (stated multiplicatively, so no division is needed), then the equilibrium price
rate of profit lies in `[ρlo, ρhi]` as well.  Requires strictly positive direct labour so that
labour values are strictly positive. -/
theorem value_price_sandwich (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 < l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r)
    {ρlo ρhi : ℝ} (hρ : 0 < 1 + ρhi)
    (hlo : ∀ j, ρlo * (constCap A l j + varCap A b l j) ≤ surplusValue A b l j)
    (hhi : ∀ j, surplusValue A b l j ≤ ρhi * (constCap A l j + varCap A b l j)) :
    ρlo ≤ r ∧ r ≤ ρhi := by
  have hl0 : ∀ i, 0 ≤ l i := fun i => (hl i).le
  have hM := augmented_nonneg hA hb hl0
  have hΛ : ∀ i, 0 < labourValue A l i := fun i =>
    lt_of_lt_of_le (hl i) (le_labourValue hA hP hl0 i)
  have hdec := fun j => value_decomposition (b := b) (l := l) hA hP j
  refine ⟨hE.le_rate hM hΛ fun j => ?_, hE.rate_le hM hΛ hρ fun j => ?_⟩
  · rw [← cost_eq_vecMul_augmented, hdec j]; linarith [hlo j]
  · rw [← cost_eq_vecMul_augmented, hdec j]; linarith [hhi j]

/-- **Equal value compositions.**  If every sector has the same value rate of profit `ρ`
(e.g. equal organic compositions of capital with a uniform rate of exploitation), then the
equilibrium price rate of profit equals Marx's value rate of profit `ρ`. -/
theorem price_rate_eq_value_rate (hA : Nonneg A) (hP : Productive A) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, 0 < l i) {p : ι → ℝ} {r : ℝ} (hE : IsEquilibrium (augmented A b l) p r)
    {ρ : ℝ} (hρ : 0 < 1 + ρ)
    (heq : ∀ j, surplusValue A b l j = ρ * (constCap A l j + varCap A b l j)) : r = ρ := by
  obtain ⟨h1, h2⟩ := value_price_sandwich hA hP hb hl hE hρ (fun j => (heq j).ge)
    (fun j => (heq j).le)
  linarith

end Sandwich

end Grundrisse
