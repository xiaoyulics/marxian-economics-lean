import Grundrisse.Goodwin
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Goodwin's growth cycle: existence, uniqueness, periodicity

`Grundrisse.Goodwin` proves its theorems about a *given* global solution of Goodwin's system

  `u' = u (-a + b v)`,  `v' = v (c - d u)`,

and constructs none except the constant ones.  This file constructs the solutions, so those
theorems become unconditional, and then goes on to show that the orbits are closed.

## Main results

General facts about an autonomous field `G : E → E` on a Banach space `E`:

* `exists_forall_hasDerivAt_of_lipschitzWith`: if `G` is bounded and globally Lipschitz, then
  `γ' = G γ` has a solution through every point, defined for all real times.
* `eq_of_forall_hasDerivAt_of_locallyLipschitz`: if `G` is locally Lipschitz, two solutions
  defined for all real times that agree at one time agree everywhere.

Goodwin's system (with `a, b, c, d > 0` wherever needed):

* `exists_isSolution` (**G1**): a global solution through every point of the open quadrant.
* `exists_isSolution_of_nonneg`, `exists_isSolution_at`, `existsUnique_isSolution`: global
  solutions through every point of the closed quadrant, from any initial time, and
  well-posedness.
* `IsSolution.eq_of_eq` (**G3**): uniqueness, for arbitrary coefficients and initial points.
* `goodwin_cycle` (**G2**): the theorems of `Grundrisse.Goodwin`, unconditionally: through every
  point of the open quadrant other than the equilibrium `(c / d, a / b)` there is a global
  solution that stays positive, conserves `H`, is bounded and bounded away from the axes, stays
  out of a neighbourhood of the equilibrium, and converges to no point.
* `IsSolution.not_eventuallyMonotone_u`, `IsSolution.not_eventuallyMonotone_v`,
  `IsSolution.frequently_crosses`: the wage share and the employment rate are not monotone on
  any half-line `[T, ∞)`, and each is below and above its equilibrium value at arbitrarily late
  times.
* `IsSolution.exists_periodic`, `goodwin_cycle_periodic`: every solution starting in the open
  quadrant off the equilibrium is periodic with a positive period, so the orbits are closed
  curves around the equilibrium.
* `IsSolution.integral_u`, `IsSolution.integral_v`, `goodwin_cycle_average`,
  `Params.goodwin_cycle`: over one period the average wage share is `c / d = 1 - σ (α + β)` and
  the average employment rate is `a / b = (α + γ) / ρ`, the equilibrium values.
* `flow`, `IsSolution.flow_eq`, `isSolution_flow`, `flow_flow`, `H_flow`, `flow_periodic`: the
  Goodwin flow on the closed quadrant, its group law `φ_t ∘ φ_s = φ_{t + s}`, conservation of
  `H`, and closed orbits.

## Method

*Existence.*  Fix `H₀ = H(u₀, v₀)`.  The sublevel set `{H ≤ H₀ + 1}` lies in a box `B` away from
the axes (`sublevel_subset_box`).  The Goodwin field composed with the coordinatewise projection
onto `B` (`clampBox`) is bounded and globally Lipschitz, so Mathlib's Picard–Lindelöf theorem
gives solutions on every `[-n, n]`; Grönwall uniqueness lets them be glued into a solution on
`ℝ`.  The set of times at which this solution lies in `{H ≤ H₀}` is closed, nonempty and open
(near such a time the solution is inside `{H < H₀ + 1} ⊆ B`, where the projection does nothing,
so `H` is conserved there), hence it is all of `ℝ`, and the solution solves the true system.

*Periodicity.*  The wage share equals `c / d` at arbitrarily late times (oscillation plus the
intermediate value theorem).  On the line `u = c / d` the level set `{H = H₀}` has exactly one
point on each side of the equilibrium, so among three such times two give the same state, and a
return to a state forces periodicity by uniqueness.

*Mathlib ODE API used.*  `IsPicardLindelof.of_time_independent` and
`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` (existence), and
`ODE_solution_unique_of_mem_Icc`, `ODE_solution_unique_of_mem_Ioo` (uniqueness, via Grönwall).

## References

* R. M. Goodwin, "A growth cycle", in C. H. Feinstein (ed.), *Socialism, Capitalism and
  Economic Growth*, Cambridge University Press, 1967.
* V. Volterra, "Variazioni e fluttuazioni del numero d'individui in specie animali conviventi",
  1926 (periodicity of the predator–prey cycle and the law of averages).
-/

open Real Set Filter Topology Metric
open scoped NNReal

namespace Grundrisse.Goodwin

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness on a symmetric closed interval for a globally Lipschitz autonomous field. -/
lemma eqOn_Icc_of_lipschitzWith {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) {T : ℝ}
    {γ₁ γ₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ₁ (G (γ₁ t)) (Icc (-T) T) t)
    (h₂ : ∀ t ∈ Icc (-T) T, HasDerivWithinAt γ₂ (G (γ₂ t)) (Icc (-T) T) t)
    (h0 : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Icc (-T) T) := by
  rcases le_or_gt T 0 with hT | hT
  · intro t ht
    have : t = 0 := by linarith [ht.1, ht.2]
    rw [this, h0]
  · have h0mem : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, hT⟩
    exact ODE_solution_unique_of_mem_Icc (v := fun _ => G) (s := fun _ => univ)
      (fun _ _ => hG.lipschitzOnWith) h0mem
      (fun t ht => (h₁ t ht).continuousWithinAt)
      (fun t ht => (h₁ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial)
      (fun t ht => (h₂ t ht).continuousWithinAt)
      (fun t ht => (h₂ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ => trivial) h0

/-- **Uniqueness of global solutions for locally Lipschitz autonomous fields.**  Two solutions of
`γ' = G γ` defined on all of `ℝ` that agree at one time agree everywhere, if `G` is locally
Lipschitz.  (On a bounded time interval both curves stay in a compact set, on which `G` is
Lipschitz; then Grönwall uniqueness `ODE_solution_unique_of_mem_Ioo` applies.) -/
theorem eq_of_forall_hasDerivAt_of_locallyLipschitz {G : E → E} (hG : LocallyLipschitz G)
    {γ₁ γ₂ : ℝ → E} (h₁ : ∀ t, HasDerivAt γ₁ (G (γ₁ t)) t) (h₂ : ∀ t, HasDerivAt γ₂ (G (γ₂ t)) t)
    {t₀ : ℝ} (h0 : γ₁ t₀ = γ₂ t₀) : γ₁ = γ₂ := by
  funext t
  set A := min t t₀ - 1
  set B := max t t₀ + 1
  have hc₁ : Continuous γ₁ := continuous_iff_continuousAt.2 fun s => (h₁ s).continuousAt
  have hc₂ : Continuous γ₂ := continuous_iff_continuousAt.2 fun s => (h₂ s).continuousAt
  set S := γ₁ '' Icc A B ∪ γ₂ '' Icc A B
  have hS : IsCompact S :=
    (isCompact_Icc.image hc₁).union (isCompact_Icc.image hc₂)
  obtain ⟨K, hK⟩ := hG.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  have ht₀ : t₀ ∈ Ioo A B := ⟨by simp only [A]; linarith [min_le_right t t₀],
    by simp only [B]; linarith [le_max_right t t₀]⟩
  have ht : t ∈ Ioo A B := ⟨by simp only [A]; linarith [min_le_left t t₀],
    by simp only [B]; linarith [le_max_left t t₀]⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => G) (s := fun _ => S) (fun _ _ => hK) ht₀
    (fun s hs => ⟨h₁ s, Or.inl ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩)
    (fun s hs => ⟨h₂ s, Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩⟩) h0 ht

variable [CompleteSpace E]

/-- **Global existence for bounded, globally Lipschitz autonomous fields.**  If `G : E → E` is
globally Lipschitz and bounded on a Banach space `E`, then for every `x₀ : E` the equation
`γ' = G γ` has a solution `γ : ℝ → E` defined for all real times with `γ 0 = x₀`.

Proof: Picard–Lindelöf (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) gives a
solution on `[-n, n]` for every `n : ℕ`, because the bound on `G` lets one take a ball of radius
`L n`; Grönwall uniqueness (`ODE_solution_unique_of_mem_Icc`) makes these solutions agree on their
common domain, and they glue to a global solution. -/
theorem exists_forall_hasDerivAt_of_lipschitzWith {G : E → E} {K L : ℝ≥0}
    (hG : LipschitzWith K G) (hGL : ∀ x, ‖G x‖ ≤ L) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (G (γ t)) t := by
  have hloc : ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-(n : ℝ)) n, HasDerivWithinAt γ (G (γ t)) (Icc (-(n : ℝ)) n) t := by
    intro n
    have h0 : (0 : ℝ) ∈ Icc (-(n : ℝ)) n := ⟨by simp, by simp⟩
    have hPL : IsPicardLindelof (fun _ => G) (tmin := -(n : ℝ)) (tmax := n) ⟨0, h0⟩ x₀
        (L * n) 0 L K :=
      IsPicardLindelof.of_time_independent (fun x _ => hGL x) hG.lipschitzOnWith (by simp)
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using hloc
  -- any two of the local solutions agree on the smaller interval
  have hagree : ∀ m n : ℕ, ∀ t : ℝ, |t| ≤ m → |t| ≤ n → α m t = α n t := by
    have key : ∀ m n : ℕ, m ≤ n → ∀ t : ℝ, |t| ≤ m → α m t = α n t := by
      intro m n hmn t ht
      have hsub : Icc (-(m : ℝ)) m ⊆ Icc (-(n : ℝ)) n := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        exact Icc_subset_Icc (by linarith) this
      refine eqOn_Icc_of_lipschitzWith hG (hα m)
        (fun s hs => (hα n s (hsub hs)).mono hsub) ((hα0 m).trans (hα0 n).symm) ?_
      exact abs_le.1 ht
    intro m n t hm hn
    rcases le_total m n with h | h
    · exact key m n h t hm
    · exact (key n m h t hn).symm
  set N : ℝ → ℕ := fun t => ⌈|t|⌉₊ + 1 with hN
  have hNt : ∀ t, |t| < N t := fun t => by
    simp only [hN, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil |t|]
  refine ⟨fun t => α (N t) t, ?_, fun t => ?_⟩
  · simp only
    exact hα0 _
  · have hEq : (fun s => α (N s) s) =ᶠ[𝓝 t] α (N t) := by
      have hmem : Ioo (-(N t : ℝ)) (N t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith [neg_abs_le t, hNt t])
        (by linarith [le_abs_self t, hNt t])
      filter_upwards [hmem] with s hs
      exact hagree _ _ s (hNt s).le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
    have hd := (hα (N t) t ⟨by linarith [neg_abs_le t, hNt t], by linarith [le_abs_self t, hNt t]⟩
      ).hasDerivAt (Icc_mem_nhds (by linarith [neg_abs_le t, hNt t])
        (by linarith [le_abs_self t, hNt t]))
    exact hd.congr_of_eventuallyEq hEq

end Global

/-! ## The Goodwin vector field -/

/-- The Goodwin (Lotka–Volterra) vector field `(u, v) ↦ (u (-a + b v), v (c - d u))` on `ℝ × ℝ`. -/
def vectorField (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (-a + b * p.2), p.2 * (c - d * p.1))

/-- The Goodwin vector field is polynomial, hence `C¹`. -/
theorem contDiff_vectorField (a b c d : ℝ) : ContDiff ℝ 1 (vectorField a b c d) := by
  unfold vectorField
  fun_prop

/-- The Goodwin vector field is locally Lipschitz. -/
theorem locallyLipschitz_vectorField (a b c d : ℝ) : LocallyLipschitz (vectorField a b c d) :=
  (contDiff_vectorField a b c d).locallyLipschitz

/-- The projection of the plane onto the box `[u₁, u₂] × [v₁, v₂]`, coordinatewise. -/
def clampBox (u₁ u₂ v₁ v₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max u₁ (min u₂ p.1), max v₁ (min v₂ p.2))

/-- The projection onto the box fixes the points of the box. -/
theorem clampBox_of_mem {u₁ u₂ v₁ v₂ : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂) :
    clampBox u₁ u₂ v₁ v₂ p = p := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  simp [clampBox, min_eq_right h2, max_eq_right h1, min_eq_right h4, max_eq_right h3]

/-- The projection onto a nonempty box lands in the box. -/
theorem clampBox_mem {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (p : ℝ × ℝ) :
    clampBox u₁ u₂ v₁ v₂ p ∈ Icc u₁ u₂ ×ˢ Icc v₁ v₂ :=
  ⟨⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hv (min_le_left _ _)⟩⟩

/-- The projection onto the box is `1`-Lipschitz (for the sup norm on `ℝ × ℝ`). -/
theorem lipschitzWith_clampBox (u₁ u₂ v₁ v₂ : ℝ) : LipschitzWith 1 (clampBox u₁ u₂ v₁ v₂) := by
  have h1 : LipschitzWith 1 fun p : ℝ × ℝ => max u₁ (min u₂ p.1) :=
    (LipschitzWith.prod_fst.const_min u₂).const_max u₁
  have h2 : LipschitzWith 1 fun p : ℝ × ℝ => max v₁ (min v₂ p.2) :=
    (LipschitzWith.prod_snd.const_min v₂).const_max v₁
  have h := h1.prodMk h2
  rw [max_self] at h
  exact h

variable {a b c d : ℝ} {u v : ℝ → ℝ}

/-- A curve in the plane whose velocity is `vectorField a b c d` at time `t` gives the Goodwin
equations at `t` for its two coordinates. -/
theorem hasDerivAt_coords_of_vectorField {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt γ (vectorField a b c d (γ t)) t) :
    HasDerivAt (fun s => (γ s).1) ((γ t).1 * (-a + b * (γ t).2)) t ∧
      HasDerivAt (fun s => (γ s).2) ((γ t).2 * (c - d * (γ t).1)) t := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t h
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := γ t)).comp_hasDerivAt t h
  exact ⟨h1, h2⟩

/-- The pair `(u, v)` of a solution solves `γ' = vectorField a b c d γ` as a curve in the plane. -/
theorem IsSolution.hasDerivAt_pair (h : IsSolution a b c d u v) (t : ℝ) :
    HasDerivAt (fun s => (u s, v s)) (vectorField a b c d (u t, v t)) t :=
  (h.hasDerivAt_u t).prodMk (h.hasDerivAt_v t)

/-! ## Global existence -/

/-- **Global existence for Goodwin's growth cycle (G1).**  For `a, b, c, d > 0` and every initial
point `(u₀, v₀)` in the open quadrant there is a solution `(u, v)` of
`u' = u (-a + b v)`, `v' = v (c - d u)` defined for *all* real times with `u 0 = u₀`,
`v 0 = v₀`.

Proof.  Let `H₀ = H(u₀, v₀)`.  The sublevel set `{H ≤ H₀ + 1}` lies in a box
`B = [u₁, u₂] × [v₁, v₂]` away from the axes (`sublevel_subset_box`).  Composing the vector field
with the projection onto `B` gives a bounded, globally Lipschitz field that agrees with the
Goodwin field on `B`; it has a global solution
(`exists_forall_hasDerivAt_of_lipschitzWith`).  The set of times at which this solution lies in
`{H ≤ H₀}` is closed, nonempty, and open: near such a time the solution is in the open set
`{H < H₀ + 1} ⊆ B`, where it solves the true equations, so `H` is constant there
(`IsSolutionOn.H_eq`).  As `ℝ` is connected, the solution stays in `{H ≤ H₀} ⊆ B` forever, so it
solves the true equations at every time. -/
theorem exists_isSolution (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    ∃ u v : ℝ → ℝ, IsSolution a b c d u v ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  set H₀ := H a b c d u₀ v₀ with hH₀
  obtain ⟨u₁, u₂, v₁, v₂, hu₁, hv₁, hsub⟩ := sublevel_subset_box ha hb hc hd (H₀ + 1)
  set B : Set (ℝ × ℝ) := Icc u₁ u₂ ×ˢ Icc v₁ v₂ with hB
  have hp₀ : (u₀, v₀) ∈ B := hsub ⟨hu₀, hv₀, by simp only [hH₀]; linarith⟩
  have hu₁₂ : u₁ ≤ u₂ := hp₀.1.1.trans hp₀.1.2
  have hv₁₂ : v₁ ≤ v₂ := hp₀.2.1.trans hp₀.2.2
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ :=
    (locallyLipschitz_vectorField a b c d).locallyLipschitzOn.exists_lipschitzOnWith_of_compact hBc
  obtain ⟨C, hC⟩ :=
    hBc.exists_bound_of_continuousOn (contDiff_vectorField a b c d).continuous.continuousOn
  set G : ℝ × ℝ → ℝ × ℝ := vectorField a b c d ∘ clampBox u₁ u₂ v₁ v₂ with hG
  have hGlip : LipschitzWith (K * 1) G :=
    lipschitzOnWith_univ.1 (hK.comp (lipschitzWith_clampBox u₁ u₂ v₁ v₂).lipschitzOnWith
      (fun p _ => clampBox_mem hu₁₂ hv₁₂ p))
  have hGb : ∀ p, ‖G p‖ ≤ C.toNNReal := fun p =>
    (hC _ (clampBox_mem hu₁₂ hv₁₂ p)).trans (Real.le_coe_toNNReal C)
  obtain ⟨γ, hγ0, hγ⟩ := exists_forall_hasDerivAt_of_lipschitzWith hGlip hGb (u₀, v₀)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  -- in the box, the modified field is the true field
  have hderiv : ∀ t, γ t ∈ B → HasDerivAt γ (vectorField a b c d (γ t)) t := fun t ht => by
    have := hγ t
    rwa [hG, Function.comp_apply, clampBox_of_mem ht] at this
  set W : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ H a b c d p.1 p.2 < H₀ + 1} with hW
  have hWB : W ⊆ B := fun p hp => hsub ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hWn : ∀ p ∈ W, W ∈ 𝓝 p := by
    intro p hp
    have h1 : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 p :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp.1)
    have h2 : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 p :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp.2.1)
    have h3 : {q : ℝ × ℝ | H a b c d q.1 q.2 < H₀ + 1} ∈ 𝓝 p :=
      (continuousAt_H (a := a) (b := b) (c := c) (d := d) hp.1.ne' hp.2.1.ne').preimage_mem_nhds
        (Iio_mem_nhds hp.2.2)
    filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, hq3⟩
  set S : Set ℝ := {t | γ t ∈ sublevel a b c d H₀} with hS
  have hS_closed : IsClosed S := (isCompact_sublevel ha hb hc hd H₀).isClosed.preimage hγc
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hWt : γ t ∈ W := ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hγc.continuousAt.preimage_mem_nhds (hWn _ hWt))
    have hsol : IsSolutionOn a b c d (fun s => (γ s).1) (fun s => (γ s).2) (ball t ε) :=
      ⟨fun s hs => (hasDerivAt_coords_of_vectorField (hderiv s (hWB (hball hs)))).1,
        fun s hs => (hasDerivAt_coords_of_vectorField (hderiv s (hWB (hball hs)))).2⟩
    refine Filter.mem_of_superset (ball_mem_nhds t hε) (fun s hs => ?_)
    have hWs : γ s ∈ W := hball hs
    have hHs := hsol.H_eq isOpen_ball (convex_ball t ε).isPreconnected (mem_ball_self hε) hs
      ht.1 ht.2.1
    exact ⟨hWs.1, hWs.2.1, hHs ▸ ht.2.2⟩
  have hS_univ : S = univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, by
      show γ 0 ∈ sublevel a b c d H₀
      rw [hγ0]
      exact ⟨hu₀, hv₀, le_rfl⟩⟩
  have hγB : ∀ t, γ t ∈ B := fun t => by
    have ht : γ t ∈ sublevel a b c d H₀ := (hS_univ ▸ mem_univ t : t ∈ S)
    exact hsub ⟨ht.1, ht.2.1, by linarith [ht.2.2]⟩
  refine ⟨fun t => (γ t).1, fun t => (γ t).2,
    ⟨fun t => (hasDerivAt_coords_of_vectorField (hderiv t (hγB t))).1,
      fun t => (hasDerivAt_coords_of_vectorField (hderiv t (hγB t))).2⟩, ?_, ?_⟩
  · simp [hγ0]
  · simp [hγ0]

/-! ## Uniqueness, time shifts, and the axes -/

/-- **Uniqueness (G3).**  Two global solutions of Goodwin's system that agree at one time agree
at all times.  No sign condition on `a, b, c, d` or on the initial point is needed: the vector
field is polynomial, hence locally Lipschitz, and a global solution is bounded on every bounded
time interval. -/
theorem IsSolution.eq_of_eq {u' v' : ℝ → ℝ} (h₁ : IsSolution a b c d u v)
    (h₂ : IsSolution a b c d u' v') {t₀ : ℝ} (hu : u t₀ = u' t₀) (hv : v t₀ = v' t₀) :
    u = u' ∧ v = v' := by
  have h := eq_of_forall_hasDerivAt_of_locallyLipschitz (locallyLipschitz_vectorField a b c d)
    h₁.hasDerivAt_pair h₂.hasDerivAt_pair (t₀ := t₀) (by simp [hu, hv])
  exact ⟨funext fun t => congrArg Prod.fst (congrFun h t),
    funext fun t => congrArg Prod.snd (congrFun h t)⟩

/-- Goodwin's system is autonomous: shifting a global solution in time gives a global
solution. -/
theorem IsSolution.comp_add_const (h : IsSolution a b c d u v) (s : ℝ) :
    IsSolution a b c d (fun t => u (t + s)) (fun t => v (t + s)) :=
  ⟨fun t => (h.hasDerivAt_u (t + s)).comp_add_const t s,
    fun t => (h.hasDerivAt_v (t + s)).comp_add_const t s⟩

/-- On the axis `u = 0` (no wage share) employment grows exponentially: `v t = v₀ e^{c t}`. -/
theorem isSolution_axis_v (v₀ : ℝ) :
    IsSolution a b c d (fun _ => 0) (fun t => v₀ * Real.exp (c * t)) := by
  constructor
  · intro t
    simpa using hasDerivAt_const t (0 : ℝ)
  · intro t
    have := ((hasDerivAt_id' t).const_mul c).exp.const_mul v₀
    convert this using 1
    ring

/-- On the axis `v = 0` (no employment) the wage share decays exponentially:
`u t = u₀ e^{-a t}`. -/
theorem isSolution_axis_u (u₀ : ℝ) :
    IsSolution a b c d (fun t => u₀ * Real.exp (-a * t)) (fun _ => 0) := by
  constructor
  · intro t
    have := ((hasDerivAt_id' t).const_mul (-a)).exp.const_mul u₀
    convert this using 1
    ring
  · intro t
    simpa using hasDerivAt_const t (0 : ℝ)

/-- **Global existence on the closed quadrant.**  For `a, b, c, d > 0` and every initial point
with `u₀, v₀ ≥ 0` there is a global solution through it.  On the axes the solutions are the
explicit exponentials `isSolution_axis_v`, `isSolution_axis_u`; inside the quadrant this is
`exists_isSolution`. -/
theorem exists_isSolution_of_nonneg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {u₀ v₀ : ℝ} (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) :
    ∃ u v : ℝ → ℝ, IsSolution a b c d u v ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  rcases hu₀.eq_or_lt with rfl | hu₀
  · exact ⟨_, _, isSolution_axis_v v₀, rfl, by simp⟩
  rcases hv₀.eq_or_lt with rfl | hv₀
  · exact ⟨_, _, isSolution_axis_u u₀, by simp, rfl⟩
  exact exists_isSolution ha hb hc hd hu₀ hv₀

/-- **Global existence from any initial time**: for `a, b, c, d > 0`, `u₀, v₀ ≥ 0` and any
`t₀ : ℝ` there is a global solution with `u t₀ = u₀`, `v t₀ = v₀`. -/
theorem exists_isSolution_at (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {u₀ v₀ : ℝ} (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (t₀ : ℝ) :
    ∃ u v : ℝ → ℝ, IsSolution a b c d u v ∧ u t₀ = u₀ ∧ v t₀ = v₀ := by
  obtain ⟨u, v, h, hu, hv⟩ := exists_isSolution_of_nonneg ha hb hc hd hu₀ hv₀
  exact ⟨fun t => u (t + -t₀), fun t => v (t + -t₀), h.comp_add_const _, by simp [hu],
    by simp [hv]⟩

/-- **Well-posedness of Goodwin's model.**  For `a, b, c, d > 0` and every initial point
`(u₀, v₀)` with `u₀, v₀ ≥ 0` there is exactly one global solution `(u, v)` with
`u 0 = u₀`, `v 0 = v₀`. -/
theorem existsUnique_isSolution (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {u₀ v₀ : ℝ} (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) :
    ∃! p : (ℝ → ℝ) × (ℝ → ℝ), IsSolution a b c d p.1 p.2 ∧ p.1 0 = u₀ ∧ p.2 0 = v₀ := by
  obtain ⟨u, v, h, hu, hv⟩ := exists_isSolution_of_nonneg ha hb hc hd hu₀ hv₀
  refine ⟨(u, v), ⟨h, hu, hv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨h', hu', hv'⟩
  obtain ⟨e1, e2⟩ := h'.eq_of_eq h (t₀ := 0) (hu'.trans hu.symm) (hv'.trans hv.symm)
  exact Prod.ext e1 e2

/-! ## Goodwin's theorem, unconditionally -/

/-- **Goodwin's growth cycle, unconditionally (G2).**  Let `a, b, c, d > 0`.  For every initial
point `(u₀, v₀)` in the open quadrant other than the equilibrium `(c / d, a / b)` there is a
global solution `(u, v)` of Goodwin's system with `u 0 = u₀`, `v 0 = v₀` (unique by
`IsSolution.eq_of_eq`) such that

* wage share and employment rate stay positive;
* the first integral `H` keeps its initial value;
* `u` and `v` are bounded above and bounded away from `0`;
* the orbit stays outside a whole neighbourhood of the equilibrium;
* `(u, v)` converges to no point as `t → ∞`.

This removes the hypothesis "a global solution exists" from `IsSolution.u_pos`,
`IsSolution.H_eq`, `IsSolution.bounded`, `IsSolution.exists_nhds_forall_not_mem` and
`IsSolution.not_tendsto_atTop_nhds` (Goodwin 1967). -/
theorem goodwin_cycle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hne : (u₀, v₀) ≠ (c / d, a / b)) :
    ∃ u v : ℝ → ℝ, IsSolution a b c d u v ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
      (∀ t, 0 < u t ∧ 0 < v t) ∧
      (∀ t, H a b c d (u t) (v t) = H a b c d u₀ v₀) ∧
      (∃ u₁ u₂ v₁ v₂ : ℝ, 0 < u₁ ∧ 0 < v₁ ∧ ∀ t, u t ∈ Icc u₁ u₂ ∧ v t ∈ Icc v₁ v₂) ∧
      (∃ U ∈ 𝓝 (c / d, a / b), ∀ t, (u t, v t) ∉ U) ∧
      (∀ p : ℝ × ℝ, ¬ Tendsto (fun t => (u t, v t)) atTop (𝓝 p)) := by
  obtain ⟨u, v, h, rfl, rfl⟩ := exists_isSolution ha hb hc hd hu₀ hv₀
  exact ⟨u, v, h, rfl, rfl, fun t => ⟨h.u_pos hu₀ t, h.v_pos hv₀ t⟩, h.H_eq hu₀ hv₀,
    h.bounded ha hb hc hd hu₀ hv₀, h.exists_nhds_forall_not_mem ha hb hc hd hu₀ hv₀ hne,
    h.not_tendsto_atTop_nhds ha hb hc hd hu₀ hv₀ hne⟩

/-! ## The cycle keeps turning -/

/-- A real function of time is *eventually monotone* if it is monotone or antitone on some
half-line `[T, ∞)`. -/
def EventuallyMonotone (f : ℝ → ℝ) : Prop :=
  ∃ T, MonotoneOn f (Ici T) ∨ AntitoneOn f (Ici T)

/-- `f` is eventually monotone iff `-f` is (one direction). -/
theorem EventuallyMonotone.neg {f : ℝ → ℝ} (hf : EventuallyMonotone f) :
    EventuallyMonotone fun t => -f t := by
  obtain ⟨T, hT | hT⟩ := hf
  · exact ⟨T, Or.inr fun x hx y hy hxy => neg_le_neg (hT hx hy hxy)⟩
  · exact ⟨T, Or.inl fun x hx y hy hxy => neg_le_neg (hT hx hy hxy)⟩

/-- A bounded, eventually monotone function of time converges as `t → ∞`. -/
theorem EventuallyMonotone.exists_tendsto {f : ℝ → ℝ} (hf : EventuallyMonotone f) {m M : ℝ}
    (hb : ∀ t, f t ∈ Icc m M) : ∃ L, Tendsto f atTop (𝓝 L) := by
  obtain ⟨T, hT⟩ := hf
  have hev : (fun s => f (max s T)) =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop T] with s hs
    rw [max_eq_left hs]
  rcases hT with hT | hT
  · have hg : Monotone fun s => f (max s T) := fun s s' hss' =>
      hT (le_max_right s T) (le_max_right s' T) (max_le_max hss' le_rfl)
    have hbdd : BddAbove (range fun s => f (max s T)) :=
      ⟨M, by rintro _ ⟨s, rfl⟩; exact (hb _).2⟩
    exact ⟨_, (tendsto_atTop_ciSup hg hbdd).congr' hev⟩
  · have hg : Antitone fun s => f (max s T) := fun s s' hss' =>
      hT (le_max_right s T) (le_max_right s' T) (max_le_max hss' le_rfl)
    have hbdd : BddBelow (range fun s => f (max s T)) :=
      ⟨m, by rintro _ ⟨s, rfl⟩; exact (hb _).1⟩
    exact ⟨_, (tendsto_atTop_ciInf hg hbdd).congr' hev⟩

/-- A differentiable function whose derivative is eventually of one sign is eventually
monotone. -/
theorem eventuallyMonotone_of_hasDerivAt {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    {T : ℝ} (h : (∀ t ∈ Ici T, 0 ≤ g' t) ∨ ∀ t ∈ Ici T, g' t ≤ 0) : EventuallyMonotone g := by
  have hcont : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  rcases h with h | h
  · exact ⟨T, Or.inl (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T) hcont.continuousOn
      (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => h t (interior_subset ht)))⟩
  · exact ⟨T, Or.inr (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) hcont.continuousOn
      (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => h t (interior_subset ht)))⟩

/-- **Threshold lemma.**  Suppose `g' ≥ 0` whenever `f ≤ θ` and `g' ≤ 0` whenever `f ≥ θ`.  If
`f` is eventually monotone, so is `g`: once `f` is monotone it crosses `θ` at most once, after
which the sign of `g'` is fixed. -/
theorem EventuallyMonotone.of_threshold {f g g' : ℝ → ℝ} (hf : EventuallyMonotone f)
    (hg : ∀ t, HasDerivAt g (g' t) t) {θ : ℝ} (h₁ : ∀ t, f t ≤ θ → 0 ≤ g' t)
    (h₂ : ∀ t, θ ≤ f t → g' t ≤ 0) : EventuallyMonotone g := by
  obtain ⟨T, hT | hT⟩ := hf
  · by_cases hall : ∀ t ∈ Ici T, f t ≤ θ
    · exact eventuallyMonotone_of_hasDerivAt hg (Or.inl fun t ht => h₁ t (hall t ht))
    · push Not at hall
      obtain ⟨T', hT', hθ⟩ := hall
      refine eventuallyMonotone_of_hasDerivAt hg (T := T') (Or.inr fun t ht => h₂ t ?_)
      exact hθ.le.trans (hT hT' (le_trans (mem_Ici.1 hT') ht) ht)
  · by_cases hall : ∀ t ∈ Ici T, θ ≤ f t
    · exact eventuallyMonotone_of_hasDerivAt hg (Or.inr fun t ht => h₂ t (hall t ht))
    · push Not at hall
      obtain ⟨T', hT', hθ⟩ := hall
      refine eventuallyMonotone_of_hasDerivAt hg (T := T') (Or.inl fun t ht => h₁ t ?_)
      exact (hT hT' (le_trans (mem_Ici.1 hT') ht) ht).trans hθ.le

/-- If `0 < y` and `x ≤ c / d` then `y (c - d x) ≥ 0`: left of `u = c / d`, employment rises. -/
lemma v_deriv_nonneg (hd : 0 < d) {x y : ℝ} (hy : 0 < y) (hx : x ≤ c / d) :
    0 ≤ y * (c - d * x) := by
  have := (le_div_iff₀ hd).1 hx
  exact mul_nonneg hy.le (by linarith)

/-- If `0 < y` and `x ≥ c / d` then `y (c - d x) ≤ 0`: right of `u = c / d`, employment falls. -/
lemma v_deriv_nonpos (hd : 0 < d) {x y : ℝ} (hy : 0 < y) (hx : c / d ≤ x) :
    y * (c - d * x) ≤ 0 := by
  have := (div_le_iff₀ hd).1 hx
  exact mul_nonpos_of_nonneg_of_nonpos hy.le (by linarith)

/-- If `0 < x` and `y ≥ a / b` then `x (-a + b y) ≥ 0`: above `v = a / b`, the wage share rises. -/
lemma u_deriv_nonneg (hb : 0 < b) {x y : ℝ} (hx : 0 < x) (hy : a / b ≤ y) :
    0 ≤ x * (-a + b * y) := by
  have := (div_le_iff₀ hb).1 hy
  exact mul_nonneg hx.le (by linarith)

/-- If `0 < x` and `y ≤ a / b` then `x (-a + b y) ≤ 0`: below `v = a / b`, the wage share falls. -/
lemma u_deriv_nonpos (hb : 0 < b) {x y : ℝ} (hx : 0 < x) (hy : y ≤ a / b) :
    x * (-a + b * y) ≤ 0 := by
  have := (le_div_iff₀ hb).1 hy
  exact mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)

section Oscillation

variable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
include ha hb hc hd

variable (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
  (hne : (u 0, v 0) ≠ (c / d, a / b))
include h hu0 hv0 hne

/-- **The wage share never settles into monotone behaviour**: along a solution starting in the
open quadrant off the equilibrium (`a, b, c, d > 0`), `u` is not monotone on any half-line
`[T, ∞)`.  Otherwise `v` would be eventually monotone too (the sign of `v'` is that of
`c / d - u`, and a monotone `u` crosses `c / d` at most once), both would converge, being
bounded, and this contradicts `IsSolution.not_tendsto_atTop_nhds`. -/
theorem IsSolution.not_eventuallyMonotone_u : ¬ EventuallyMonotone u := by
  intro hu
  have hv : EventuallyMonotone v := hu.of_threshold h.hasDerivAt_v (θ := c / d)
    (fun t ht => v_deriv_nonneg hd (h.v_pos hv0 t) ht)
    (fun t ht => v_deriv_nonpos hd (h.v_pos hv0 t) ht)
  obtain ⟨u₁, u₂, v₁, v₂, -, -, hbd⟩ := h.bounded ha hb hc hd hu0 hv0
  obtain ⟨p, hp⟩ := hu.exists_tendsto fun t => (hbd t).1
  obtain ⟨q, hq⟩ := hv.exists_tendsto fun t => (hbd t).2
  exact h.not_tendsto_atTop_nhds ha hb hc hd hu0 hv0 hne (p, q) (hp.prodMk_nhds hq)

/-- **The employment rate never settles into monotone behaviour**: along a solution starting in
the open quadrant off the equilibrium (`a, b, c, d > 0`), `v` is not monotone on any half-line
`[T, ∞)`. -/
theorem IsSolution.not_eventuallyMonotone_v : ¬ EventuallyMonotone v := by
  intro hv
  apply h.not_eventuallyMonotone_u ha hb hc hd hu0 hv0 hne
  refine hv.neg.of_threshold h.hasDerivAt_u (θ := -(a / b))
    (fun t ht => u_deriv_nonneg hb (h.u_pos hu0 t) (by linarith))
    (fun t ht => u_deriv_nonpos hb (h.u_pos hu0 t) (by linarith))

/-- **The cycle keeps turning.**  Along a solution starting in the open quadrant off the
equilibrium (`a, b, c, d > 0`), the wage share is below its equilibrium value `c / d` at
arbitrarily late times and above it at arbitrarily late times, and likewise the employment rate
with respect to `a / b`.  For instance, if `u ≥ c / d` from some time on, then `v' ≤ 0` from then
on, so `v` would be eventually monotone, contradicting `IsSolution.not_eventuallyMonotone_v`. -/
theorem IsSolution.frequently_crosses :
    (∃ᶠ t in atTop, u t < c / d) ∧ (∃ᶠ t in atTop, c / d < u t) ∧
      (∃ᶠ t in atTop, v t < a / b) ∧ (∃ᶠ t in atTop, a / b < v t) := by
  have hnu := h.not_eventuallyMonotone_u ha hb hc hd hu0 hv0 hne
  have hnv := h.not_eventuallyMonotone_v ha hb hc hd hu0 hv0 hne
  refine ⟨fun hev => ?_, fun hev => ?_, fun hev => ?_, fun hev => ?_⟩ <;>
    obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  · exact hnv (eventuallyMonotone_of_hasDerivAt h.hasDerivAt_v (T := T) (Or.inr fun t ht =>
      v_deriv_nonpos hd (h.v_pos hv0 t) (not_lt.1 (hT t ht))))
  · exact hnv (eventuallyMonotone_of_hasDerivAt h.hasDerivAt_v (T := T) (Or.inl fun t ht =>
      v_deriv_nonneg hd (h.v_pos hv0 t) (not_lt.1 (hT t ht))))
  · exact hnu (eventuallyMonotone_of_hasDerivAt h.hasDerivAt_u (T := T) (Or.inl fun t ht =>
      u_deriv_nonneg hb (h.u_pos hu0 t) (not_lt.1 (hT t ht))))
  · exact hnu (eventuallyMonotone_of_hasDerivAt h.hasDerivAt_u (T := T) (Or.inr fun t ht =>
      u_deriv_nonpos hb (h.u_pos hu0 t) (not_lt.1 (hT t ht))))

end Oscillation

/-! ## Closed orbits: the cycle is periodic -/

/-- **A return makes a solution periodic.**  If a global solution is in the same state at two
times `t₁` and `t₂`, then `u` and `v` are periodic with period `t₂ - t₁` (by uniqueness,
`IsSolution.eq_of_eq`, applied to the time-shifted solution). -/
theorem IsSolution.periodic_of_eq (h : IsSolution a b c d u v) {t₁ t₂ : ℝ}
    (hu : u t₁ = u t₂) (hv : v t₁ = v t₂) :
    Function.Periodic u (t₂ - t₁) ∧ Function.Periodic v (t₂ - t₁) := by
  obtain ⟨e1, e2⟩ := (h.comp_add_const (t₂ - t₁)).eq_of_eq h (t₀ := t₁)
    (by simp [hu]) (by simp [hv])
  exact ⟨fun t => congrFun e1 t, fun t => congrFun e2 t⟩

/-- `y ↦ b y - a log y` is strictly increasing on `[a / b, ∞)`. -/
lemma phi_lt_of_le_of_lt (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : a / b ≤ x) (hxy : x < y) :
    b * x - a * Real.log x < b * y - a * Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos ha hb) hx
  have hy0 : 0 < y := hx0.trans hxy
  have hax : a ≤ x * b := (div_le_iff₀ hb).1 hx
  have hlog : Real.log y - Real.log x < y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    refine Real.log_lt_sub_one_of_pos (div_pos hy0 hx0) ?_
    rw [Ne, div_eq_one_iff_eq hx0.ne']
    exact hxy.ne'
  have h1 : a * (Real.log y - Real.log x) < a * (y / x - 1) := mul_lt_mul_of_pos_left hlog ha
  have h2 : a * (y / x - 1) ≤ b * (y - x) := by
    have : a * (y / x - 1) = a * (y - x) / x := by field_simp
    rw [this, div_le_iff₀ hx0]
    nlinarith
  linarith

/-- `y ↦ b y - a log y` is strictly decreasing on `(0, a / b]`. -/
lemma phi_lt_of_lt_of_le (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hy : y ≤ a / b) : b * y - a * Real.log y < b * x - a * Real.log x := by
  have hy0 : 0 < y := hx.trans hxy
  have hay : y * b ≤ a := (le_div_iff₀ hb).1 hy
  have hlog : Real.log x - Real.log y < x / y - 1 := by
    rw [← Real.log_div hx.ne' hy0.ne']
    refine Real.log_lt_sub_one_of_pos (div_pos hx hy0) ?_
    rw [Ne, div_eq_one_iff_eq hy0.ne']
    exact hxy.ne
  have h1 : a * (Real.log x - Real.log y) < a * (x / y - 1) := mul_lt_mul_of_pos_left hlog ha
  have h2 : a * (x / y - 1) ≤ b * (x - y) := by
    have : a * (x / y - 1) = a * (x - y) / y := by field_simp
    rw [this, div_le_iff₀ hy0]
    nlinarith
  linarith

/-- On each side of `a / b`, the function `y ↦ b y - a log y` is injective. -/
lemma eq_of_phi_eq (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxa : x ≠ a / b) (hya : y ≠ a / b) (hside : a / b < x ↔ a / b < y)
    (heq : b * x - a * Real.log x = b * y - a * Real.log y) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hs : a / b < x
    · exact (phi_lt_of_le_of_lt ha hb hs.le hlt).ne heq
    · have hy' : y < a / b := lt_of_le_of_ne (not_lt.1 (mt hside.2 hs)) hya
      exact (phi_lt_of_lt_of_le ha hb hx hlt hy'.le).ne' heq
  · by_cases hs : a / b < y
    · exact (phi_lt_of_le_of_lt ha hb hs.le hlt).ne' heq
    · have hx' : x < a / b := lt_of_le_of_ne (not_lt.1 (mt hside.1 hs)) hxa
      exact (phi_lt_of_lt_of_le ha hb hy hlt hx'.le).ne heq

/-- **Goodwin's cycle is periodic.**  For `a, b, c, d > 0`, every global solution starting in the
open quadrant off the equilibrium is periodic: there is `T > 0` with `u (t + T) = u t` and
`v (t + T) = v t` for all `t`.  So every orbit is a closed curve around the equilibrium.

Proof.  By `IsSolution.frequently_crosses` and the intermediate value theorem the wage share
equals `c / d` at arbitrarily late times; take three such times `t₁ < t₂ < t₃`.  At each of them
`v ≠ a / b` (`IsSolution.ne_equilibrium`) and, by conservation of `H`, `b v - a log v` takes the
same value.  Two of the three values of `v` lie on the same side of `a / b`, where
`y ↦ b y - a log y` is injective, so the solution is in the same state at two different times,
and `IsSolution.periodic_of_eq` applies. -/
theorem IsSolution.exists_periodic (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : (u 0, v 0) ≠ (c / d, a / b)) :
    ∃ T > 0, Function.Periodic u T ∧ Function.Periodic v T := by
  have hcont : Continuous u :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_u t).continuousAt
  obtain ⟨hlt, hgt, -, -⟩ := h.frequently_crosses ha hb hc hd hu0 hv0 hne
  have hcross : ∀ T, ∃ t, T < t ∧ u t = c / d := by
    intro T
    obtain ⟨s₁, hs₁, hu₁⟩ := Filter.frequently_atTop.1 hlt (T + 1)
    obtain ⟨s₂, hs₂, hu₂⟩ := Filter.frequently_atTop.1 hgt s₁
    obtain ⟨t, ht, hut⟩ := intermediate_value_Icc hs₂ hcont.continuousOn ⟨hu₁.le, hu₂.le⟩
    exact ⟨t, by linarith [ht.1], hut⟩
  obtain ⟨t₁, -, h₁⟩ := hcross 0
  obtain ⟨t₂, h12, h₂⟩ := hcross t₁
  obtain ⟨t₃, h23, h₃⟩ := hcross t₂
  have hvne : ∀ t, u t = c / d → v t ≠ a / b := fun t hut hvt =>
    h.ne_equilibrium ha hb hc hd hu0 hv0 hne t (by rw [hut, hvt])
  have hphi : ∀ t s, u t = c / d → u s = c / d →
      b * v t - a * Real.log (v t) = b * v s - a * Real.log (v s) := by
    intro t s ht hs
    have e1 := h.H_eq hu0 hv0 t
    have e2 := h.H_eq hu0 hv0 s
    unfold H at e1 e2
    rw [ht] at e1
    rw [hs] at e2
    linarith
  have hret : ∀ t s, t < s → u t = c / d → u s = c / d → (a / b < v t ↔ a / b < v s) →
      ∃ T > 0, Function.Periodic u T ∧ Function.Periodic v T := by
    intro t s hts ht hs hside
    have hv : v t = v s := eq_of_phi_eq ha hb (h.v_pos hv0 t) (h.v_pos hv0 s) (hvne t ht)
      (hvne s hs) hside (hphi t s ht hs)
    exact ⟨s - t, by linarith, h.periodic_of_eq (ht.trans hs.symm) hv⟩
  have hpig : (a / b < v t₁ ↔ a / b < v t₂) ∨ (a / b < v t₁ ↔ a / b < v t₃) ∨
      (a / b < v t₂ ↔ a / b < v t₃) := by tauto
  rcases hpig with h' | h' | h'
  · exact hret t₁ t₂ h12 h₁ h₂ h'
  · exact hret t₁ t₃ (h12.trans h23) h₁ h₃ h'
  · exact hret t₂ t₃ h23 h₂ h₃ h'

/-- **Goodwin's growth cycle is a closed cycle (unconditional).**  Let `a, b, c, d > 0`.  For
every initial point `(u₀, v₀)` in the open quadrant other than the equilibrium `(c / d, a / b)`
the global solution through it (which exists by `exists_isSolution` and is unique by
`IsSolution.eq_of_eq`) is periodic with a positive period, and both the wage share and the
employment rate fall below and rise above their equilibrium values `c / d`, `a / b` at
arbitrarily late times (Goodwin 1967). -/
theorem goodwin_cycle_periodic (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hne : (u₀, v₀) ≠ (c / d, a / b)) :
    ∃ u v : ℝ → ℝ, IsSolution a b c d u v ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
      (∃ T > 0, Function.Periodic u T ∧ Function.Periodic v T) ∧
      (∃ᶠ t in atTop, u t < c / d) ∧ (∃ᶠ t in atTop, c / d < u t) ∧
      (∃ᶠ t in atTop, v t < a / b) ∧ (∃ᶠ t in atTop, a / b < v t) := by
  obtain ⟨u, v, h, rfl, rfl⟩ := exists_isSolution ha hb hc hd hu₀ hv₀
  exact ⟨u, v, h, rfl, rfl, h.exists_periodic ha hb hc hd hu₀ hv₀ hne,
    h.frequently_crosses ha hb hc hd hu₀ hv₀ hne⟩

/-! ## Averages over a cycle -/

/-- **Average wage share.**  If the employment rate of a solution (with `v 0 > 0`, `d ≠ 0`)
returns to its initial value at time `T`, then `∫₀ᵀ u = (c / d) T`: integrate
`(log v)' = c - d u` from `0` to `T`. -/
theorem IsSolution.integral_u (hd : d ≠ 0) (h : IsSolution a b c d u v) (hv0 : 0 < v 0)
    {T : ℝ} (hT : v T = v 0) : ∫ t in (0 : ℝ)..T, u t = c / d * T := by
  have hcu : Continuous u :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_u t).continuousAt
  have hderiv : ∀ t, HasDerivAt (fun s => Real.log (v s)) (c - d * u t) t := fun t => by
    have := (h.hasDerivAt_v t).log (h.v_pos hv0 t).ne'
    convert this using 1
    field_simp [(h.v_pos hv0 t).ne']
  have hint : ∫ t in (0 : ℝ)..T, (c - d * u t) = Real.log (v T) - Real.log (v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((continuous_const.sub (continuous_const.mul hcu)).intervalIntegrable _ _)
  have hi1 : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t => d * u t) MeasureTheory.volume 0 T :=
    (continuous_const.mul hcu).intervalIntegrable _ _
  rw [hT, sub_self, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hint
  simp only [sub_zero, smul_eq_mul] at hint
  field_simp
  linarith

/-- **Average employment rate.**  If the wage share of a solution (with `u 0 > 0`, `b ≠ 0`)
returns to its initial value at time `T`, then `∫₀ᵀ v = (a / b) T`: integrate
`(log u)' = -a + b v` from `0` to `T`. -/
theorem IsSolution.integral_v (hb : b ≠ 0) (h : IsSolution a b c d u v) (hu0 : 0 < u 0)
    {T : ℝ} (hT : u T = u 0) : ∫ t in (0 : ℝ)..T, v t = a / b * T := by
  have hcv : Continuous v :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_v t).continuousAt
  have hderiv : ∀ t, HasDerivAt (fun s => Real.log (u s)) (-a + b * v t) t := fun t => by
    have := (h.hasDerivAt_u t).log (h.u_pos hu0 t).ne'
    convert this using 1
    field_simp [(h.u_pos hu0 t).ne']
  have hint : ∫ t in (0 : ℝ)..T, (-a + b * v t) = Real.log (u T) - Real.log (u 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((continuous_const.add (continuous_const.mul hcv)).intervalIntegrable _ _)
  have hi1 : IntervalIntegrable (fun _ : ℝ => -a) MeasureTheory.volume 0 T :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun t => b * v t) MeasureTheory.volume 0 T :=
    (continuous_const.mul hcv).intervalIntegrable _ _
  rw [hT, sub_self, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hint
  simp only [sub_zero, smul_eq_mul] at hint
  field_simp
  linarith

/-- **Volterra's averaging principle for Goodwin's cycle (unconditional).**  Let `a, b, c, d > 0`
and let `(u₀, v₀)` be a point of the open quadrant other than the equilibrium.  There is a
global solution through it (unique by `IsSolution.eq_of_eq`) that is periodic with some period
`T > 0`, and over one period its average wage share is the equilibrium wage share and its
average employment rate is the equilibrium employment rate:

  `(1 / T) ∫₀ᵀ u = c / d`,  `(1 / T) ∫₀ᵀ v = a / b`. -/
theorem goodwin_cycle_average (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u₀ v₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hne : (u₀, v₀) ≠ (c / d, a / b)) :
    ∃ u v : ℝ → ℝ, IsSolution a b c d u v ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
      ∃ T > 0, Function.Periodic u T ∧ Function.Periodic v T ∧
        (1 / T) * ∫ t in (0 : ℝ)..T, u t = c / d ∧
        (1 / T) * ∫ t in (0 : ℝ)..T, v t = a / b := by
  obtain ⟨u, v, h, rfl, rfl⟩ := exists_isSolution ha hb hc hd hu₀ hv₀
  obtain ⟨T, hT, hu, hv⟩ := h.exists_periodic ha hb hc hd hu₀ hv₀ hne
  refine ⟨u, v, h, rfl, rfl, T, hT, hu, hv, ?_, ?_⟩
  · rw [h.integral_u hd.ne' hv₀ (by simpa using hv 0)]
    field_simp
  · rw [h.integral_v hb.ne' hu₀ (by simpa using hu 0)]
    field_simp

/-- **Goodwin's cycle in economic parameters.**  Under Goodwin's sign conditions
(`σ > 0`, `ρ > 0`, `α + γ > 0`, `σ (α + β) < 1`), every initial state `(u₀, v₀)` with positive
wage share and employment rate other than the equilibrium lies on a global trajectory (unique
by `IsSolution.eq_of_eq`) which is periodic with some period `T > 0`, along which the average
wage share over a period is `1 - σ (α + β)` and the average employment rate is `(α + γ) / ρ`
(Goodwin 1967). -/
theorem Params.goodwin_cycle (P : Params) (hσ : 0 < P.σ) (hρ : 0 < P.ρ)
    (hαγ : 0 < P.α + P.γ) (hc : P.σ * (P.α + P.β) < 1) {u₀ v₀ : ℝ} (hu₀ : 0 < u₀)
    (hv₀ : 0 < v₀) (hne : (u₀, v₀) ≠ (1 - P.σ * (P.α + P.β), (P.α + P.γ) / P.ρ)) :
    ∃ u v : ℝ → ℝ, IsSolution P.a P.b P.c P.d u v ∧ u 0 = u₀ ∧ v 0 = v₀ ∧
      ∃ T > 0, Function.Periodic u T ∧ Function.Periodic v T ∧
        (1 / T) * ∫ t in (0 : ℝ)..T, u t = 1 - P.σ * (P.α + P.β) ∧
        (1 / T) * ∫ t in (0 : ℝ)..T, v t = (P.α + P.γ) / P.ρ := by
  obtain ⟨ha, hb, hc', hd⟩ := P.coeffs_pos hσ hρ hαγ hc
  rw [← P.equilibrium_wage_share hσ, ← P.equilibrium_employment] at hne ⊢
  exact goodwin_cycle_average ha hb hc' hd hu₀ hv₀ hne

/-! ## The Goodwin flow -/

open Classical in
/-- **The Goodwin flow.**  `flow a b c d p t` is the state at time `t` of the global solution that
is at `p` at time `0`, whenever such a solution exists (it is then unique, `IsSolution.eq_of_eq`).
For `a, b, c, d > 0` this is the case for every `p` in the closed quadrant
(`exists_isSolution_of_nonneg`).  Elsewhere the value is the junk value `p`. -/
noncomputable def flow (a b c d : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if h : ∃ γ : ℝ → ℝ × ℝ, IsSolution a b c d (fun s => (γ s).1) (fun s => (γ s).2) ∧ γ 0 = p
  then h.choose t else p

/-- The flow follows every global solution: `flow (u 0, v 0) t = (u t, v t)`.  No sign
conditions are needed. -/
theorem IsSolution.flow_eq (h : IsSolution a b c d u v) (t : ℝ) :
    flow a b c d (u 0, v 0) t = (u t, v t) := by
  have hex : ∃ γ : ℝ → ℝ × ℝ,
      IsSolution a b c d (fun s => (γ s).1) (fun s => (γ s).2) ∧ γ 0 = (u 0, v 0) :=
    ⟨fun s => (u s, v s), h, rfl⟩
  rw [flow, dite_eq_left hex]
  obtain ⟨hγ, hγ0⟩ := hex.choose_spec
  obtain ⟨e1, e2⟩ := hγ.eq_of_eq h (t₀ := 0) (congrArg Prod.fst hγ0) (congrArg Prod.snd hγ0)
  exact Prod.ext (congrFun e1 t) (congrFun e2 t)

/-- The flow from a later state of a solution is the time-shifted solution. -/
theorem IsSolution.flow_shift (h : IsSolution a b c d u v) (s t : ℝ) :
    flow a b c d (u s, v s) t = (u (t + s), v (t + s)) := by
  simpa using (h.comp_add_const s).flow_eq t

/-- For `a, b, c, d > 0` and `p` in the closed quadrant, `t ↦ flow a b c d p t` is the global
solution through `p`. -/
theorem isSolution_flow (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {p : ℝ × ℝ}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    IsSolution a b c d (fun t => (flow a b c d p t).1) (fun t => (flow a b c d p t).2) ∧
      flow a b c d p 0 = p := by
  obtain ⟨u, v, h, hu, hv⟩ := exists_isSolution_of_nonneg ha hb hc hd hp.1 hp.2
  have hp' : p = (u 0, v 0) := by rw [hu, hv]
  subst hp'
  simp only [h.flow_eq, and_true]
  exact h

/-- **Group property of the Goodwin flow.**  For `a, b, c, d > 0` and `p` in the closed
quadrant, `flow (flow p s) t = flow p (t + s)`. -/
theorem flow_flow (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {p : ℝ × ℝ}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (s t : ℝ) :
    flow a b c d (flow a b c d p s) t = flow a b c d p (t + s) := by
  obtain ⟨u, v, h, hu, hv⟩ := exists_isSolution_of_nonneg ha hb hc hd hp.1 hp.2
  have hp' : p = (u 0, v 0) := by rw [hu, hv]
  subst hp'
  rw [h.flow_eq s, h.flow_shift s t, h.flow_eq (t + s)]

/-- The flow preserves the first integral on the open quadrant (for `a, b, c, d > 0`). -/
theorem H_flow (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) (t : ℝ) :
    H a b c d (flow a b c d p t).1 (flow a b c d p t).2 = H a b c d p.1 p.2 := by
  obtain ⟨h, h0⟩ := isSolution_flow ha hb hc hd ⟨hp.1.le, hp.2.le⟩
  have := h.H_eq (by simpa [h0] using hp.1) (by simpa [h0] using hp.2) t
  simpa [h0] using this

/-- **Every orbit of the Goodwin flow off the equilibrium is closed** (for `a, b, c, d > 0`):
for `p` in the open quadrant with `p ≠ (c / d, a / b)`, `t ↦ flow a b c d p t` is periodic with
a positive period. -/
theorem flow_periodic (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {p : ℝ × ℝ}
    (hp : 0 < p.1 ∧ 0 < p.2) (hne : p ≠ (c / d, a / b)) :
    ∃ T > 0, Function.Periodic (flow a b c d p) T := by
  obtain ⟨h, h0⟩ := isSolution_flow ha hb hc hd ⟨hp.1.le, hp.2.le⟩
  obtain ⟨T, hT, hu, hv⟩ := h.exists_periodic ha hb hc hd (by simpa [h0] using hp.1)
    (by simpa [h0] using hp.2) (by simpa [h0] using hne)
  exact ⟨T, hT, fun t => Prod.ext (hu t) (hv t)⟩

end Grundrisse.Goodwin
