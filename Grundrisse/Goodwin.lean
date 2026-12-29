import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Goodwin's growth cycle

Goodwin (1967) models the distributive conflict between wages and profits as a
Lotka–Volterra predator–prey system.  Write `u` for the wage share and `v` for the employment
rate.  Then

  `u' = u (-a + b v)`,  `v' = v (c - d u)`,  with `a, b, c, d > 0`.

High employment raises real wages faster than productivity (the wage share rises); a high wage
share squeezes profits, hence accumulation, hence employment; low employment then lowers the
wage share, profits recover, and the cycle starts again.  The economic parametrisation is
recorded in `Params`.

## Main results

All results are for general constants `a b c d`; the sign conditions are stated where they are
used.

* `Params`, `Params.coeffs_pos`, `Params.equilibrium_wage_share`: Goodwin's parameters
  `α, β, γ, ρ, σ`, the sign condition `σ (α + β) < 1` (i.e. `c > 0`), and the equilibrium
  `u* = 1 - σ (α + β)`, `v* = (α + γ) / ρ`.
* `Economy`, `Economy.isSolution`: Goodwin's behavioural assumptions in levels (exponential
  productivity and labour-force growth, a real-wage Phillips curve, a constant capital–output
  ratio, all profits invested) reduce to the Lotka–Volterra system for `(u, v)`.
* `IsSolution`, `IsSolutionOn`: solutions on all of `ℝ` and on an open interval.
* `IsSolution.u_eq`, `IsSolution.v_eq`: the integrating-factor formulas
  `u t = u 0 * exp (∫₀ᵗ (-a + b v))`, and similarly for `v`.
* `IsSolution.u_pos`, `IsSolution.v_pos` (and `IsSolutionOn.u_pos`, `IsSolutionOn.v_pos`):
  positivity of `u` and `v` is invariant.
* `IsSolution.H_eq` (and `IsSolutionOn.H_eq`): `H u v = d u - c log u + b v - a log v` is a
  first integral.
* `rest_point_iff`, `interior_rest_point_iff`, `isSolution_const_iff`: the rest points are
  the origin and `(c / d, a / b)`; the latter is the only one in the open quadrant.
* `H_lt`: `H` has a strict global minimum on the open quadrant at `(c / d, a / b)`.
* `IsSolution.exists_nhds_forall_not_mem`, `IsSolution.ne_equilibrium`,
  `IsSolution.not_tendsto_atTop`: a solution that starts off the equilibrium stays out of a
  whole neighbourhood of it, so it never reaches the equilibrium and does not converge to it.
* `isCompact_sublevel`, `IsSolution.mem_sublevel`, `IsSolution.bounded`: every orbit lies in a
  compact sublevel set of `H` inside the open quadrant; in particular `u` and `v` are bounded
  above and bounded away from `0`.
* `IsSolution.not_tendsto_atTop_nhds`: such a solution converges to no point at all as
  `t → ∞`.

## Modelling choices

* Solutions are functions `ℝ → ℝ` that solve the system at *every* time.  The theorems here
  are stated for a given global solution; `Grundrisse/GoodwinExistence.lean` proves that
  through every point of the closed quadrant passes exactly one (`existsUnique_isSolution`).  For solutions on a time interval
  use `IsSolutionOn` with an open preconnected set `I`; positivity and the first integral are
  proved in that generality, and the global versions are corollaries.
* Positivity is usually taken for granted, or derived from uniqueness of solutions (the axes
  are invariant, so orbits cannot cross them).  Here it is proved without any uniqueness
  theorem, through the integrating-factor formula, which needs the fundamental theorem of
  calculus and the fact that a function with zero derivative on an interval is constant.
* Nothing here forces `u ≤ 1` or `v ≤ 1`: the Lotka–Volterra orbits need not stay in the
  economically meaningful unit square (see Desai, Henry, Mosley and Pemberton 2006).  This
  file does not formalise that point.
* This file stops at "bounded, bounded away from the axes, and not convergent"; periodicity
  and Volterra's averages are proved in `Grundrisse/GoodwinExistence.lean`
  (`IsSolution.exists_periodic`, `goodwin_cycle_average`).

## References

* R. M. Goodwin, "A growth cycle", in C. H. Feinstein (ed.), *Socialism, Capitalism and
  Economic Growth*, Cambridge University Press, 1967.
* M. Desai, B. Henry, A. Mosley and M. Pemberton, "A clarification of the Goodwin model of
  the growth cycle", *Journal of Economic Dynamics and Control*, 2006.
* A. J. Lotka, *Elements of Physical Biology*, 1925; V. Volterra, "Variazioni e fluttuazioni
  del numero d'individui in specie animali conviventi", 1926 (the predator–prey system and its
  first integral).
-/

open Real Set Filter Topology

namespace Grundrisse.Goodwin

/-! ## Economic parametrisation -/

/-- Goodwin's economic parameters.

* `α`: growth rate of labour productivity;
* `β`: growth rate of the labour force;
* `γ`, `ρ`: the linear Phillips curve `w'/w = -γ + ρ v` for the real wage `w`;
* `σ`: the capital–output ratio.

With all profits invested, `u' = u (-(α + γ) + ρ v)` and `v' = v ((1/σ - (α + β)) - u/σ)`,
so `a = α + γ`, `b = ρ`, `c = 1/σ - (α + β)`, `d = 1/σ` (Goodwin 1967).

The mathematics below needs `a, b, c, d > 0`, i.e. `σ > 0`, `ρ > 0`, `α + γ > 0` and the
sign condition `c > 0`, i.e. `σ (α + β) < 1` (`Params.coeffs_pos`).  Goodwin's reading of `u`
and `v` as shares also wants `u* < 1` and `v* < 1`, i.e. `α + β > 0` and `α + γ < ρ`; these
are not used. -/
structure Params where
  /-- growth rate of labour productivity -/
  α : ℝ
  /-- growth rate of the labour force -/
  β : ℝ
  /-- intercept of the Phillips curve `w'/w = -γ + ρ v` -/
  γ : ℝ
  /-- slope of the Phillips curve `w'/w = -γ + ρ v` -/
  ρ : ℝ
  /-- capital–output ratio -/
  σ : ℝ

namespace Params

variable (P : Params)

/-- `a = α + γ`: decay rate of the wage share at zero employment. -/
def a : ℝ := P.α + P.γ
/-- `b = ρ`: slope of the Phillips curve. -/
def b : ℝ := P.ρ
/-- `c = 1/σ - (α + β)`: growth rate of the employment rate at zero wage share. -/
noncomputable def c : ℝ := 1 / P.σ - (P.α + P.β)
/-- `d = 1/σ`: the output–capital ratio. -/
noncomputable def d : ℝ := 1 / P.σ

/-- The sign condition `c > 0` that Goodwin's interpretation needs: with a positive
capital–output ratio, `c > 0` iff `σ (α + β) < 1`, i.e. the economy could outgrow
productivity plus labour-force growth if wages were zero. -/
theorem c_pos_iff (hσ : 0 < P.σ) : 0 < P.c ↔ P.σ * (P.α + P.β) < 1 := by
  unfold c
  rw [sub_pos, lt_div_iff₀ hσ, mul_comm]

/-- Under Goodwin's sign conditions (`σ > 0`, `ρ > 0`, `α + γ > 0`, `σ (α + β) < 1`) all four
Lotka–Volterra coefficients are positive. -/
theorem coeffs_pos (hσ : 0 < P.σ) (hρ : 0 < P.ρ) (hαγ : 0 < P.α + P.γ)
    (hc : P.σ * (P.α + P.β) < 1) : 0 < P.a ∧ 0 < P.b ∧ 0 < P.c ∧ 0 < P.d :=
  ⟨hαγ, hρ, (P.c_pos_iff hσ).2 hc, one_div_pos.2 hσ⟩

/-- The equilibrium wage share of Goodwin's model is `u* = c / d = 1 - σ (α + β)`. -/
theorem equilibrium_wage_share (hσ : 0 < P.σ) : P.c / P.d = 1 - P.σ * (P.α + P.β) := by
  unfold c d
  field_simp

/-- The equilibrium employment rate of Goodwin's model is `v* = a / b = (α + γ) / ρ`. -/
theorem equilibrium_employment : P.a / P.b = (P.α + P.γ) / P.ρ := rfl

end Params

/-! ## Solutions -/

/-- A solution of the Goodwin (Lotka–Volterra) system on all of `ℝ`: `u` is the wage share,
`v` the employment rate, and at every time `t`

  `u' = u (-a + b v)`,  `v' = v (c - d u)`.

Requiring the equations at every real time is a modelling choice (global solutions); see
`IsSolutionOn` for solutions on an open interval. -/
structure IsSolution (a b c d : ℝ) (u v : ℝ → ℝ) : Prop where
  /-- the wage-share equation `u' = u (-a + b v)` -/
  hasDerivAt_u : ∀ t, HasDerivAt u (u t * (-a + b * v t)) t
  /-- the employment-rate equation `v' = v (c - d u)` -/
  hasDerivAt_v : ∀ t, HasDerivAt v (v t * (c - d * u t)) t

/-- A solution of the Goodwin system on a set `I` of times (intended: an open interval).
Since `HasDerivAt` at an interior point only depends on values near that point, the values of
`u` and `v` outside an open `I` are irrelevant. -/
structure IsSolutionOn (a b c d : ℝ) (u v : ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- the wage-share equation `u' = u (-a + b v)` on `I` -/
  hasDerivAt_u : ∀ t ∈ I, HasDerivAt u (u t * (-a + b * v t)) t
  /-- the employment-rate equation `v' = v (c - d u)` on `I` -/
  hasDerivAt_v : ∀ t ∈ I, HasDerivAt v (v t * (c - d * u t)) t

variable {a b c d : ℝ} {u v : ℝ → ℝ} {I : Set ℝ}

/-- A global solution is a solution on every set of times. -/
theorem IsSolution.isSolutionOn (h : IsSolution a b c d u v) (I : Set ℝ) :
    IsSolutionOn a b c d u v I :=
  ⟨fun t _ => h.hasDerivAt_u t, fun t _ => h.hasDerivAt_v t⟩

/-- Global solutions are exactly the solutions on `univ`. -/
theorem isSolutionOn_univ_iff : IsSolutionOn a b c d u v univ ↔ IsSolution a b c d u v :=
  ⟨fun h => ⟨fun t => h.hasDerivAt_u t trivial, fun t => h.hasDerivAt_v t trivial⟩,
    fun h => h.isSolutionOn univ⟩

/-- A solution on `I` is a solution on every subset of `I`. -/
theorem IsSolutionOn.mono {J : Set ℝ} (h : IsSolutionOn a b c d u v I) (hJ : J ⊆ I) :
    IsSolutionOn a b c d u v J :=
  ⟨fun t ht => h.hasDerivAt_u t (hJ ht), fun t ht => h.hasDerivAt_v t (hJ ht)⟩

/-! ## Derivation of the Lotka–Volterra system from Goodwin's assumptions -/

/-- Goodwin's economy, in levels.  `A` is labour productivity, `N` the labour force, `w` the
real wage and `K` the capital stock.  Output is `Y = K / σ` (constant capital–output ratio),
employment is `L = Y / A`, the employment rate is `v = L / N` and the wage share is
`u = w L / Y = w / A`.  The assumptions are:

* productivity and the labour force grow exponentially: `A' = α A`, `N' = β N`;
* the real wage follows the Phillips curve `w' / w = -γ + ρ v`;
* workers consume their wages and all profits are invested (no depreciation):
  `K' = Y - w L`.

These are the assumptions of Goodwin (1967); `Economy.isSolution` checks that they reduce to the
Lotka–Volterra system. -/
structure Economy (P : Params) (A N w K : ℝ → ℝ) : Prop where
  /-- labour productivity is positive -/
  A_pos : ∀ t, 0 < A t
  /-- the labour force is positive -/
  N_pos : ∀ t, 0 < N t
  /-- productivity grows at rate `α` -/
  hasDerivAt_A : ∀ t, HasDerivAt A (P.α * A t) t
  /-- the labour force grows at rate `β` -/
  hasDerivAt_N : ∀ t, HasDerivAt N (P.β * N t) t
  /-- real-wage Phillips curve `w' = w (-γ + ρ v)` with `v = K / (σ A N)` -/
  hasDerivAt_w : ∀ t, HasDerivAt w (w t * (-P.γ + P.ρ * (K t / P.σ / A t / N t))) t
  /-- all profits are invested: `K' = Y - w L` with `Y = K / σ`, `L = Y / A` -/
  hasDerivAt_K : ∀ t, HasDerivAt K (K t / P.σ - w t * (K t / P.σ / A t)) t

/-- **Goodwin's reduction** (Goodwin 1967): in an `Economy`, the wage share `u = w / A` and the
employment rate `v = K / (σ A N)` solve the Lotka–Volterra system with
`a = α + γ`, `b = ρ`, `c = 1/σ - (α + β)`, `d = 1/σ`. -/
theorem Economy.isSolution {P : Params} {A N w K : ℝ → ℝ} (hσ : P.σ ≠ 0)
    (E : Economy P A N w K) :
    IsSolution P.a P.b P.c P.d (fun t => w t / A t) (fun t => K t / P.σ / A t / N t) := by
  constructor
  · intro t
    have hA0 := (E.A_pos t).ne'
    have hN0 := (E.N_pos t).ne'
    have := (E.hasDerivAt_w t).div (E.hasDerivAt_A t) hA0
    convert this using 1
    unfold Params.a Params.b
    field_simp
    ring
  · intro t
    have hA0 := (E.A_pos t).ne'
    have hN0 := (E.N_pos t).ne'
    have := (((E.hasDerivAt_K t).div_const P.σ).div (E.hasDerivAt_A t) hA0).div
      (E.hasDerivAt_N t) hN0
    convert this using 1
    unfold Params.c Params.d
    simp only [Pi.div_apply]
    field_simp
    ring

/-! ## Positivity: the integrating-factor formula -/

/-- **Linear scalar ODE.**  If `f' = f g` on an open preconnected set `I` with `g` continuous
on `I`, then `f t = f t₀ * exp (∫_{t₀}^t g)` for all `t₀, t ∈ I`.

Proof: `G t = ∫_{t₀}^t g` has derivative `g` (fundamental theorem of calculus), so
`t ↦ f t * exp (-G t)` has derivative `0` on `I` and is constant there. -/
theorem eq_mul_exp_integral (hI : IsOpen I) (hI' : IsPreconnected I)
    {f g : ℝ → ℝ} (hg : ContinuousOn g I) (hf : ∀ t ∈ I, HasDerivAt f (f t * g t) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    f t = f t₀ * Real.exp (∫ s in t₀..t, g s) := by
  set G : ℝ → ℝ := fun t => ∫ s in t₀..t, g s with hG_def
  have hG : ∀ t ∈ I, HasDerivAt G (g t) t := by
    intro t ht
    apply intervalIntegral.integral_hasDerivAt_right
    · exact ContinuousOn.intervalIntegrable
        (hg.mono ((isPreconnected_iff_ordConnected.mp hI').uIcc_subset ht₀ ht))
    · exact hg.stronglyMeasurableAtFilter hI t ht
    · exact hg.continuousAt (hI.mem_nhds ht)
  have hh : ∀ t ∈ I, HasDerivAt (fun t => f t * Real.exp (-G t)) 0 t := by
    intro t ht
    have := (hf t ht).mul ((hG t ht).neg.exp)
    convert this using 1
    ring
  have hconst := hI.is_const_of_deriv_eq_zero hI'
    (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hh t ht).deriv) ht ht₀
  have hG0 : G t₀ = 0 := by simp [hG_def]
  simp only [hG0, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

section OnInterval

variable (hI : IsOpen I) (hI' : IsPreconnected I)
include hI hI'

/-- Integrating-factor formula for the wage share on an open interval. -/
theorem IsSolutionOn.u_eq (h : IsSolutionOn a b c d u v I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) : u t = u t₀ * Real.exp (∫ s in t₀..t, (-a + b * v s)) :=
  eq_mul_exp_integral hI hI'
    (continuousOn_const.add (continuousOn_const.mul
      (fun s hs => (h.hasDerivAt_v s hs).continuousAt.continuousWithinAt)))
    h.hasDerivAt_u ht₀ ht

/-- Integrating-factor formula for the employment rate on an open interval. -/
theorem IsSolutionOn.v_eq (h : IsSolutionOn a b c d u v I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) : v t = v t₀ * Real.exp (∫ s in t₀..t, (c - d * u s)) :=
  eq_mul_exp_integral hI hI'
    (continuousOn_const.sub (continuousOn_const.mul
      (fun s hs => (h.hasDerivAt_u s hs).continuousAt.continuousWithinAt)))
    h.hasDerivAt_v ht₀ ht

/-- **Positivity of the wage share is invariant** on an open interval: if `u t₀ > 0` at some
time `t₀ ∈ I`, then `u t > 0` for all `t ∈ I`. -/
theorem IsSolutionOn.u_pos (h : IsSolutionOn a b c d u v I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) (hu : 0 < u t₀) : 0 < u t := by
  rw [h.u_eq hI hI' ht₀ ht]; positivity

/-- **Positivity of the employment rate is invariant** on an open interval. -/
theorem IsSolutionOn.v_pos (h : IsSolutionOn a b c d u v I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I)
    (ht : t ∈ I) (hv : 0 < v t₀) : 0 < v t := by
  rw [h.v_eq hI hI' ht₀ ht]; positivity

end OnInterval

/-- **Integrating-factor formula** for the wage share along a global solution:
`u t = u 0 * exp (∫₀ᵗ (-a + b v))`. -/
theorem IsSolution.u_eq (h : IsSolution a b c d u v) (t : ℝ) :
    u t = u 0 * Real.exp (∫ s in (0 : ℝ)..t, (-a + b * v s)) :=
  (h.isSolutionOn univ).u_eq isOpen_univ isPreconnected_univ trivial trivial

/-- **Integrating-factor formula** for the employment rate along a global solution:
`v t = v 0 * exp (∫₀ᵗ (c - d u))`. -/
theorem IsSolution.v_eq (h : IsSolution a b c d u v) (t : ℝ) :
    v t = v 0 * Real.exp (∫ s in (0 : ℝ)..t, (c - d * u s)) :=
  (h.isSolutionOn univ).v_eq isOpen_univ isPreconnected_univ trivial trivial

/-- **Positivity of the wage share is invariant**: along a global solution with `u 0 > 0`,
`u t > 0` for every `t`, so the wage share never vanishes or changes sign.  No uniqueness
theorem for ODEs is used; the proof goes through the integrating-factor formula
`IsSolution.u_eq`. -/
theorem IsSolution.u_pos (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (t : ℝ) : 0 < u t := by
  rw [h.u_eq t]; positivity

/-- **Positivity of the employment rate is invariant**: along a global solution with
`v 0 > 0`, `v t > 0` for every `t`. -/
theorem IsSolution.v_pos (h : IsSolution a b c d u v) (hv0 : 0 < v 0) (t : ℝ) : 0 < v t := by
  rw [h.v_eq t]; positivity

/-- The axis `u = 0` is invariant: a solution that starts with zero wage share keeps it. -/
theorem IsSolution.u_eq_zero (h : IsSolution a b c d u v) (hu0 : u 0 = 0) (t : ℝ) : u t = 0 := by
  rw [h.u_eq t, hu0, zero_mul]

/-- The axis `v = 0` is invariant: a solution that starts with zero employment keeps it. -/
theorem IsSolution.v_eq_zero (h : IsSolution a b c d u v) (hv0 : v 0 = 0) (t : ℝ) : v t = 0 := by
  rw [h.v_eq t, hv0, zero_mul]

/-! ## The first integral -/

/-- The Lotka–Volterra first integral `H(u, v) = d u - c log u + b v - a log v`. -/
noncomputable def H (a b c d : ℝ) (u v : ℝ) : ℝ :=
  d * u - c * Real.log u + b * v - a * Real.log v

/-- Along a solution, at a time where `u` and `v` are positive, `t ↦ H (u t) (v t)` has
derivative `0`. -/
theorem IsSolutionOn.hasDerivAt_H (h : IsSolutionOn a b c d u v I) {t : ℝ} (ht : t ∈ I)
    (hu : 0 < u t) (hv : 0 < v t) :
    HasDerivAt (fun s => H a b c d (u s) (v s)) 0 t := by
  have hu' := h.hasDerivAt_u t ht
  have hv' := h.hasDerivAt_v t ht
  have := (((hu'.const_mul d).sub ((hu'.log hu.ne').const_mul c)).add
    (hv'.const_mul b)).sub ((hv'.log hv.ne').const_mul a)
  unfold H
  convert this using 1
  field_simp
  ring

/-- **First integral on an open interval**: along a solution on an open preconnected set `I`
that is positive at some `t₀ ∈ I`, `H (u t) (v t) = H (u t₀) (v t₀)` for all `t ∈ I`. -/
theorem IsSolutionOn.H_eq (h : IsSolutionOn a b c d u v I) (hI : IsOpen I)
    (hI' : IsPreconnected I) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (hu : 0 < u t₀)
    (hv : 0 < v t₀) : H a b c d (u t) (v t) = H a b c d (u t₀) (v t₀) := by
  have hd : ∀ s ∈ I, HasDerivAt (fun s => H a b c d (u s) (v s)) 0 s := fun s hs =>
    h.hasDerivAt_H hs (h.u_pos hI hI' ht₀ hs hu) (h.v_pos hI hI' ht₀ hs hv)
  exact hI.is_const_of_deriv_eq_zero hI'
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht ht₀

/-- **First integral** (the classical Lotka–Volterra first integral; Lotka 1925, Volterra 1926):
along a global solution of Goodwin's system starting in the open quadrant,
`H (u t) (v t) = d u - c log u + b v - a log v` is constant in time.  No sign condition on
`a, b, c, d` is needed. -/
theorem IsSolution.H_eq (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (t : ℝ) : H a b c d (u t) (v t) = H a b c d (u 0) (v 0) :=
  (h.isSolutionOn univ).H_eq isOpen_univ isPreconnected_univ trivial trivial hu0 hv0

/-! ## Rest points -/

/-- Constant paths solve the system exactly at the rest points of the vector field. -/
theorem isSolution_const_iff {u₀ v₀ : ℝ} :
    IsSolution a b c d (fun _ => u₀) (fun _ => v₀) ↔
      u₀ * (-a + b * v₀) = 0 ∧ v₀ * (c - d * u₀) = 0 := by
  constructor
  · intro h
    exact ⟨(h.hasDerivAt_u 0).unique (hasDerivAt_const 0 u₀),
      (h.hasDerivAt_v 0).unique (hasDerivAt_const 0 v₀)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t => by simpa [h1] using hasDerivAt_const t u₀,
      fun t => by simpa [h2] using hasDerivAt_const t v₀⟩

/-- **Rest points.**  For `a, b, c, d > 0` the vector field vanishes exactly at the origin and
at `(c / d, a / b)`. -/
theorem rest_point_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u v : ℝ} :
    (u * (-a + b * v) = 0 ∧ v * (c - d * u) = 0) ↔
      (u = 0 ∧ v = 0) ∨ (u = c / d ∧ v = a / b) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.1 h1 with hu | hv
    · subst hu
      left
      refine ⟨rfl, ?_⟩
      simpa [hc.ne'] using h2
    · have hv' : v = a / b := by field_simp; linarith
      have hvne : v ≠ 0 := by rw [hv']; positivity
      have hu : c - d * u = 0 := (mul_eq_zero.1 h2).resolve_left hvne
      right
      exact ⟨by field_simp; linarith, hv'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · constructor <;> field_simp <;> ring

/-- **The interior equilibrium.**  For `a, b, c, d > 0` the unique rest point in the open
quadrant is `(u*, v*) = (c / d, a / b)`; in fact `u > 0` alone already forces it.  In Goodwin's
parametrisation this is
`u* = 1 - σ (α + β)` and `v* = (α + γ) / ρ` (`Params.equilibrium_wage_share`,
`Params.equilibrium_employment`). -/
theorem interior_rest_point_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {u v : ℝ} (hu : 0 < u) :
    (u * (-a + b * v) = 0 ∧ v * (c - d * u) = 0) ↔ (u = c / d ∧ v = a / b) := by
  rw [rest_point_iff ha hb hc hd]
  constructor
  · rintro (⟨rfl, -⟩ | h)
    · exact absurd hu (lt_irrefl 0)
    · exact h
  · exact Or.inr

/-! ## The equilibrium is the strict minimum of `H` -/

/-- `x ↦ k x - m log x` measured from its minimum value at `x = m / k`. -/
lemma phi_sub_min {k m x : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) :
    (k * x - m * Real.log x) - (k * (m / k) - m * Real.log (m / k)) =
      m * (k * x / m - 1 - Real.log (k * x / m)) := by
  rw [Real.log_div (by positivity) hm.ne', Real.log_mul hk.ne' hx.ne',
    Real.log_div hm.ne' hk.ne']
  field_simp
  ring

/-- `x ↦ k x - m log x` is minimised at `m / k` (`k, m > 0`). -/
lemma phi_min_le {k m x : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) :
    k * (m / k) - m * Real.log (m / k) ≤ k * x - m * Real.log x := by
  have h1 := phi_sub_min hk hm hx
  have h2 := Real.log_le_sub_one_of_pos (show 0 < k * x / m by positivity)
  nlinarith

/-- `x ↦ k x - m log x` has a strict minimum at `m / k` (`k, m > 0`). -/
lemma phi_min_lt {k m x : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) (hne : x ≠ m / k) :
    k * (m / k) - m * Real.log (m / k) < k * x - m * Real.log x := by
  have h1 := phi_sub_min hk hm hx
  have hne' : k * x / m ≠ 1 := by
    intro h
    apply hne
    field_simp at h ⊢
    linarith
  have h2 := Real.log_lt_sub_one_of_pos (show 0 < k * x / m by positivity) hne'
  nlinarith

/-- `H` attains its minimum over the open quadrant at `(c / d, a / b)`. -/
theorem H_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) : H a b c d (c / d) (a / b) ≤ H a b c d u v := by
  have h1 := phi_min_le hd hc hu
  have h2 := phi_min_le hb ha hv
  unfold H
  linarith

/-- **Strict global minimum.**  For `a, b, c, d > 0`, `H(u*, v*) < H(u, v)` for every
`(u, v) ≠ (u*, v*)` in the open quadrant, where `(u*, v*) = (c / d, a / b)`.  The proof uses
only `log x < x - 1` for `x ≠ 1`. -/
theorem H_lt (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) (hne : (u, v) ≠ (c / d, a / b)) : H a b c d (c / d) (a / b) < H a b c d u v := by
  have h1 := phi_min_le hd hc hu
  have h2 := phi_min_le hb ha hv
  unfold H
  by_cases hu' : u = c / d
  · have hv' : v ≠ a / b := fun hv' => hne (by rw [hu', hv'])
    have h3 := phi_min_lt hb ha hv hv'
    linarith
  · have h3 := phi_min_lt hd hc hu hu'
    linarith

/-- `H` is continuous at every point of the open quadrant (as a function on `ℝ × ℝ`). -/
theorem continuousAt_H {p : ℝ × ℝ} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => H a b c d q.1 q.2) p := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ => Real.log q.1) p :=
    (Real.continuousAt_log hp1).comp continuousAt_fst
  have h2 : ContinuousAt (fun q : ℝ × ℝ => Real.log q.2) p :=
    (Real.continuousAt_log hp2).comp continuousAt_snd
  exact (((continuousAt_const.mul continuousAt_fst).sub (continuousAt_const.mul h1)).add
    (continuousAt_const.mul continuousAt_snd)).sub (continuousAt_const.mul h2)

/-! ## The cycle does not die out -/

/-- **The orbit keeps away from the equilibrium.**  For `a, b, c, d > 0`, a global solution
that starts in the open quadrant at a point other than `(c / d, a / b)` never enters some
neighbourhood of `(c / d, a / b)`.  Proof: `H` is constant along the orbit (`IsSolution.H_eq`)
and strictly above its minimum (`H_lt`), while by continuity `H` is close to its minimum near
the equilibrium. -/
theorem IsSolution.exists_nhds_forall_not_mem (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : (u 0, v 0) ≠ (c / d, a / b)) :
    ∃ U ∈ 𝓝 (c / d, a / b), ∀ t, (u t, v t) ∉ U := by
  have hlt := H_lt ha hb hc hd hu0 hv0 hne
  have hcont := continuousAt_H (a := a) (b := b) (c := c) (d := d) (p := (c / d, a / b))
    (div_pos hc hd).ne' (div_pos ha hb).ne'
  refine ⟨(fun q : ℝ × ℝ => H a b c d q.1 q.2) ⁻¹' Iio (H a b c d (u 0) (v 0)),
    hcont.preimage_mem_nhds (Iio_mem_nhds hlt), fun t ht => ?_⟩
  have ht' : H a b c d (u t) (v t) < H a b c d (u 0) (v 0) := ht
  rw [h.H_eq hu0 hv0 t] at ht'
  exact lt_irrefl _ ht'

/-- **The cycle never reaches the equilibrium**: a global solution starting in the open
quadrant off `(c / d, a / b)` is off it at every time (for `a, b, c, d > 0`). -/
theorem IsSolution.ne_equilibrium (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : (u 0, v 0) ≠ (c / d, a / b)) (t : ℝ) : (u t, v t) ≠ (c / d, a / b) := by
  obtain ⟨U, hU, hav⟩ := h.exists_nhds_forall_not_mem ha hb hc hd hu0 hv0 hne
  intro heq
  exact hav t (heq ▸ mem_of_mem_nhds hU)

/-- **The cycle does not converge to the equilibrium** along any nontrivial filter of times
(for `a, b, c, d > 0` and a global solution starting in the open quadrant off
`(c / d, a / b)`). -/
theorem IsSolution.not_tendsto_equilibrium (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : (u 0, v 0) ≠ (c / d, a / b)) {l : Filter ℝ} [l.NeBot] :
    ¬ Tendsto (fun t => (u t, v t)) l (𝓝 (c / d, a / b)) := by
  intro hT
  obtain ⟨U, hU, hav⟩ := h.exists_nhds_forall_not_mem ha hb hc hd hu0 hv0 hne
  obtain ⟨t, ht⟩ := (hT.eventually_mem hU).exists
  exact hav t ht

/-- **The growth cycle does not die out** (the persistence of Goodwin's cycle): for
`a, b, c, d > 0`, a global
solution that starts in the open quadrant at a point other than the equilibrium
`(c / d, a / b)` does not converge to the equilibrium as `t → ∞`. -/
theorem IsSolution.not_tendsto_atTop (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : (u 0, v 0) ≠ (c / d, a / b)) :
    ¬ Tendsto (fun t => (u t, v t)) atTop (𝓝 (c / d, a / b)) :=
  h.not_tendsto_equilibrium ha hb hc hd hu0 hv0 hne

/-! ## Boundedness: orbits lie in compact sublevel sets -/

/-- A linear lower bound: `k x - m log x ≥ k x / 2 + m - m log (2 m / k)`. -/
lemma phi_ge_half {k m x : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) :
    k * x / 2 + m - m * Real.log (2 * m / k) ≤ k * x - m * Real.log x := by
  have hlog : Real.log (k * x / (2 * m)) + Real.log (2 * m / k) = Real.log x := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h1 := Real.log_le_sub_one_of_pos (show 0 < k * x / (2 * m) by positivity)
  have h2 : m * Real.log (k * x / (2 * m)) ≤ m * (k * x / (2 * m) - 1) :=
    mul_le_mul_of_nonneg_left h1 hm.le
  have h3 : m * (k * x / (2 * m) - 1) = k * x / 2 - m := by field_simp
  rw [← hlog]
  linarith

/-- On a sublevel set of `x ↦ k x - m log x` (`k, m > 0`), `x` is bounded above and bounded
away from `0`, with explicit bounds. -/
lemma bounds_of_phi_le {k m x K : ℝ} (hk : 0 < k) (hm : 0 < m) (hx : 0 < x)
    (hK : k * x - m * Real.log x ≤ K) :
    Real.exp (-(K / m)) < x ∧ x ≤ 2 * (K - m + m * Real.log (2 * m / k)) / k := by
  constructor
  · rw [← Real.lt_log_iff_exp_lt hx, neg_div', div_lt_iff₀ hm]
    nlinarith [mul_pos hk hx]
  · rw [le_div_iff₀ hk]
    linarith [phi_ge_half hk hm hx]

/-- The sublevel set `{(u, v) : u > 0, v > 0, H(u, v) ≤ K}` of the first integral. -/
def sublevel (a b c d K : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ H a b c d p.1 p.2 ≤ K}

/-- Every sublevel set of `H` lies in a box `[u₁, u₂] × [v₁, v₂]` with `u₁, v₁ > 0`, i.e. a
box at positive distance from both axes (for `a, b, c, d > 0`). -/
theorem sublevel_subset_box (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (K : ℝ) :
    ∃ u₁ u₂ v₁ v₂ : ℝ, 0 < u₁ ∧ 0 < v₁ ∧
      sublevel a b c d K ⊆ Icc u₁ u₂ ×ˢ Icc v₁ v₂ := by
  set Ku := K - (b * (a / b) - a * Real.log (a / b))
  set Kv := K - (d * (c / d) - c * Real.log (c / d))
  refine ⟨Real.exp (-(Ku / c)), 2 * (Ku - c + c * Real.log (2 * c / d)) / d,
    Real.exp (-(Kv / a)), 2 * (Kv - a + a * Real.log (2 * a / b)) / b,
    Real.exp_pos _, Real.exp_pos _, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy, hH⟩
  have hx' := phi_min_le hd hc hx
  have hy' := phi_min_le hb ha hy
  unfold H at hH
  have bx := bounds_of_phi_le (K := Ku) hd hc hx (by simp only [Ku]; linarith)
  have b_y := bounds_of_phi_le (K := Kv) hb ha hy (by simp only [Kv]; linarith)
  exact ⟨⟨bx.1.le, bx.2⟩, ⟨b_y.1.le, b_y.2⟩⟩

/-- **Sublevel sets of `H` are compact** (for `a, b, c, d > 0`).  They are contained in the
open quadrant by definition, so each is a compact subset of the open quadrant. -/
theorem isCompact_sublevel (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (K : ℝ) :
    IsCompact (sublevel a b c d K) := by
  obtain ⟨u₁, u₂, v₁, v₂, hu₁, hv₁, hsub⟩ := sublevel_subset_box ha hb hc hd K
  set B : Set (ℝ × ℝ) := Icc u₁ u₂ ×ˢ Icc v₁ v₂
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun q : ℝ × ℝ => H a b c d q.1 q.2) B := fun p hp =>
    (continuousAt_H (lt_of_lt_of_le hu₁ hp.1.1).ne'
      (lt_of_lt_of_le hv₁ hp.2.1).ne').continuousWithinAt
  have hclosed := hcont.preimage_isClosed_of_isClosed hB.isClosed (isClosed_Iic (a := K))
  have heq : sublevel a b c d K = B ∩ (fun q : ℝ × ℝ => H a b c d q.1 q.2) ⁻¹' Iic K := by
    ext p
    constructor
    · intro hp
      exact ⟨hsub hp, hp.2.2⟩
    · rintro ⟨hp, hpK⟩
      exact ⟨lt_of_lt_of_le hu₁ hp.1.1, lt_of_lt_of_le hv₁ hp.2.1, hpK⟩
  rw [heq]
  exact hB.of_isClosed_subset hclosed inter_subset_left

/-- **Orbits stay in a sublevel set**: a global solution starting in the open quadrant stays in
the sublevel set `{H ≤ H(u 0, v 0)}` (in fact on the level set). -/
theorem IsSolution.mem_sublevel (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (t : ℝ) : (u t, v t) ∈ sublevel a b c d (H a b c d (u 0) (v 0)) :=
  ⟨h.u_pos hu0 t, h.v_pos hv0 t, (h.H_eq hu0 hv0 t).le⟩

/-- **Boundedness of the cycle**: for `a, b, c, d > 0`, along a global solution starting in the
open quadrant, the wage share and the employment rate are bounded above and bounded away from
`0`, uniformly in time. -/
theorem IsSolution.bounded (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0) :
    ∃ u₁ u₂ v₁ v₂ : ℝ, 0 < u₁ ∧ 0 < v₁ ∧
      ∀ t, u t ∈ Icc u₁ u₂ ∧ v t ∈ Icc v₁ v₂ := by
  obtain ⟨u₁, u₂, v₁, v₂, hu₁, hv₁, hsub⟩ :=
    sublevel_subset_box ha hb hc hd (H a b c d (u 0) (v 0))
  exact ⟨u₁, u₂, v₁, v₂, hu₁, hv₁, fun t => hsub (h.mem_sublevel hu0 hv0 t)⟩

/-! ## The cycle does not settle down at all -/

/-- If `f' → L > 0` as `t → ∞`, then `f → ∞` (mean value theorem). -/
lemma tendsto_atTop_of_deriv_tendsto_pos {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    {L : ℝ} (hL0 : 0 < L) (hL : Tendsto f' atTop (𝓝 L)) : Tendsto f atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hL.eventually (lt_mem_nhds (half_lt_self hL0)))
  have hmvt := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv (f := f) (C := L / 2)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hf t).deriv]
      exact (hT t (le_of_lt ht)).le)
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max T (T + 2 * (M - f T) / L), fun y hy => ?_⟩
  have hyT : T ≤ y := le_trans (le_max_left _ _) hy
  have h1 := hmvt T (mem_Ici.2 le_rfl) y hyT hyT
  have h2 : T + 2 * (M - f T) / L ≤ y := le_trans (le_max_right _ _) hy
  have h3 : 2 * (M - f T) / L ≤ y - T := by linarith
  rw [div_le_iff₀ hL0] at h3
  nlinarith

/-- If `f` converges and `f'` converges as `t → ∞`, then `f'` converges to `0`. -/
lemma deriv_limit_eq_zero {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {p L : ℝ}
    (hfp : Tendsto f atTop (𝓝 p)) (hL : Tendsto f' atTop (𝓝 L)) : L = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have := tendsto_atTop_of_deriv_tendsto_pos (f := fun t => -f t) (f' := fun t => -f' t)
      (fun t => (hf t).neg) (neg_pos.2 hneg) hL.neg
    exact not_tendsto_atTop_of_tendsto_nhds hfp.neg this
  · exact not_tendsto_atTop_of_tendsto_nhds hfp (tendsto_atTop_of_deriv_tendsto_pos hf hpos hL)

/-- **The growth cycle does not settle down** (strengthening `IsSolution.not_tendsto_atTop`):
for `a, b, c, d > 0`, a global solution that starts in the open quadrant at a point other than
the equilibrium `(c / d, a / b)` does not converge to *any* point of `ℝ²` as `t → ∞`.

Proof: a limit point lies in the compact sublevel set `isCompact_sublevel`, hence in the open
quadrant; if a solution converges, so does its velocity, and the limit velocity must be `0`, so
the limit is a rest point in the open quadrant, i.e. the equilibrium
(`interior_rest_point_iff`), which `IsSolution.not_tendsto_atTop` excludes. -/
theorem IsSolution.not_tendsto_atTop_nhds (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : IsSolution a b c d u v) (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (hne : (u 0, v 0) ≠ (c / d, a / b)) (p : ℝ × ℝ) :
    ¬ Tendsto (fun t => (u t, v t)) atTop (𝓝 p) := by
  intro hT
  have hmem : p ∈ sublevel a b c d (H a b c d (u 0) (v 0)) :=
    (isCompact_sublevel ha hb hc hd _).isClosed.mem_of_tendsto hT
      (Eventually.of_forall (h.mem_sublevel hu0 hv0))
  obtain ⟨hp1, -, -⟩ := hmem
  have hu : Tendsto u atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hT
  have hv : Tendsto v atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hT
  have hu' : Tendsto (fun t => u t * (-a + b * v t)) atTop (𝓝 (p.1 * (-a + b * p.2))) :=
    hu.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hv))
  have hv' : Tendsto (fun t => v t * (c - d * u t)) atTop (𝓝 (p.2 * (c - d * p.1))) :=
    hv.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hu))
  have e1 := deriv_limit_eq_zero h.hasDerivAt_u hu hu'
  have e2 := deriv_limit_eq_zero h.hasDerivAt_v hv hv'
  obtain ⟨h1, h2⟩ := (interior_rest_point_iff ha hb hc hd hp1).1 ⟨e1, e2⟩
  have hp : p = (c / d, a / b) := Prod.ext h1 h2
  exact h.not_tendsto_atTop ha hb hc hd hu0 hv0 hne (hp ▸ hT)

end Grundrisse.Goodwin
