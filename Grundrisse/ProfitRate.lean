import Mathlib.Basic.Real.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The law of the tendency of the rate of profit to fall (*Capital* Vol. III, Part III)

For a capital with constant capital `c`, variable capital `v` and surplus value `s`, Marx writes
the rate of profit `r = s / (c + v)`, the rate of surplus value `e = s / v` and the organic
composition of capital `q = c / v`.

* (a) `profitRate_eq`: `r = e / (1 + q)`.
* (b) `profitRate_lt_maxProfitRate`: `r < (v + s) / c`; the bound depends only on living labour
  `v + s` and dead labour `c`, not on how living labour is divided into `v` and `s`
  (`profitRate_lt_of_living_labour`).
* (c) `tendsto_profitRate_zero`: if `c / (v + s) → ∞` then `r → 0`, whatever happens to the rate
  of surplus value.
* (d) `profitRate_strictAntiOn`: with `e > 0` fixed, `r` is strictly decreasing in `q`.

## Relation to Okishio's theorem

The results above treat `c`, `v`, `s` as given value magnitudes; they say nothing about whether
competition actually drives `c / (v + s)` up.  Okishio's theorem (`Grundrisse.okishio`,
`Grundrisse.okishio_real_wage`, `Grundrisse.okishio_strict` in `Grundrisse/Equilibrium.lean`) addresses
that mechanism: if a new technique does not raise any unit cost at the ruling prices — the only
kind of innovation a profit-seeking capitalist adopts — and the real wage `b` is unchanged, then
the new equilibrium rate of profit is at least the old one (strictly larger if the new technique
is input-connected and some cost falls strictly).  So cost-reducing innovations at a constant
real wage cannot lower the uniform rate of profit.  Combined with `value_price_sandwich` (the
equilibrium rate lies below the largest sectoral value rate) and the bound (b), this means that
along such a sequence of innovations some sector keeps `c / (v + s)` below `1 / r₀`, where `r₀ > 0`
is the initial rate; the hypothesis of (c) can then not hold in every sector.  This consequence
is formalised in `Grundrisse/OkishioBasic.lean`
(`Grundrisse.okishio_not_forall_tendsto_deadLiving_atTop`).
-/

open Filter Topology

namespace Grundrisse

/-- Marx's rate of profit `s / (c + v)`. -/
noncomputable def profitRate (c v s : ℝ) : ℝ := s / (c + v)

/-- The rate of surplus value (rate of exploitation) `s / v`. -/
noncomputable def rateOfSurplusValue (v s : ℝ) : ℝ := s / v

/-- The organic composition of capital `c / v`. -/
noncomputable def organicComposition (c v : ℝ) : ℝ := c / v

/-- The maximum rate of profit `(v + s) / c`: the rate of profit if wages were zero. -/
noncomputable def maxProfitRate (c v s : ℝ) : ℝ := (v + s) / c

/-- **Rate of profit, rate of surplus value and organic composition** (Marx, *Capital* Vol. III,
ch. 3 and ch. 13): `r = e / (1 + q)`.  Only `v ≠ 0` is needed: if `c + v = 0` both sides are
`0` under Lean's convention `x / 0 = 0`. -/
theorem profitRate_eq {c v : ℝ} (s : ℝ) (hv : v ≠ 0) :
    profitRate c v s = rateOfSurplusValue v s / (1 + organicComposition c v) := by
  unfold profitRate rateOfSurplusValue organicComposition
  rw [show (1 : ℝ) + c / v = (c + v) / v by field_simp; ring, div_div_div_cancel_right₀ hv]

/-- **The maximum rate of profit.**  With `c > 0`, `v > 0`, `s ≥ 0`, the rate of profit is
strictly below `(v + s) / c`, living labour per unit of dead labour. -/
theorem profitRate_lt_maxProfitRate {c v s : ℝ} (hc : 0 < c) (hv : 0 < v) (hs : 0 ≤ s) :
    profitRate c v s < maxProfitRate c v s := by
  unfold profitRate maxProfitRate
  rw [div_lt_div_iff₀ (by linarith) hc]
  nlinarith [mul_pos hv hc, mul_pos hv hv, mul_nonneg hv.le hs]

/-- The bound in (b) is independent of the rate of surplus value: for a given amount `L` of
living labour, however it is divided into `v` and `s`, the rate of profit stays below `L / c`. -/
theorem profitRate_lt_of_living_labour {c L : ℝ} (hc : 0 < c) {v s : ℝ} (hv : 0 < v)
    (hs : 0 ≤ s) (hL : v + s = L) : profitRate c v s < L / c := by
  rw [← hL]; exact profitRate_lt_maxProfitRate hc hv hs

/-- **The falling rate of profit, maximum-rate version** (cf. Marx, *Capital* Vol. III, Part III;
Robinson 1942, *An Essay on Marxian Economics*, ch. 5, argued that a rising rate of surplus value
can offset a rising organic composition, which this version rules out by bounding living labour
per unit of dead labour).  Along any filter, if the ratio of
dead to living labour `c / (v + s)` tends to infinity, the rate of profit tends to zero, whatever
the rate of surplus value does. -/
theorem tendsto_profitRate_zero {β : Type*} {L : Filter β} {c v s : β → ℝ}
    (hc : ∀ n, 0 < c n) (hv : ∀ n, 0 < v n) (hs : ∀ n, 0 ≤ s n)
    (h : Tendsto (fun n => c n / (v n + s n)) L atTop) :
    Tendsto (fun n => profitRate (c n) (v n) (s n)) L (𝓝 0) := by
  have hup : Tendsto (fun n => (c n / (v n + s n))⁻¹) L (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
    (fun n => ?_)
  · exact div_nonneg (hs n) (by linarith [hc n, hv n])
  · rw [inv_div]
    exact (profitRate_lt_maxProfitRate (hc n) (hv n) (hs n)).le

/-- The sequence form of `tendsto_profitRate_zero` (`Filter.atTop` on `ℕ`). -/
theorem tendsto_profitRate_zero_atTop {c v s : ℕ → ℝ}
    (hc : ∀ n, 0 < c n) (hv : ∀ n, 0 < v n) (hs : ∀ n, 0 ≤ s n)
    (h : Tendsto (fun n => c n / (v n + s n)) atTop atTop) :
    Tendsto (fun n => profitRate (c n) (v n) (s n)) atTop (𝓝 0) :=
  tendsto_profitRate_zero hc hv hs h

/-- **The law with a constant rate of surplus value** (Marx, *Capital* Vol. III, ch. 13).  For a
fixed `e > 0`, the rate of profit `e / (1 + q)` is strictly decreasing in the organic
composition `q ≥ 0`. -/
theorem profitRate_strictAntiOn {e : ℝ} (he : 0 < e) :
    StrictAntiOn (fun q : ℝ => e / (1 + q)) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ _ hlt
  have h1 : (0 : ℝ) < 1 + q₁ := by simp only [Set.mem_Ici] at hq₁; linarith
  simp only
  gcongr

/-- The same in terms of capitals: if two capitals have the same rate of surplus value `e > 0`
and the second has the higher organic composition, it has the lower rate of profit. -/
theorem profitRate_lt_of_organicComposition_lt {c v s c' v' s' e : ℝ} (hc : 0 ≤ c)
    (hv : 0 < v) (hv' : 0 < v') (he : 0 < e)
    (hs : rateOfSurplusValue v s = e) (hs' : rateOfSurplusValue v' s' = e)
    (hq : organicComposition c v < organicComposition c' v') :
    profitRate c' v' s' < profitRate c v s := by
  rw [profitRate_eq s' hv'.ne', profitRate_eq s hv.ne', hs, hs']
  exact profitRate_strictAntiOn he (Set.mem_Ici.mpr (div_nonneg hc hv.le))
    (Set.mem_Ici.mpr ((div_nonneg hc hv.le).trans hq.le)) hq

end Grundrisse
