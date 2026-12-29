import Grundrisse.Equilibrium
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two counterexamples that mark the boundary of the theorems

1. **Steedman (1975), "Positive profits with negative surplus value", Economic Journal 85,
   joint production.**  Once a process can produce several commodities,
   labour values defined by `Λ (B - A) = l` can be negative, and surplus value can be negative
   while every price and the uniform profit rate are strictly positive.  So the Fundamental
   Marxian Theorem genuinely depends on single production.

2. **A non-basic commodity.**  The augmented matrix can be productive (so surplus labour is
   positive, by `fmt`) while no strictly positive uniform-rate equilibrium exists.  So the
   uniform-rate reading of "positive profits iff positive exploitation" needs indecomposability,
   which is exactly what the Perron–Frobenius theorem uses.
-/

open Matrix

namespace Grundrisse.Counterexamples

/-! ## Steedman's joint-production example

Rows are commodities, columns are processes.  Process 1 turns 5 units of commodity 1 and one
unit of labour into 6 units of commodity 1 and 1 unit of commodity 2; process 2 turns 10 units
of commodity 2 and one unit of labour into 3 units of commodity 1 and 12 units of commodity 2.
Wages are paid at the end of the period; the real wage per unit of labour is `(1/2, 5/6)`. -/

/-- Input matrix of Steedman's example. -/
def stA : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 10]
/-- Output matrix of Steedman's example. -/
def stB : Matrix (Fin 2) (Fin 2) ℝ := !![6, 3; 1, 12]
/-- Direct labour per unit level of each process. -/
def stL : Fin 2 → ℝ := ![1, 1]
/-- Real wage bundle per unit of labour. -/
noncomputable def stWage : Fin 2 → ℝ := ![1 / 2, 5 / 6]

/-- The joint-production value equations `Λ (B - A) = l` have the unique solution `(-1, 2)`:
commodity 1 has a negative labour value. -/
theorem steedman_values (Λ : Fin 2 → ℝ) (h : Λ ᵥ* (stB - stA) = stL) : Λ = ![-1, 2] := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [stA, stB, stL, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i <;> simp <;> linarith

/-- `(-1, 2)` does solve the value equations. -/
theorem steedman_values_solve : (![-1, 2] : Fin 2 → ℝ) ᵥ* (stB - stA) = stL := by
  funext j
  fin_cases j <;> simp [stA, stB, stL, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Surplus labour per unit of labour is negative: `1 - Λ b = -1/6`. -/
theorem steedman_negative_surplus : (1 : ℝ) - (![-1, 2] : Fin 2 → ℝ) ⬝ᵥ stWage = -1 / 6 := by
  simp [stWage, dotProduct, Fin.sum_univ_two]; norm_num

/-- Yet the prices `p = (1/3, 1)` are strictly positive and support a uniform profit rate of
20% (wages paid at the end of the period): `(1 + 1/5) p A + (p ⬝ b) l = p B`. -/
theorem steedman_positive_profit :
    (∀ i, 0 < (![1 / 3, 1] : Fin 2 → ℝ) i) ∧
      (1 + 1 / 5 : ℝ) • ((![1 / 3, 1] : Fin 2 → ℝ) ᵥ* stA) +
          ((![1 / 3, 1] : Fin 2 → ℝ) ⬝ᵥ stWage) • stL =
        (![1 / 3, 1] : Fin 2 → ℝ) ᵥ* stB := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · funext j
    fin_cases j <;> simp [stA, stB, stL, stWage, vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num

/-- The timing of wages is not what drives the example: with wages **advanced** (paid at the
start of the period), the same prices still give every process a strictly positive profit,
`p A + (p b) l < p B` componentwise, while surplus labour is `-1/6` as before. -/
theorem steedman_positive_profit_advanced (j : Fin 2) :
    ((![1 / 3, 1] : Fin 2 → ℝ) ᵥ* stA) j + ((![1 / 3, 1] : Fin 2 → ℝ) ⬝ᵥ stWage) * stL j <
      ((![1 / 3, 1] : Fin 2 → ℝ) ᵥ* stB) j := by
  fin_cases j <;> simp [stA, stB, stL, stWage, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num

/-! ## A non-basic commodity

Commodity 2 is not used, directly or through wages, in producing commodity 1. -/

/-- Input matrix with a non-basic commodity 2 that is expensive to reproduce. -/
noncomputable def nbA : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 9 / 10]
/-- Direct labour. -/
def nbL : Fin 2 → ℝ := ![1, 1]
/-- Workers consume only commodity 1. -/
noncomputable def nbWage : Fin 2 → ℝ := ![1 / 10, 0]

lemma nbA_nonneg : Nonneg nbA := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [nbA]

lemma nbA_productive : Productive nbA := by
  refine ⟨![1, 1], fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
  fin_cases i <;> simp [nbA, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- The augmented matrix is productive. -/
theorem nonbasic_augmented_productive : Productive (augmented nbA nbWage nbL) := by
  refine ⟨![1, 1], fun i => by fin_cases i <;> norm_num, fun i => ?_⟩
  rw [augmented_mulVec]
  fin_cases i <;> simp [nbA, nbWage, nbL, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

/-- Hence (by the Fundamental Marxian Theorem) surplus labour is positive. -/
theorem nonbasic_surplus_labour_pos : labourValue nbA nbL ⬝ᵥ nbWage < 1 :=
  (fmt nbA_nonneg nbA_productive (fun i => by fin_cases i <;> norm_num [nbWage])
    (fun i => by fin_cases i <;> norm_num [nbL])).mp nonbasic_augmented_productive

/-- But no strictly positive price vector supports a uniform rate of profit. -/
theorem nonbasic_no_equilibrium :
    ¬ ∃ p r, IsEquilibrium (augmented nbA nbWage nbL) p r := by
  rintro ⟨p, r, hp, heq⟩
  have e0 := heq 0
  have e1 := heq 1
  rw [augmented_vecMul] at e0 e1
  simp [nbA, nbWage, nbL, vecMul, dotProduct, Fin.sum_univ_two] at e0 e1
  have h0 := hp 0
  have h1 := hp 1
  -- from sector 1: `(1 + r) * (3/5) = 1`
  have hr : (1 + r) * (3 / 5) = 1 := by
    have : p 0 * ((1 + r) * (3 / 5)) = p 0 * 1 := by linarith
    exact mul_left_cancel₀ h0.ne' this
  -- sector 2 then forces `0 = p 1 / 2 + p 0 / 6`
  nlinarith

end Grundrisse.Counterexamples
