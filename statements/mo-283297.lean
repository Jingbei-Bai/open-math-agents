import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Solve a fourth-order ODE with variable coefficients

Source: https://mathoverflow.net/questions/283297
Credit: @Jingbei-Bai

The parameter `η` is nonzero because it occurs in the denominator of the
original equation. The other parameters are real. Derivatives at the
endpoints are taken within the closed beam interval. The conclusion gives
the real spectral parameters by a shooting determinant.
-/

namespace OMA.S_mo_283297

open scoped ContDiff Matrix

def beamInterval : Set ℝ := Set.Icc 0 1

noncomputable def derivative (n : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDerivWithin n u beamInterval x

noncomputable def axialCoefficient (α x : ℝ) : ℝ :=
  (1 - x ^ 2) / 2 + α * (1 - x)

/-- The original equation multiplied by `η`, before imposing end conditions. -/
def SolvesBeamODE (η α μ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 4 u beamInterval ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      η * derivative 4 u x -
        derivWithin (fun y => axialCoefficient α y * derivative 1 u y) beamInterval x =
      μ * u x

def ClampedAtLeft (u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ derivative 1 u 0 = 0

def NormalizedSolution (η α μ c₂ c₃ : ℝ) (u : ℝ → ℝ) : Prop :=
  SolvesBeamODE η α μ u ∧ ClampedAtLeft u ∧
    derivative 2 u 0 = c₂ ∧ derivative 3 u 0 = c₃

def Eigenfunction (η α μ : ℝ) (u : ℝ → ℝ) : Prop :=
  SolvesBeamODE η α μ u ∧ ClampedAtLeft u ∧
    derivative 2 u 1 = 0 ∧ derivative 3 u 1 = 0 ∧
    ∃ x ∈ beamInterval, u x ≠ 0

noncomputable def endpointMatrix (v₁ v₂ : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![derivative 2 v₁ 1, derivative 2 v₂ 1;
     derivative 3 v₁ 1, derivative 3 v₂ 1]

theorem main :
    ∀ (η α μ : ℝ), η ≠ 0 →
      ∃ v₁ v₂ : ℝ → ℝ,
        NormalizedSolution η α μ 1 0 v₁ ∧ NormalizedSolution η α μ 0 1 v₂ ∧
        (∀ v, NormalizedSolution η α μ 1 0 v → Set.EqOn v v₁ beamInterval) ∧
        (∀ v, NormalizedSolution η α μ 0 1 v → Set.EqOn v v₂ beamInterval) ∧
        ((∃ u : ℝ → ℝ, Eigenfunction η α μ u) ↔ (endpointMatrix v₁ v₂).det = 0) := by
  sorry

end OMA.S_mo_283297
