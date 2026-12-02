import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Geometry of the positive definite cone, versus homogenization of elliptic PDEs

Source: https://mathoverflow.net/questions/261512

The question asks for equal-volume realization for arbitrary positive definite
phases with the standard lattice and, in the two-dimensional edit, with a
prescribed square checkerboard. The answer also leaves the existence problem
in dimensions at least three open when the lattice may be chosen freely.
-/

namespace OMA.S_mo_261512

open MeasureTheory
open scoped ContDiff Matrix

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Tensor (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev LatticeBasis (d : ℕ) := Vec d ≃ₗ[ℝ] Vec d

def unitCell (d : ℕ) : Set (Vec d) :=
  Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1)

/-- The first phase in reference coordinates, before applying the lattice basis. -/
def EqualVolumePhase {d : ℕ} (E : Set (Vec d)) : Prop :=
  MeasurableSet E ∧ volume (E ∩ unitCell d) = (1 / 2 : ENNReal) ∧
    ∀ (z : Vec d) (m : Fin d → ℤ), (z + fun i => (m i : ℝ)) ∈ E ↔ z ∈ E

def SmoothPeriodicCorrector {d : ℕ} (L : LatticeBasis d) (w : Vec d → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧
    ∀ (x : Vec d) (m : Fin d → ℤ), w (x + L (fun i => (m i : ℝ))) = w x

noncomputable def gradient {d : ℕ} (w : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun i => fderiv ℝ w x (Pi.single i 1)

noncomputable def quadratic {d : ℕ} (S : Tensor d) (q : Vec d) : ℝ :=
  dotProduct q (S.mulVec q)

/-- Integration on the unit reference cell implements the normalized integral
over its image under L. The corrector and gradient are in physical coordinates. -/
noncomputable def cellEnergy {d : ℕ} (L : LatticeBasis d) (E : Set (Vec d))
    (A B : Tensor d) (q : Vec d) (w : Vec d → ℝ) : ℝ := by
  classical
  exact ∫ z in unitCell d, quadratic (if z ∈ E then A else B) (q + gradient w (L z))

/-- Smooth periodic correctors give the H¹ periodic infimum by periodic
mollification and continuity of the energy in the L² gradient norm. -/
noncomputable def cellMinimum {d : ℕ} (L : LatticeBasis d) (E : Set (Vec d))
    (A B : Tensor d) (q : Vec d) : ℝ :=
  sInf {e : ℝ | ∃ w : Vec d → ℝ, SmoothPeriodicCorrector L w ∧
    cellEnergy L E A B q w = e}

/-- For positive definite A and B, conjugation by A^(-1/2) reduces this
characterization to uniqueness of the positive definite square root. -/
def IsGeometricMean {d : ℕ} (A B G : Tensor d) : Prop :=
  G.PosDef ∧ G * A⁻¹ * G = B

def HasGeometricMeanAsEffectiveTensor {d : ℕ} (L : LatticeBasis d)
    (E : Set (Vec d)) (A B : Tensor d) : Prop :=
  ∃ G : Tensor d, IsGeometricMean A B G ∧
    ∀ q : Vec d, quadratic G q = cellMinimum L E A B q

def HasEqualVolumeRealization {d : ℕ} (L : LatticeBasis d) (A B : Tensor d) : Prop :=
  ∃ E : Set (Vec d), EqualVolumePhase E ∧ HasGeometricMeanAsEffectiveTensor L E A B

/-- The black cells in the square checkerboard with side length 1/2. -/
def checkerboard : Set (Vec 2) :=
  {z | (Int.floor (2 * z 0) + Int.floor (2 * z 1)) % 2 = 0}

theorem main :
    (∀ (d : ℕ), 0 < d → ∀ A B : Tensor d, A.PosDef → B.PosDef →
      HasEqualVolumeRealization (LinearEquiv.refl ℝ (Vec d)) A B) ∧
    (∀ (d : ℕ), 3 ≤ d → ∀ A B : Tensor d, A.PosDef → B.PosDef →
      ∃ L : LatticeBasis d, HasEqualVolumeRealization L A B) ∧
    (∀ A B : Tensor 2, A.PosDef → B.PosDef →
      HasGeometricMeanAsEffectiveTensor (LinearEquiv.refl ℝ (Vec 2)) checkerboard A B) := by
  sorry

end OMA.S_mo_261512
