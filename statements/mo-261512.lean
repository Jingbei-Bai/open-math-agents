import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Geometry of the positive definite cone, versus homogenization of elliptic PDEs

Source: https://mathoverflow.net/questions/261512

The original question fixes the standard lattice. Its two-dimensional edit
prescribes a square checkerboard. Serre's answer gives a construction in
dimension two with a freely chosen lattice and raises the corresponding
higher-dimensional question.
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

/-- Negative answers to the three universal realization questions.

In dimension one the phases 1 and 4 give the harmonic mean 8/5, while their
geometric mean is 2.

For the higher-dimensional question take the isotropic phases I and (9/4) I.
In every dimension d ≥ 3, the Hashin–Shtrikman lower bound for an isotropic
effective coefficient at equal volume fractions is 1 + 5d/(8d + 5) > 3/2.
The bound applies to any period lattice. See Milton and Kohn (1988),
https://doi.org/10.1016/0022-5096(88)90001-4.

On the square checkerboard take B = diag(1, 1/10) and A = 4B. In direction
q = (1, 0), the smooth periodic trial function
w(x,y) = cos(2πx) sin(2πy)/(2π) gives energy 51/16 - 12/π² < 2.
The geometric mean is 2B and gives energy 2 in that direction. -/
theorem main :
    (¬ (∀ (d : ℕ), 0 < d → ∀ A B : Tensor d, A.PosDef → B.PosDef →
      HasEqualVolumeRealization (LinearEquiv.refl ℝ (Vec d)) A B)) ∧
    (¬ (∀ (d : ℕ), 3 ≤ d → ∀ A B : Tensor d, A.PosDef → B.PosDef →
      ∃ L : LatticeBasis d, HasEqualVolumeRealization L A B)) ∧
    (¬ (∀ A B : Tensor 2, A.PosDef → B.PosDef →
      HasGeometricMeanAsEffectiveTensor (LinearEquiv.refl ℝ (Vec 2)) checkerboard A B)) := by
  sorry

end OMA.S_mo_261512
