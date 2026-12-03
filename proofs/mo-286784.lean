import OMAStatements.S_mo_286784
import Mathlib
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A (W^{2,2}) isometric immersion without a (W^{1,2}) unit normal

The counterexample is a cone over a sphere parametrization with a logarithmic phase
in its second complex coordinate. The normal-plane obstruction follows from the
opposite winding numbers at the two poles. Convolution and a small-energy cube
surface turn a weak unit normal into a continuous unit normal along that surface.
-/

noncomputable section

section PolarGeometry

/-! The polar formula for the unit spherical immersion used in `mo-286784`. -/

open Filter
open scoped BigOperators Topology


namespace OMA.MO286784

abbrev Vector5 := Fin 5 → ℝ

/-- The phase equals `2 * √2 * log (tan (t / 2))` for `0 < t < π`. -/
def phase (t : ℝ) : ℝ :=
  Real.sqrt 2 * (Real.log (1 - Real.cos t) - Real.log (1 + Real.cos t))

theorem phase_eq_tan_half {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi) :
    phase t = 2 * Real.sqrt 2 * Real.log (Real.tan (t / 2)) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hcs : Real.cos t ^ 2 < 1 := by
    nlinarith [sq_pos_of_pos hsin, Real.sin_sq_add_cos_sq t]
  have hm : 0 < 1 - Real.cos t := by nlinarith [sq_nonneg (Real.cos t - 1)]
  have hp : 0 < 1 + Real.cos t := by nlinarith [sq_nonneg (Real.cos t + 1)]
  have hc : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hratio : (1 - Real.cos t) / (1 + Real.cos t) = Real.tan (t / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hp.ne', hc.ne']
    have hdouble : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
      calc
        Real.cos t = Real.cos (2 * (t / 2)) := congrArg Real.cos (by ring)
        _ = _ := Real.cos_two_mul (t / 2)
    rw [hdouble]
    linear_combination (-2 * Real.cos (t / 2) ^ 2) * Real.sin_sq_add_cos_sq (t / 2)
  rw [phase, ← Real.log_div hm.ne' hp.ne', hratio, Real.log_pow]
  push_cast
  ring

theorem hasDerivAt_phase {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi) :
    HasDerivAt phase (2 * Real.sqrt 2 / Real.sin t) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hcs : Real.cos t ^ 2 < 1 := by
    nlinarith [sq_pos_of_pos hs, Real.sin_sq_add_cos_sq t]
  have hm : 0 < 1 - Real.cos t := by nlinarith [sq_nonneg (Real.cos t - 1)]
  have hp : 0 < 1 + Real.cos t := by nlinarith [sq_nonneg (Real.cos t + 1)]
  have hminus : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1 <;>
      first | rfl | simp only [zero_sub, neg_neg]
  have hplus : HasDerivAt (fun x : ℝ => 1 + Real.cos x) (-Real.sin t) t := by
    exact (Real.hasDerivAt_cos t).const_add 1
  have hratio :
      Real.sin t / (1 - Real.cos t) - (-Real.sin t) / (1 + Real.cos t) =
        2 / Real.sin t := by
    field_simp [hs.ne', hm.ne', hp.ne']
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hslope : Real.sqrt 2 * ((1 - Real.cos t)⁻¹ * Real.sin t -
      (1 + Real.cos t)⁻¹ * (-Real.sin t)) = 2 * Real.sqrt 2 / Real.sin t := by
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, hratio]
    ring
  convert (((Real.hasDerivAt_log hm.ne').comp t hminus).sub
    ((Real.hasDerivAt_log hp.ne').comp t hplus)).const_mul (Real.sqrt 2) using 1 <;>
    first | rfl | simp only [hslope]

def rotCos (θ a b : ℝ) : ℝ := a * Real.cos θ - b * Real.sin θ

def rotSin (θ a b : ℝ) : ℝ := a * Real.sin θ + b * Real.cos θ

def pack (θ ψ a b c d h : ℝ) : Vector5 :=
  ![rotCos θ a b, rotSin θ a b, rotCos ψ c d, rotSin ψ c d, h]

def dot (v w : Vector5) : ℝ := ∑ i, v i * w i

private theorem dot_pack (θ ψ a b c d h A B C D H : ℝ) :
    dot (pack θ ψ a b c d h) (pack θ ψ A B C D H) =
      a * A + b * B + c * C + d * D + h * H := by
  calc
    _ = (a * A + b * B) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
        (c * C + d * D) * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) + h * H := by
      simp [dot, pack, rotCos, rotSin, Fin.sum_univ_succ,
        -Real.cos_sq_add_sin_sq, -Real.sin_sq_add_cos_sq]
      ring
    _ = _ := by
      rw [Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]
      ring

def polarSphere (t θ : ℝ) : Vector5 :=
  let s := Real.sin t
  let c := Real.cos t
  let z := Real.sqrt 3
  pack θ (2 * θ + phase t) (Real.sqrt 2 * s / z) (s * c / z)
    ((s ^ 2 / 2) / z) 0 (1 - s ^ 2 / 2)

def polarMeridian (t θ : ℝ) : Vector5 :=
  let s := Real.sin t
  let c := Real.cos t
  let z := Real.sqrt 3
  pack θ (2 * θ + phase t) (Real.sqrt 2 * c / z) ((c * c - s * s) / z)
    (s * c / z) (Real.sqrt 2 * s / z) (-s * c)

def polarLongitude (t θ : ℝ) : Vector5 :=
  let s := Real.sin t
  let c := Real.cos t
  let z := Real.sqrt 3
  pack θ (2 * θ + phase t) (-(s * c) / z) (Real.sqrt 2 * s / z)
    0 (s ^ 2 / z) 0

def polarUnitLongitude (t θ : ℝ) : Vector5 :=
  let s := Real.sin t
  let c := Real.cos t
  let z := Real.sqrt 3
  pack θ (2 * θ + phase t) (-c / z) (Real.sqrt 2 / z) 0 (s / z) 0

theorem polarLongitude_eq_sin_mul (t θ : ℝ) :
    polarLongitude t θ = fun i => Real.sin t * polarUnitLongitude t θ i := by
  funext i
  fin_cases i <;> simp [polarLongitude, polarUnitLongitude, pack, rotCos, rotSin] <;> ring

private theorem hasDerivAt_rotCos {p a b : ℝ → ℝ} {p' a' b' t : ℝ}
    (hp : HasDerivAt p p' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun x => rotCos (p x) (a x) (b x))
      (rotCos (p t) (a' - b t * p') (b' + a t * p')) t := by
  convert (ha.mul ((Real.hasDerivAt_cos (p t)).comp t hp)).sub
    (hb.mul ((Real.hasDerivAt_sin (p t)).comp t hp)) using 1
  all_goals first
    | rfl
    | simp only [rotCos, Function.comp_def]
      ring

private theorem hasDerivAt_rotSin {p a b : ℝ → ℝ} {p' a' b' t : ℝ}
    (hp : HasDerivAt p p' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun x => rotSin (p x) (a x) (b x))
      (rotSin (p t) (a' - b t * p') (b' + a t * p')) t := by
  convert (ha.mul ((Real.hasDerivAt_sin (p t)).comp t hp)).add
    (hb.mul ((Real.hasDerivAt_cos (p t)).comp t hp)) using 1
  all_goals first
    | rfl
    | simp only [rotSin, Function.comp_def]
      ring

private theorem hasDerivAt_pack {p q a b c d h : ℝ → ℝ} {p' q' a' b' c' d' h' t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t)
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun x => pack (p x) (q x) (a x) (b x) (c x) (d x) (h x))
      (pack (p t) (q t) (a' - b t * p') (b' + a t * p')
        (c' - d t * q') (d' + c t * q') h') t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [pack] using hasDerivAt_rotCos hp ha hb
  · simpa [pack] using hasDerivAt_rotSin hp ha hb
  · simpa [pack] using hasDerivAt_rotCos hq hc hd
  · simpa [pack] using hasDerivAt_rotSin hq hc hd
  · simpa [pack] using hh

theorem hasDerivAt_polarSphere_longitude (t θ : ℝ) :
    HasDerivAt (polarSphere t) (polarLongitude t θ) θ := by
  have hψ : HasDerivAt (fun x => 2 * x + phase t) 2 θ := by
    simpa using ((hasDerivAt_id θ).const_mul (2 : ℝ)).add_const (phase t)
  have harm : (Real.sin t ^ 2 / 2 / Real.sqrt 3) * 2 =
      Real.sin t ^ 2 / Real.sqrt 3 := by ring
  have h := hasDerivAt_pack (hasDerivAt_id θ) hψ
      (hasDerivAt_const θ (Real.sqrt 2 * Real.sin t / Real.sqrt 3))
      (hasDerivAt_const θ (Real.sin t * Real.cos t / Real.sqrt 3))
      (hasDerivAt_const θ (Real.sin t ^ 2 / 2 / Real.sqrt 3))
      (hasDerivAt_const θ (0 : ℝ)) (hasDerivAt_const θ (1 - Real.sin t ^ 2 / 2))
  simp only [id_eq, mul_one, zero_sub, zero_mul, sub_zero, zero_add] at h
  rw [harm] at h
  unfold polarSphere polarLongitude
  simpa only [neg_div] using h

theorem hasDerivAt_polarSphere_meridian {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi)
    (θ : ℝ) : HasDerivAt (fun x => polarSphere x θ) (polarMeridian t θ) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hz : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have ha := ((Real.hasDerivAt_sin t).const_mul (Real.sqrt 2)).div_const (Real.sqrt 3)
  have hb : HasDerivAt (fun x => Real.sin x * Real.cos x / Real.sqrt 3)
      ((Real.cos t * Real.cos t - Real.sin t * Real.sin t) / Real.sqrt 3) t := by
    convert ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).div_const (Real.sqrt 3)
      using 1 <;> first | rfl | ring
  have hc : HasDerivAt (fun x => Real.sin x ^ 2 / 2 / Real.sqrt 3)
      (Real.sin t * Real.cos t / Real.sqrt 3) t := by
    convert (((Real.hasDerivAt_sin t).pow 2).div_const 2).div_const (Real.sqrt 3)
      using 1 <;> first | rfl | ring
  have hh : HasDerivAt (fun x => 1 - Real.sin x ^ 2 / 2) (-Real.sin t * Real.cos t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (((Real.hasDerivAt_sin t).pow 2).div_const 2)
      using 1 <;> first | rfl | ring
  have harm : Real.sin t ^ 2 / 2 / Real.sqrt 3 * (2 * Real.sqrt 2 / Real.sin t) =
      Real.sqrt 2 * Real.sin t / Real.sqrt 3 := by
    field_simp [hz.ne', hs.ne']
  simpa only [polarSphere, polarMeridian, mul_zero, sub_zero, add_zero, zero_mul,
    zero_add, harm] using
    hasDerivAt_pack (hasDerivAt_const t θ) ((hasDerivAt_phase ht htπ).const_add (2 * θ))
      ha hb hc (hasDerivAt_const t (0 : ℝ)) hh

private theorem mul_div_sqrt_three (a b : ℝ) :
    (a / Real.sqrt 3) * (b / Real.sqrt 3) = (a * b) / 3 := by
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]

private theorem mul_sqrt_two_pair (a b : ℝ) :
    (Real.sqrt 2 * a) * (Real.sqrt 2 * b) = 2 * a * b := by
  calc
    _ = Real.sqrt 2 ^ 2 * a * b := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

theorem polarSphere_unit (t θ : ℝ) : dot (polarSphere t θ) (polarSphere t θ) = 1 := by
  simp only [polarSphere, dot_pack, mul_div_sqrt_three, mul_sqrt_two_pair, mul_zero, add_zero]
  linear_combination (Real.sin t ^ 2 / 3) * Real.sin_sq_add_cos_sq t

theorem polarSphere_meridian_orthogonal (t θ : ℝ) :
    dot (polarSphere t θ) (polarMeridian t θ) = 0 := by
  simp only [polarSphere, polarMeridian, dot_pack, mul_div_sqrt_three, mul_sqrt_two_pair,
    zero_mul, add_zero]
  linear_combination (Real.sin t * Real.cos t / 3) * Real.sin_sq_add_cos_sq t

theorem polarSphere_longitude_orthogonal (t θ : ℝ) :
    dot (polarSphere t θ) (polarLongitude t θ) = 0 := by
  simp only [polarSphere, polarLongitude, dot_pack, mul_div_sqrt_three, mul_zero, zero_mul,
    add_zero]
  ring

theorem polarMeridian_unit (t θ : ℝ) :
    dot (polarMeridian t θ) (polarMeridian t θ) = 1 := by
  simp only [polarMeridian, dot_pack, mul_div_sqrt_three, mul_sqrt_two_pair]
  linear_combination ((Real.sin t ^ 2 + Real.cos t ^ 2 + 3) / 3) * Real.sin_sq_add_cos_sq t

theorem polarLongitude_norm (t θ : ℝ) :
    dot (polarLongitude t θ) (polarLongitude t θ) = Real.sin t ^ 2 := by
  simp only [polarLongitude, dot_pack, mul_div_sqrt_three, mul_sqrt_two_pair, mul_zero,
    add_zero]
  linear_combination (Real.sin t ^ 2 / 3) * Real.sin_sq_add_cos_sq t

theorem polarMeridian_longitude_orthogonal (t θ : ℝ) :
    dot (polarMeridian t θ) (polarLongitude t θ) = 0 := by
  simp only [polarMeridian, polarLongitude, dot_pack, mul_div_sqrt_three, mul_zero, add_zero]
  ring

theorem polarMetric {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi) (θ : ℝ) :
    let U := deriv (fun x => polarSphere x θ) t
    let V := deriv (polarSphere t) θ
    dot U U = 1 ∧ dot U V = 0 ∧ dot V V = Real.sin t ^ 2 := by
  dsimp only
  rw [(hasDerivAt_polarSphere_meridian ht htπ θ).deriv,
    (hasDerivAt_polarSphere_longitude t θ).deriv]
  exact ⟨polarMeridian_unit t θ, polarMeridian_longitude_orthogonal t θ,
    polarLongitude_norm t θ⟩

def polarCone (r t θ : ℝ) : Vector5 := r • polarSphere t θ

abbrev Vector3 := Fin 3 → ℝ

def polarDomain (r t θ : ℝ) : Vector3 :=
  ![r * Real.sin t * Real.cos θ, r * Real.sin t * Real.sin θ, r * Real.cos t]

def radius (x : Vector3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

theorem radius_polarDomain {r : ℝ} (hr : 0 ≤ r) (t θ : ℝ) :
    radius (polarDomain r t θ) = r := by
  have h : (r * Real.sin t * Real.cos θ) ^ 2 + (r * Real.sin t * Real.sin θ) ^ 2 +
      (r * Real.cos t) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (Real.sin t ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + Real.cos t ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]
  change Real.sqrt ((r * Real.sin t * Real.cos θ) ^ 2 +
    (r * Real.sin t * Real.sin θ) ^ 2 + (r * Real.cos t) ^ 2) = r
  rw [h, Real.sqrt_sq hr]

/-- The same cone in Cartesian coordinates. The value at the origin is zero. -/
def cartesianCone (x : Vector3) : Vector5 :=
  let r := radius x
  let u := x 0 / r
  let v := x 1 / r
  let c := x 2 / r
  let phaseAt := Real.sqrt 2 * (Real.log (1 - c) - Real.log (1 + c))
  let z := Real.sqrt 3
  ![r * ((Real.sqrt 2 * u - c * v) / z), r * ((Real.sqrt 2 * v + c * u) / z),
    r * rotCos phaseAt (((u ^ 2 - v ^ 2) / 2) / z) (u * v / z),
    r * rotSin phaseAt (((u ^ 2 - v ^ 2) / 2) / z) (u * v / z),
    r * (1 - (u ^ 2 + v ^ 2) / 2)]

theorem cartesianCone_zero : cartesianCone 0 = 0 := by
  funext i
  fin_cases i <;> simp [cartesianCone, radius]

theorem cartesianCone_polarDomain {r : ℝ} (hr : 0 < r) (t θ : ℝ) :
    cartesianCone (polarDomain r t θ) = polarCone r t θ := by
  have h0 : polarDomain r t θ 0 / r = Real.sin t * Real.cos θ := by
    change r * Real.sin t * Real.cos θ / r = _
    field_simp [hr.ne']
  have h1 : polarDomain r t θ 1 / r = Real.sin t * Real.sin θ := by
    change r * Real.sin t * Real.sin θ / r = _
    field_simp [hr.ne']
  have h2 : polarDomain r t θ 2 / r = Real.cos t := by
    change r * Real.cos t / r = _
    field_simp [hr.ne']
  have hsq : (Real.sin t * Real.cos θ) ^ 2 + (Real.sin t * Real.sin θ) ^ 2 = Real.sin t ^ 2 := by
    linear_combination Real.sin t ^ 2 * Real.cos_sq_add_sin_sq θ
  funext i
  simp only [cartesianCone, radius_polarDomain hr.le, h0, h1, h2, hsq, phase,
    polarCone, Pi.smul_apply, smul_eq_mul, polarSphere, pack]
  fin_cases i <;> simp [hr.ne', rotCos, rotSin, Real.cos_add, Real.sin_add,
    Real.cos_two_mul', Real.sin_two_mul] <;> ring

theorem cartesianCone_contDiffAt {x : Vector3} (hx : 0 < x 0 ^ 2 + x 1 ^ 2) :
    ContDiffAt ℝ ⊤ cartesianCone x := by
  have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  have hr : 0 < radius x := Real.sqrt_pos.2 hsum
  have hrSq : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt hsum.le
  have hm : 1 - x 2 / radius x ≠ 0 := by
    intro he
    have hq : x 2 / radius x = 1 := by linarith
    have heq : x 2 = radius x := by simpa using (div_eq_iff hr.ne').mp hq
    rw [heq] at hrSq
    linarith
  have hp : 1 + x 2 / radius x ≠ 0 := by
    intro he
    have hq : x 2 / radius x = -1 := by linarith
    have heq : x 2 = -radius x := by simpa using (div_eq_iff hr.ne').mp hq
    rw [heq] at hrSq
    nlinarith
  have hrDiff : ContDiffAt ℝ ⊤ radius x := by
    unfold radius
    fun_prop (discharger := exact hsum.ne')
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [cartesianCone, rotCos, rotSin] <;>
    fun_prop (discharger := first | exact hr.ne' | exact hm | exact hp)

theorem hasDerivAt_cone_radial (r t θ : ℝ) :
    HasDerivAt (fun x => polarCone x t θ) (polarSphere t θ) r := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa [polarCone, smul_eq_mul] using (hasDerivAt_id r).mul_const (polarSphere t θ i)

theorem hasDerivAt_cone_meridian (r : ℝ) {t : ℝ}
    (ht : 0 < t) (htπ : t < Real.pi) (θ : ℝ) :
    HasDerivAt (fun x => polarCone r x θ) (r • polarMeridian t θ) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := hasDerivAt_pi.mp (hasDerivAt_polarSphere_meridian ht htπ θ) i
  simpa [polarCone, smul_eq_mul] using h.const_mul r

theorem hasDerivAt_cone_longitude (r t θ : ℝ) :
    HasDerivAt (fun x => polarCone r t x) (r • polarLongitude t θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := hasDerivAt_pi.mp (hasDerivAt_polarSphere_longitude t θ) i
  simpa [polarCone, smul_eq_mul] using h.const_mul r

theorem dot_smul_left (r : ℝ) (v w : Vector5) : dot (r • v) w = r * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot_smul_right (r : ℝ) (v w : Vector5) : dot v (r • w) = r * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem dot_comm (v w : Vector5) : dot v w = dot w v := by
  simp only [dot, mul_comm]

theorem polarUnitLongitude_unit (t θ : ℝ) :
    dot (polarUnitLongitude t θ) (polarUnitLongitude t θ) = 1 := by
  simp only [polarUnitLongitude, dot_pack, mul_div_sqrt_three, mul_zero, add_zero]
  linear_combination (Real.sin_sq_add_cos_sq t + Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))) / 3

theorem polarSphere_unitLongitude_orthogonal (t θ : ℝ) :
    dot (polarSphere t θ) (polarUnitLongitude t θ) = 0 := by
  simp only [polarSphere, polarUnitLongitude, dot_pack, mul_div_sqrt_three, mul_zero, zero_mul,
    add_zero]
  ring

theorem polarMeridian_unitLongitude_orthogonal (t θ : ℝ) :
    dot (polarMeridian t θ) (polarUnitLongitude t θ) = 0 := by
  simp only [polarMeridian, polarUnitLongitude, dot_pack, mul_div_sqrt_three, mul_zero, add_zero]
  ring

/-- The Gram matrix of the actual three polar-coordinate derivatives of the cone. -/
theorem polarConeMetric (r : ℝ) {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi) (θ : ℝ) :
    let R := deriv (fun x => polarCone x t θ) r
    let T := deriv (fun x => polarCone r x θ) t
    let Θ := deriv (fun x => polarCone r t x) θ
    dot R R = 1 ∧ dot R T = 0 ∧ dot R Θ = 0 ∧
      dot T T = r ^ 2 ∧ dot T Θ = 0 ∧ dot Θ Θ = r ^ 2 * Real.sin t ^ 2 := by
  dsimp only
  rw [(hasDerivAt_cone_radial r t θ).deriv,
    (hasDerivAt_cone_meridian r ht htπ θ).deriv, (hasDerivAt_cone_longitude r t θ).deriv]
  simp [dot_smul_left, dot_smul_right, polarSphere_unit, polarSphere_meridian_orthogonal,
    polarSphere_longitude_orthogonal, polarMeridian_unit, polarMeridian_longitude_orthogonal,
    polarLongitude_norm, pow_two, mul_assoc]

/-- The radial and two unit tangent directions along the meridian, projected onto
the first complex and the real coordinates, with the first two rows scaled by `√3`. -/
def meridianProjection (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 3 * polarSphere t 0 0, Real.sqrt 3 * polarMeridian t 0 0,
      Real.sqrt 3 * polarUnitLongitude t 0 0;
    Real.sqrt 3 * polarSphere t 0 1, Real.sqrt 3 * polarMeridian t 0 1,
      Real.sqrt 3 * polarUnitLongitude t 0 1;
    polarSphere t 0 4, polarMeridian t 0 4, polarUnitLongitude t 0 4]

theorem meridianProjection_det (t : ℝ) :
    (meridianProjection t).det = Real.cos t * (3 - Real.sin t ^ 2 / 2) := by
  have hz : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne'
  have scale (a : ℝ) : Real.sqrt 3 * (a / Real.sqrt 3) = a := by field_simp
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [meridianProjection, Matrix.det_fin_three]
  simp [polarSphere, polarMeridian, polarUnitLongitude, pack, rotCos, rotSin, scale]
  linear_combination (Real.cos t * (1 + Real.sin t ^ 2 / 2)) *
    (Real.sin_sq_add_cos_sq t + h2)

theorem meridianProjection_det_north : (meridianProjection 0).det = 3 := by
  simp [meridianProjection_det]

theorem meridianProjection_det_south : (meridianProjection Real.pi).det = -3 := by
  simp [meridianProjection_det]

/-- Rotation with weight one on the first plane and weight two on the second plane. -/
def targetRotate (θ : ℝ) (v : Vector5) : Vector5 :=
  pack θ (2 * θ) (v 0) (v 1) (v 2) (v 3) (v 4)

theorem continuous_targetRotate : Continuous (fun p : ℝ × Vector5 => targetRotate p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [targetRotate, pack, rotCos, rotSin] <;> fun_prop

private theorem targetRotate_pack (α θ ψ a b c d h : ℝ) :
    targetRotate α (pack θ ψ a b c d h) = pack (α + θ) (2 * α + ψ) a b c d h := by
  funext i
  fin_cases i <;> simp [targetRotate, pack, rotCos, rotSin, Real.cos_add, Real.sin_add] <;> ring

theorem targetRotate_polarSphere (t θ : ℝ) :
    targetRotate θ (polarSphere t 0) = polarSphere t θ := by
  simp [polarSphere, targetRotate_pack]

theorem targetRotate_polarMeridian (t θ : ℝ) :
    targetRotate θ (polarMeridian t 0) = polarMeridian t θ := by
  simp [polarMeridian, targetRotate_pack]

theorem targetRotate_polarUnitLongitude (t θ : ℝ) :
    targetRotate θ (polarUnitLongitude t 0) = polarUnitLongitude t θ := by
  simp [polarUnitLongitude, targetRotate_pack]

theorem dot_targetRotate_neg (θ : ℝ) (v w : Vector5) :
    dot (targetRotate (-θ) v) w = dot v (targetRotate θ w) := by
  have heq : 2 * (-θ) = -(2 * θ) := by ring
  simp [dot, targetRotate, pack, rotCos, rotSin, Fin.sum_univ_succ, heq]
  ring

theorem dot_targetRotate_self (θ : ℝ) (v : Vector5) :
    dot (targetRotate θ v) (targetRotate θ v) = dot v v := by
  rw [targetRotate, dot_pack]
  simp [dot, Fin.sum_univ_succ, add_assoc]

private theorem continuousAt_mul_zero_of_abs_le_one {a b : ℝ → ℝ} {t : ℝ}
    (ha : ContinuousAt a t) (hz : a t = 0) (hb : ∀ x, |b x| ≤ 1) :
    ContinuousAt (fun x => a x * b x) t := by
  change Tendsto (fun x => a x * b x) (𝓝 t) (𝓝 (a t * b t))
  rw [hz, zero_mul]
  have hnorm : Tendsto (fun x => ‖a x‖) (𝓝 t) (𝓝 0) := by
    simpa only [ContinuousAt, hz, norm_zero] using ha.norm
  refine squeeze_zero_norm (fun x => ?_) hnorm
  simpa only [Real.norm_eq_abs, abs_mul] using mul_le_of_le_one_right (abs_nonneg (a x)) (hb x)

private theorem continuousOn_weighted_oscillation {a b : ℝ → ℝ} (ha : Continuous a)
    (ha0 : a 0 = 0) (haπ : a Real.pi = 0) (hb : ∀ x, |b x| ≤ 1)
    (hDiff : ∀ t ∈ Set.Ioo 0 Real.pi, ContinuousAt b t) :
    ContinuousOn (fun t => a t * b t) (Set.Icc 0 Real.pi) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    exact (continuousAt_mul_zero_of_abs_le_one ha.continuousAt ha0 hb).continuousWithinAt
  rcases eq_or_lt_of_le ht.2 with hπ | hπ
  · subst t
    exact (continuousAt_mul_zero_of_abs_le_one ha.continuousAt haπ hb).continuousWithinAt
  exact (ha.continuousAt.mul (hDiff t ⟨h, hπ⟩)).continuousWithinAt

private theorem continuousOn_weighted_phase_cos {a : ℝ → ℝ} (ha : Continuous a)
    (ha0 : a 0 = 0) (haπ : a Real.pi = 0) :
    ContinuousOn (fun t => a t * Real.cos (phase t)) (Set.Icc 0 Real.pi) := by
  apply continuousOn_weighted_oscillation ha ha0 haπ (fun t => abs_le.2 ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  intro t ht
  exact Real.continuous_cos.continuousAt.comp (hasDerivAt_phase ht.1 ht.2).continuousAt

private theorem continuousOn_weighted_phase_sin {a : ℝ → ℝ} (ha : Continuous a)
    (ha0 : a 0 = 0) (haπ : a Real.pi = 0) :
    ContinuousOn (fun t => a t * Real.sin (phase t)) (Set.Icc 0 Real.pi) := by
  apply continuousOn_weighted_oscillation ha ha0 haπ (fun t => abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  intro t ht
  exact Real.continuous_sin.continuousAt.comp (hasDerivAt_phase ht.1 ht.2).continuousAt

private theorem continuousOn_pack_meridian {a b c d h : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hh : Continuous h)
    (hc0 : c 0 = 0) (hcπ : c Real.pi = 0) (hd0 : d 0 = 0) (hdπ : d Real.pi = 0) :
    ContinuousOn (fun t => pack 0 (phase t) (a t) (b t) (c t) (d t) (h t)) (Set.Icc 0 Real.pi) := by
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · simpa [pack, rotCos] using ha.continuousOn (s := Set.Icc 0 Real.pi)
  · simpa [pack, rotSin] using hb.continuousOn (s := Set.Icc 0 Real.pi)
  · convert (continuousOn_weighted_phase_cos hc hc0 hcπ).sub
      (continuousOn_weighted_phase_sin hd hd0 hdπ) using 1
    rfl
  · convert (continuousOn_weighted_phase_sin hc hc0 hcπ).add
      (continuousOn_weighted_phase_cos hd hd0 hdπ) using 1
    rfl
  · simpa [pack] using hh.continuousOn (s := Set.Icc 0 Real.pi)

theorem continuousOn_polarSphere_meridian :
    ContinuousOn (fun t => polarSphere t 0) (Set.Icc 0 Real.pi) := by
  simpa only [polarSphere, mul_zero, zero_add] using
    (continuousOn_pack_meridian
      (a := fun t => Real.sqrt 2 * Real.sin t / Real.sqrt 3)
      (b := fun t => Real.sin t * Real.cos t / Real.sqrt 3)
      (c := fun t => Real.sin t ^ 2 / 2 / Real.sqrt 3) (d := fun _ => 0)
      (h := fun t => 1 - Real.sin t ^ 2 / 2)
      (by fun_prop) (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
      (by simp) (by simp) rfl rfl)

theorem continuousOn_polarMeridian_meridian :
    ContinuousOn (fun t => polarMeridian t 0) (Set.Icc 0 Real.pi) := by
  simpa only [polarMeridian, mul_zero, zero_add] using
    (continuousOn_pack_meridian
      (a := fun t => Real.sqrt 2 * Real.cos t / Real.sqrt 3)
      (b := fun t => (Real.cos t * Real.cos t - Real.sin t * Real.sin t) / Real.sqrt 3)
      (c := fun t => Real.sin t * Real.cos t / Real.sqrt 3)
      (d := fun t => Real.sqrt 2 * Real.sin t / Real.sqrt 3) (h := fun t => -Real.sin t * Real.cos t)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by simp) (by simp) (by simp) (by simp))

theorem continuousOn_polarUnitLongitude_meridian :
    ContinuousOn (fun t => polarUnitLongitude t 0) (Set.Icc 0 Real.pi) := by
  simpa only [polarUnitLongitude, mul_zero, zero_add] using
    (continuousOn_pack_meridian
      (a := fun t => -Real.cos t / Real.sqrt 3) (b := fun _ => Real.sqrt 2 / Real.sqrt 3)
      (c := fun _ => 0) (d := fun t => Real.sin t / Real.sqrt 3) (h := fun _ => 0)
      (by fun_prop) continuous_const continuous_const (by fun_prop) continuous_const
      rfl rfl (by simp) (by simp))

theorem polarSphere_north (θ : ℝ) : polarSphere 0 θ = Pi.single 4 1 := by
  funext i
  fin_cases i <;> simp [polarSphere, pack, rotCos, rotSin]

theorem polarSphere_south (θ : ℝ) : polarSphere Real.pi θ = Pi.single 4 1 := by
  funext i
  fin_cases i <;> simp [polarSphere, pack, rotCos, rotSin]

end OMA.MO286784

end PolarGeometry

section Winding

/-! The winding obstruction for the meridional cylinder in `mo-286784`. -/


namespace OMA.MO286784

private def expCover (z : ℂ) : {z : ℂ // z ≠ 0} :=
  ⟨Complex.exp z, Complex.exp_ne_zero z⟩

private theorem expCover_isCoveringMap : IsCoveringMap expCover :=
  Complex.isCoveringMap_exp

def fullTurn : ℂ := 2 * (Real.pi : ℂ) * Complex.I

def linearLift (turns : ℤ) (z : ℂ) (s : unitInterval) : ℂ :=
  z + (turns : ℂ) * fullTurn * ((s : ℝ) : ℂ)

private theorem constant_of_exponential_one {f : unitInterval → ℂ} (hf : Continuous f)
    (hexp : ∀ t, Complex.exp (f t) = 1) (s t : unitInterval) : f s = f t := by
  apply expCover_isCoveringMap.const_of_comp hf _ s t
  intro a b
  exact Subtype.ext ((hexp a).trans (hexp b).symm)

/-- A cylinder through nonzero complex numbers preserves the winding of its loops. -/
theorem equal_endpoint_turns (u : unitInterval × unitInterval → ℂ) (hu : Continuous u)
    (hne : ∀ p, u p ≠ 0) (hloop : ∀ t, u (t, 0) = u (t, 1))
    (startTurns endTurns : ℤ) (a b : ℂ)
    (hstart : ∀ s, u (0, s) = Complex.exp (linearLift startTurns a s))
    (hend : ∀ s, u (1, s) = Complex.exp (linearLift endTurns b s)) :
    startTurns = endTurns := by
  let cylinder : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨u p, hne p⟩, hu.subtype_mk hne⟩
  let bottom : C(unitInterval, ℂ) := ⟨linearLift startTurns a, by unfold linearLift; fun_prop⟩
  have hbottom : ∀ s, cylinder (0, s) = expCover (bottom s) := by
    intro s
    exact Subtype.ext (hstart s)
  let lift := expCover_isCoveringMap.liftHomotopy cylinder bottom hbottom
  have hlift (p : unitInterval × unitInterval) : Complex.exp (lift p) = u p :=
    congrArg Subtype.val
      (congrFun (expCover_isCoveringMap.liftHomotopy_lifts cylinder bottom hbottom) p)
  have hlift_start (s : unitInterval) : lift (0, s) = linearLift startTurns a s :=
    expCover_isCoveringMap.liftHomotopy_zero cylinder bottom hbottom s
  have hlift_cont : Continuous lift := lift.continuous
  let span (t : unitInterval) := lift (t, 1) - lift (t, 0)
  have hspan : Continuous span := by unfold span; fun_prop
  have hspan_exp (t : unitInterval) : Complex.exp (span t) = 1 := by
    change Complex.exp (lift (t, 1) - lift (t, 0)) = 1
    rw [Complex.exp_sub, hlift, hlift, ← hloop, div_self (hne (t, 0))]
  have hspan_eq := constant_of_exponential_one hspan hspan_exp 1 0
  have hstart_span : span 0 = (startTurns : ℂ) * fullTurn := by
    simp [span, hlift_start, linearLift]
  let diff (s : unitInterval) := lift (1, s) - linearLift endTurns b s
  have hdiff : Continuous diff := by unfold diff linearLift; fun_prop
  have hdiff_exp (s : unitInterval) : Complex.exp (diff s) = 1 := by
    change Complex.exp (lift (1, s) - linearLift endTurns b s) = 1
    rw [Complex.exp_sub, hlift, hend, div_self (Complex.exp_ne_zero _)]
  have hdiff_eq := constant_of_exponential_one hdiff hdiff_exp 1 0
  have hend_span : span 1 = (endTurns : ℂ) * fullTurn := by
    simp [diff, linearLift] at hdiff_eq
    dsimp [span]
    linear_combination hdiff_eq
  have hturn : fullTurn ≠ 0 := by
    unfold fullTurn
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h := mul_right_cancel₀ hturn (hstart_span.symm.trans (hspan_eq.symm.trans hend_span))
  exact_mod_cast h

end OMA.MO286784

end Winding

section Reduction

/-! Reduction of the stated completion problem to a unit normal on the Euclidean three-ball. -/

open MeasureTheory
open scoped BigOperators


namespace OMA.MO286784

open OMA.S_mo_286784

abbrev Jacobian := Coordinates 3 → Matrix (Fin 5) (Fin 3) ℝ

private theorem disk_subset_sup_ball : disk 3 ⊆ Metric.ball (0 : Coordinates 3) 2 := by
  intro x hx
  change (∑ i, x i ^ 2) < 1 at hx
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    have hle : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  exact hnorm.trans_lt (by norm_num)

instance finiteMeasure_disk_three : IsFiniteMeasure (volume.restrict (disk 3)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (disk_subset_sup_ball.trans Metric.ball_subset_closedBall)).trans_lt
    (isCompact_closedBall (0 : Coordinates 3) 2).measure_lt_top

/-- An inverse-distance bound is square integrable on the three-dimensional unit disk. -/
theorem memLp_two_of_inverse_norm_bound {f : Coordinates 3 → ℝ} {C : ℝ}
    (hmeas : AEStronglyMeasurable f (volume.restrict (disk 3)))
    (hbound : ∀ᵐ x ∂(volume.restrict (disk 3)), ‖f x‖ ≤ C * ‖x‖⁻¹) :
    MemLp f 2 (volume.restrict (disk 3)) := by
  let majorant (x : Coordinates 3) : ℝ := ‖x‖ ^ (-(2 : ℝ))
  have hMajorMeas : AEStronglyMeasurable majorant volume := by
    apply Measurable.aestronglyMeasurable
    unfold majorant
    fun_prop
  have hMajor : IntegrableOn majorant (Metric.ball (0 : Coordinates 3) 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) ?_ ?_ ?_ hMajorMeas
    · norm_num [Coordinates]
    · norm_num [Coordinates]
    · exact Filter.Eventually.of_forall (fun x => by
        change ‖‖x‖ ^ (-(2 : ℝ))‖ ≤ 1 * ‖x‖ ^ (-(2 : ℝ))
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul])
  apply (integrable_norm_rpow_iff hmeas (by simp) (by simp)).mp
  have hSquareMeas : AEStronglyMeasurable (fun x => ‖f x‖ ^ (2 : ℝ))
      (volume.restrict (disk 3)) := by
    simp only [Real.rpow_two]
    exact hmeas.norm.pow 2
  have hInt := ((hMajor.mono_set disk_subset_sup_ball).const_mul (C ^ 2)).mono' hSquareMeas
  simp only [ENNReal.toReal_ofNat]
  apply hInt
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two]
  unfold majorant
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two, ← inv_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

def HasWeakUnitNormal (J : Jacobian) : Prop :=
  ∃ n : Coordinates 3 → Coordinates 5,
    (∀ a, W12 (fun x => n x a)) ∧
    ∀ᵐ x ∂(volume.restrict (disk 3)),
      (∑ a, n x a * n x a) = 1 ∧
      ∀ j : Fin 3, (∑ a, J x a j * n x a) = 0

private theorem completion_has_weak_unit_normal (J : Jacobian)
    (Q : Coordinates 3 → Matrix (Fin 5) (Fin 5) ℝ)
    (hQ : ∀ a b, W12 (fun x => Q x a b))
    (hcols : ∀ᵐ x ∂(volume.restrict (disk 3)),
      (Q x).transpose * Q x = 1 ∧
      ∀ (a : Fin 5) (j : Fin 3), Q x a (Fin.castLE (by decide : 3 ≤ 5) j) = J x a j) :
    HasWeakUnitNormal J := by
  refine ⟨fun x a => Q x a 3, fun a => hQ a 3, ?_⟩
  filter_upwards [hcols] with x hx
  obtain ⟨hGram, hJ⟩ := hx
  constructor
  · have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 3 3) hGram
    simpa [Matrix.mul_apply] using h
  · intro j
    have hj : Fin.castLE (by decide : 3 ≤ 5) j ≠ (3 : Fin 5) := by
      intro heq
      have hval : j.val = 3 := congrArg Fin.val heq
      omega
    have h := congrArg
      (fun M : Matrix (Fin 5) (Fin 5) ℝ => M (Fin.castLE (by decide : 3 ≤ 5) j) 3) hGram
    simpa [Matrix.mul_apply, Matrix.one_apply, hj, hJ] using h

private def euclideanMetric (_ : Coordinates 5) : Matrix (Fin 5) (Fin 5) ℝ := 1

private theorem smooth_euclideanMetric : SmoothMetric euclideanMetric := by
  classical
  refine ⟨fun i j => contDiff_const, fun x => ⟨by simp [euclideanMetric], ?_⟩⟩
  intro z hz
  have hsum : (∑ i, ∑ j, z i * euclideanMetric x i j * z j) = ∑ i, z i * z i := by
    apply Finset.sum_congr rfl
    intro i _
    simp [euclideanMetric, Matrix.one_apply, mul_ite, ite_mul]
  rw [hsum]
  have hcoord : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := hcoord
  calc
    0 < z i * z i := by nlinarith [sq_pos_of_ne_zero hi]
    _ ≤ ∑ j, z j * z j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i)

/-- This is the negation of the declared `OMA.S_mo_286784.main` type, once supplied with
an isometric weak Jacobian whose normal planes have no weak unit section. -/
theorem refute_of_no_weak_unit_normal (F : Coordinates 3 → Coordinates 5) (J : Jacobian)
    (hF : W22Jacobian F J)
    (hGram : ∀ᵐ x ∂(volume.restrict (disk 3)), (J x).transpose * J x = 1)
    (hNo : ¬ HasWeakUnitNormal J) : ¬ (type_of% @OMA.S_mo_286784.main) := by
  intro hall
  have hIdentity : ∀ᵐ x ∂(volume.restrict (disk 3)), ∀ i j : Fin 3,
      ((J x).transpose * J x) i j = euclideanMetric (inclusion x)
        (Fin.castLE (by decide : 3 ≤ 5) i) (Fin.castLE (by decide : 3 ≤ 5) j) := by
    filter_upwards [hGram] with x hx
    intro i j
    rw [hx]
    simp [euclideanMetric, Matrix.one_apply]
  obtain ⟨Q, hQ, hcols⟩ := hall 3 5 (by decide) euclideanMetric smooth_euclideanMetric F J hF hIdentity
  apply hNo
  apply completion_has_weak_unit_normal J Q hQ
  filter_upwards [hcols] with x hx
  exact ⟨hx.1, hx.2.2⟩

end OMA.MO286784

end Reduction

section Cartesian

/-! Expressing the isometry of the cone in the Cartesian coordinates of the statement. -/

open Set MeasureTheory Filter
open scoped BigOperators Topology


namespace OMA.MO286784

def sourceRadial (t θ : ℝ) : Vector3 :=
  ![Real.sin t * Real.cos θ, Real.sin t * Real.sin θ, Real.cos t]

def sourceMeridian (t θ : ℝ) : Vector3 :=
  ![Real.cos t * Real.cos θ, Real.cos t * Real.sin θ, -Real.sin t]

def sourceLongitude (θ : ℝ) : Vector3 := ![-Real.sin θ, Real.cos θ, 0]

def sourceFrame (t θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i => ![sourceRadial t θ i, sourceMeridian t θ i, sourceLongitude θ i]

def targetFrame (t θ : ℝ) : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i => ![polarSphere t θ i, polarMeridian t θ i, polarUnitLongitude t θ i]

theorem sourceFrame_mul_transpose (t θ : ℝ) :
    sourceFrame t θ * (sourceFrame t θ).transpose = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceFrame, sourceRadial, sourceMeridian, sourceLongitude, Matrix.mul_apply,
      Fin.sum_univ_succ]
  all_goals first
    | ring1
    | linear_combination Real.sin_sq_add_cos_sq t
    | linear_combination Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq t +
        Real.sin_sq_add_cos_sq θ
    | linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq t +
        Real.sin_sq_add_cos_sq θ
    | linear_combination (Real.sin θ * Real.cos θ) * Real.sin_sq_add_cos_sq t

theorem sourceFrame_transpose_mul (t θ : ℝ) :
    (sourceFrame t θ).transpose * sourceFrame t θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceFrame, sourceRadial, sourceMeridian, sourceLongitude, Matrix.mul_apply,
      Fin.sum_univ_succ]
  all_goals first
    | ring1
    | linear_combination Real.sin_sq_add_cos_sq θ
    | linear_combination Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ +
        Real.sin_sq_add_cos_sq t
    | linear_combination Real.cos t ^ 2 * Real.sin_sq_add_cos_sq θ +
        Real.sin_sq_add_cos_sq t
    | linear_combination (Real.sin t * Real.cos t) * Real.sin_sq_add_cos_sq θ

theorem targetFrame_transpose_mul (t θ : ℝ) :
    (targetFrame t θ).transpose * targetFrame t θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, targetFrame]
  all_goals
    first
    | exact polarSphere_unit t θ
    | exact polarMeridian_unit t θ
    | exact polarUnitLongitude_unit t θ
    | exact polarSphere_meridian_orthogonal t θ
    | exact polarSphere_unitLongitude_orthogonal t θ
    | exact polarMeridian_unitLongitude_orthogonal t θ
    | exact (dot_comm _ _).trans (polarSphere_meridian_orthogonal t θ)
    | exact (dot_comm _ _).trans (polarSphere_unitLongitude_orthogonal t θ)
    | exact (dot_comm _ _).trans (polarMeridian_unitLongitude_orthogonal t θ)

theorem hasDerivAt_polarDomain_radial (r t θ : ℝ) :
    HasDerivAt (fun a => polarDomain a t θ) (sourceRadial t θ) r := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [polarDomain, sourceRadial, mul_assoc] using
      (hasDerivAt_id r).mul_const (Real.sin t * Real.cos θ)
  · simpa [polarDomain, sourceRadial, mul_assoc] using
      (hasDerivAt_id r).mul_const (Real.sin t * Real.sin θ)
  · simpa [polarDomain, sourceRadial] using (hasDerivAt_id r).mul_const (Real.cos t)

theorem hasDerivAt_polarDomain_meridian (r t θ : ℝ) :
    HasDerivAt (fun a => polarDomain r a θ) (r • sourceMeridian t θ) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [polarDomain, sourceMeridian, smul_eq_mul, mul_assoc] using
      ((Real.hasDerivAt_sin t).const_mul r).mul_const (Real.cos θ)
  · simpa [polarDomain, sourceMeridian, smul_eq_mul, mul_assoc] using
      ((Real.hasDerivAt_sin t).const_mul r).mul_const (Real.sin θ)
  · simpa [polarDomain, sourceMeridian, smul_eq_mul] using (Real.hasDerivAt_cos t).const_mul r

theorem hasDerivAt_polarDomain_longitude (r t θ : ℝ) :
    HasDerivAt (fun a => polarDomain r t a) ((r * Real.sin t) • sourceLongitude θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [polarDomain, sourceLongitude, smul_eq_mul] using
      (Real.hasDerivAt_cos θ).const_mul (r * Real.sin t)
  · simpa [polarDomain, sourceLongitude, smul_eq_mul] using
      (Real.hasDerivAt_sin θ).const_mul (r * Real.sin t)
  · simpa [polarDomain, sourceLongitude, smul_eq_mul] using hasDerivAt_const θ (r * Real.cos t)

def OffAxis (x : Vector3) : Prop := 0 < x 0 ^ 2 + x 1 ^ 2

theorem isOpen_offAxis : IsOpen {x : Vector3 | OffAxis x} := by
  exact isOpen_lt continuous_const (by fun_prop)

theorem offAxis_polarDomain {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (htπ : t < Real.pi)
    (θ : ℝ) : OffAxis (polarDomain r t θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htπ
  change 0 < (r * Real.sin t * Real.cos θ) ^ 2 + (r * Real.sin t * Real.sin θ) ^ 2
  have h : (r * Real.sin t * Real.cos θ) ^ 2 + (r * Real.sin t * Real.sin θ) ^ 2 =
      (r * Real.sin t) ^ 2 := by
    linear_combination (r * Real.sin t) ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [h]
  positivity

theorem exists_polarDomain {x : Vector3} (hx : OffAxis x) :
    ∃ r t θ, 0 < r ∧ 0 < t ∧ t < Real.pi ∧ polarDomain r t θ = x := by
  change 0 < x 0 ^ 2 + x 1 ^ 2 at hx
  let r := radius x
  let ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let c := x 2 / r
  have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  have hr : 0 < r := Real.sqrt_pos.2 hsum
  have hρ : 0 < ρ := Real.sqrt_pos.2 hx
  have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt hsum.le
  have hρ2 : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt hx.le
  have hcr : c * r = x 2 := div_mul_cancel₀ _ hr.ne'
  have hxlt : x 2 ^ 2 < r ^ 2 := by rw [hr2]; linarith [hx]
  have hc2 : c ^ 2 < 1 := by
    change (x 2 / r) ^ 2 < 1
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hr), one_mul]
    exact hxlt
  have hcL : -1 < c := by nlinarith [sq_nonneg (c + 1)]
  have hcU : c < 1 := by nlinarith [sq_nonneg (c - 1)]
  let t := Real.arccos c
  have ht : 0 < t := Real.arccos_pos.mpr hcU
  have htπ : t < Real.pi := Real.arccos_lt_pi.mpr hcL
  have hcos : Real.cos t = c := Real.cos_arccos hcL.le hcU.le
  have hspos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht htπ
  have hsinSq : (r * Real.sin t) ^ 2 = ρ ^ 2 := by
    have hs := Real.sin_sq_add_cos_sq t
    rw [hcos] at hs
    have hcr2 := congrArg (fun a : ℝ => a ^ 2) hcr
    linear_combination r ^ 2 * hs + hr2 - hρ2 - hcr2
  have hsin : r * Real.sin t = ρ := by
    have hprod : 0 < r * Real.sin t := mul_pos hr hspos
    nlinarith [sq_nonneg (r * Real.sin t - ρ), mul_pos hprod hρ]
  let w : ℂ := ⟨x 0, x 1⟩
  let θ := Complex.arg w
  have hw : ‖w‖ = ρ := by
    rw [← Real.sqrt_sq (norm_nonneg w), Complex.sq_norm, Complex.normSq_apply]
    simp [w, ρ, pow_two]
  refine ⟨r, t, θ, hr, ht, htπ, ?_⟩
  funext i
  fin_cases i
  · change r * Real.sin t * Real.cos θ = x 0
    rw [hsin, ← hw]
    exact Complex.norm_mul_cos_arg w
  · change r * Real.sin t * Real.sin θ = x 1
    rw [hsin, ← hw]
    exact Complex.norm_mul_sin_arg w
  · change r * Real.cos t = x 2
    rw [hcos, mul_comm, hcr]

def coneJacobian (x : Vector3) : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ cartesianCone x (Pi.single j 1) i

theorem coneJacobian_mulVec (x : Vector3) (v : Vector3) :
    (coneJacobian x).mulVec v = fderiv ℝ cartesianCone x v := by
  have hsum : (∑ j : Fin 3, v j • Pi.single j (1 : ℝ)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = ∑ j : Fin 3, v j • fderiv ℝ cartesianCone x (Pi.single j 1) := by
      funext i
      simp [coneJacobian, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul, mul_comm]
    _ = _ := by
      have h := congrArg (fun y : Vector3 => fderiv ℝ cartesianCone x y) hsum
      simpa only [map_sum, map_smul] using h

private theorem cancel_smul_vector {k : ℝ} (hk : k ≠ 0) {u v : Vector5} (h : k • u = k • v) :
    u = v := by
  funext i
  exact mul_left_cancel₀ hk (congrFun h i)

/-- The weak Jacobian candidate maps the standard polar frame to the spherical frame. -/
theorem coneJacobian_polarFrame {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (htπ : t < Real.pi)
    (θ : ℝ) : coneJacobian (polarDomain r t θ) * sourceFrame t θ = targetFrame t θ := by
  let x := polarDomain r t θ
  have hF : HasFDerivAt cartesianCone (fderiv ℝ cartesianCone x) x :=
    ((cartesianCone_contDiffAt (offAxis_polarDomain hr ht htπ θ)).differentiableAt (by simp)).hasFDerivAt
  have hrDer : HasDerivAt (fun a => cartesianCone (polarDomain a t θ)) (polarSphere t θ) r := by
    apply (hasDerivAt_cone_radial r t θ).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with a ha
    exact cartesianCone_polarDomain ha t θ
  have htDer : HasDerivAt (fun a => cartesianCone (polarDomain r a θ)) (r • polarMeridian t θ) t := by
    apply (hasDerivAt_cone_meridian r ht htπ θ).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun a => cartesianCone_polarDomain hr a θ
  have hθDer : HasDerivAt (fun a => cartesianCone (polarDomain r t a)) (r • polarLongitude t θ) θ := by
    apply (hasDerivAt_cone_longitude r t θ).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun a => cartesianCone_polarDomain hr t a
  have hRadChain : HasDerivAt (fun a => cartesianCone (polarDomain a t θ))
      (fderiv ℝ cartesianCone x (sourceRadial t θ)) r :=
    HasFDerivAt.comp_hasDerivAt r (l := cartesianCone) (l' := fderiv ℝ cartesianCone x)
      hF (hasDerivAt_polarDomain_radial r t θ)
  have hRad : fderiv ℝ cartesianCone x (sourceRadial t θ) = polarSphere t θ :=
    hRadChain.deriv.symm.trans hrDer.deriv
  have hMer : fderiv ℝ cartesianCone x (sourceMeridian t θ) = polarMeridian t θ := by
    apply cancel_smul_vector hr.ne'
    rw [← map_smul]
    have hChain : HasDerivAt (fun a => cartesianCone (polarDomain r a θ))
        (fderiv ℝ cartesianCone x (r • sourceMeridian t θ)) t :=
      HasFDerivAt.comp_hasDerivAt t (l := cartesianCone) (l' := fderiv ℝ cartesianCone x)
        hF (hasDerivAt_polarDomain_meridian r t θ)
    exact hChain.deriv.symm.trans htDer.deriv
  have hLon : fderiv ℝ cartesianCone x (sourceLongitude θ) = polarUnitLongitude t θ := by
    have hscale := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi ht htπ)
    apply cancel_smul_vector hscale.ne'
    rw [← map_smul, mul_smul]
    have hChain : HasDerivAt (fun a => cartesianCone (polarDomain r t a))
        (fderiv ℝ cartesianCone x ((r * Real.sin t) • sourceLongitude θ)) θ :=
      HasFDerivAt.comp_hasDerivAt θ (l := cartesianCone) (l' := fderiv ℝ cartesianCone x)
        hF (hasDerivAt_polarDomain_longitude r t θ)
    have hf := hChain.deriv.symm.trans hθDer.deriv
    have hL : polarLongitude t θ = Real.sin t • polarUnitLongitude t θ := by
      rw [polarLongitude_eq_sin_mul]
      funext i
      exact (smul_eq_mul _ _).symm
    rw [hL] at hf
    simpa only [mul_smul] using hf
  ext i j
  fin_cases j
  · simpa [x, sourceFrame, targetFrame, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun ((coneJacobian_mulVec x (sourceRadial t θ)).trans hRad) i
  · simpa [x, sourceFrame, targetFrame, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun ((coneJacobian_mulVec x (sourceMeridian t θ)).trans hMer) i
  · simpa [x, sourceFrame, targetFrame, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun ((coneJacobian_mulVec x (sourceLongitude θ)).trans hLon) i

theorem coneJacobian_polar_eq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (htπ : t < Real.pi)
    (θ : ℝ) : coneJacobian (polarDomain r t θ) = targetFrame t θ * (sourceFrame t θ).transpose := by
  rw [← coneJacobian_polarFrame hr ht htπ θ, Matrix.mul_assoc, sourceFrame_mul_transpose, Matrix.mul_one]

theorem coneJacobian_gram {x : Vector3} (hx : OffAxis x) :
    (coneJacobian x).transpose * coneJacobian x = 1 := by
  obtain ⟨r, t, θ, hr, ht, htπ, rfl⟩ := exists_polarDomain hx
  rw [coneJacobian_polar_eq hr ht htπ θ, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc ((targetFrame t θ).transpose), targetFrame_transpose_mul,
    Matrix.one_mul, sourceFrame_mul_transpose]

theorem ae_offAxis : ∀ᵐ x : Vector3 ∂volume, OffAxis x := by
  have hset : {x : Vector3 | x 0 = 0} =
      Set.pi Set.univ (fun j : Fin 3 => if j = 0 then ({0} : Set ℝ) else Set.univ) := by
    ext x
    constructor
    · intro hx
      refine Set.mem_pi.mpr fun j _ => ?_
      by_cases h : j = 0
      · simpa [h] using hx
      · simp [h]
    · intro hx
      simpa using Set.mem_pi.mp hx 0 (Set.mem_univ _)
  have hzero : volume {x : Vector3 | x 0 = 0} = 0 := by
    rw [hset, volume_pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3))
    simp
  have hne : ∀ᵐ x : Vector3 ∂volume, x 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hne] with x hx
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

end OMA.MO286784

end Cartesian

section Twist

/-! Quadratic oscillation at the poles. Scaling changes its phase by a constant unit complex number. -/

open Set Filter Asymptotics
open scoped Topology


namespace OMA.MO286784

def twist (κ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 * Complex.exp ((↑(κ * Real.log ‖z‖) : ℂ) * Complex.I)

private def twistFactor (κ a : ℝ) : ℂ :=
  (a : ℂ) ^ 2 * Complex.exp ((↑(κ * Real.log a) : ℂ) * Complex.I)

@[simp] theorem twist_zero (κ : ℝ) : twist κ 0 = 0 := by
  simp [twist]

theorem norm_twist (κ : ℝ) (z : ℂ) : ‖twist κ z‖ = ‖z‖ ^ 2 := by
  rw [twist, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem norm_twistFactor (κ a : ℝ) (ha : 0 ≤ a) : ‖twistFactor κ a‖ = a ^ 2 := by
  rw [twistFactor, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp [Real.norm_of_nonneg ha]

private theorem twist_smul (κ : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    twist κ (a • z) = twistFactor κ a • twist κ z := by
  by_cases hz : z = 0
  · simp [hz]
  simp only [twist, twistFactor, norm_smul, Real.norm_of_nonneg ha.le, smul_eq_mul]
  rw [Real.log_mul ha.ne' (norm_ne_zero_iff.2 hz), mul_add]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.real_smul]
  ring

theorem twist_contDiffAt {κ : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ⊤ (twist κ) z := by
  have hNorm : ContDiffAt ℝ ⊤ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℂ hz
  have hLog : ContDiffAt ℝ ⊤ (fun w : ℂ => κ * Real.log ‖w‖) z := by
    fun_prop (discharger := exact norm_ne_zero_iff.2 hz)
  have hLift : ContDiffAt ℝ ⊤ (fun w : ℂ => (↑(κ * Real.log ‖w‖) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hLog
  unfold twist
  fun_prop (discharger := exact norm_ne_zero_iff.2 hz)

private theorem hasFDerivAt_twist_zero (κ : ℝ) :
    HasFDerivAt (twist κ) (0 : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [twist_zero, sub_zero, zero_apply]
  rw [isLittleO_iff]
  intro c hc
  have h : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < c := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with w hw
    simpa [Metric.mem_ball, dist_zero_right] using hw
  filter_upwards [h] with z hz
  rw [norm_twist, pow_two]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg z)

private theorem fderiv_twist_scaled (κ : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    a • fderiv ℝ (twist κ) (a • z) = twistFactor κ a • fderiv ℝ (twist κ) z := by
  have h : (fun w : ℂ => twist κ (a • w)) = twistFactor κ a • twist κ :=
    funext (twist_smul κ ha)
  have he := congrArg (fun f : ℂ → ℂ => fderiv ℝ f z) h
  simpa only [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] using he

private theorem fderiv_twist_smul (κ : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    fderiv ℝ (twist κ) (a • z) = (a⁻¹ • twistFactor κ a) • fderiv ℝ (twist κ) z := by
  rw [smul_assoc, ← fderiv_twist_scaled κ ha z, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]

private theorem norm_fderiv_twist_smul (κ : ℝ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖fderiv ℝ (twist κ) (a • z)‖ = a * ‖fderiv ℝ (twist κ) z‖ := by
  rw [fderiv_twist_smul κ ha, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    norm_twistFactor κ a ha.le]
  field_simp [ha.ne']

def twistPartial (κ : ℝ) (v z : ℂ) : ℂ := fderiv ℝ (twist κ) z v

private theorem fderiv_twistPartial_scaled (κ : ℝ) (v : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    a • fderiv ℝ (twistPartial κ v) (a • z) =
      (a⁻¹ • twistFactor κ a) • fderiv ℝ (twistPartial κ v) z := by
  have h : (fun w : ℂ => twistPartial κ v (a • w)) = (a⁻¹ • twistFactor κ a) • twistPartial κ v := by
    funext w
    exact congrArg (fun D : ℂ →L[ℝ] ℂ => D v) (fderiv_twist_smul κ ha w)
  have he := congrArg (fun f : ℂ → ℂ => fderiv ℝ f z) h
  simpa only [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] using he

private theorem norm_fderiv_twistPartial_smul (κ : ℝ) (v : ℂ) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ‖fderiv ℝ (twistPartial κ v) (a • z)‖ = ‖fderiv ℝ (twistPartial κ v) z‖ := by
  have h := congrArg (fun D : ℂ →L[ℝ] ℂ => ‖D‖) (fderiv_twistPartial_scaled κ v ha z)
  simp only [norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    norm_twistFactor κ a ha.le] at h
  apply mul_left_cancel₀ ha.ne'
  calc
    _ = (a⁻¹ * a ^ 2) * ‖fderiv ℝ (twistPartial κ v) z‖ := h
    _ = _ := by field_simp [ha.ne']

private theorem rescale_unit {z : ℂ} (hz : z ≠ 0) :
    ∃ w ∈ Metric.sphere (0 : ℂ) 1, ‖z‖ • w = z := by
  have hpos := norm_pos_iff.2 hz
  refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private theorem nonzero_on_unit_sphere {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem twist_fderiv_bound (κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖fderiv ℝ (twist κ) z‖ ≤ C * ‖z‖ := by
  have hcont : ContinuousOn (fun z : ℂ => ‖fderiv ℝ (twist κ) z‖) (Metric.sphere 0 1) := by
    intro z hz
    exact (((twist_contDiffAt (κ := κ) (nonzero_on_unit_sphere hz)).fderiv_right
      (m := ⊤) le_top).continuousAt.norm).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · simp [(hasFDerivAt_twist_zero κ).fderiv]
  obtain ⟨w, hw, he⟩ := rescale_unit hz
  have hCw : ‖fderiv ℝ (twist κ) w‖ ≤ C := hC ⟨w, hw, rfl⟩
  rw [← he, norm_fderiv_twist_smul κ (norm_pos_iff.2 hz)]
  rw [he, mul_comm (max C 0) ‖z‖]
  gcongr
  exact hCw.trans (le_max_left _ _)

theorem twistPartial_contDiffAt {κ : ℝ} {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    ContDiffAt ℝ ⊤ (twistPartial κ v) z :=
  ((twist_contDiffAt hz).fderiv_right le_top).clm_apply contDiffAt_const

theorem twistPartial_fderiv_bound (κ : ℝ) (v : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z ≠ 0 → ‖fderiv ℝ (twistPartial κ v) z‖ ≤ C := by
  have hcont : ContinuousOn (fun z : ℂ => ‖fderiv ℝ (twistPartial κ v) z‖)
      (Metric.sphere 0 1) := by
    intro z hz
    exact (((twistPartial_contDiffAt (κ := κ) (nonzero_on_unit_sphere hz) v).fderiv_right
      (m := ⊤) le_top).continuousAt.norm).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z hz
  obtain ⟨w, hw, he⟩ := rescale_unit hz
  rw [← he, norm_fderiv_twistPartial_smul κ v (norm_pos_iff.2 hz)]
  exact (hC ⟨w, hw, rfl⟩).trans (le_max_left _ _)

theorem twist_contDiff_one (κ : ℝ) : ContDiff ℝ 1 (twist κ) := by
  rw [contDiff_one_iff_fderiv]
  constructor
  · intro z
    rcases eq_or_ne z 0 with rfl | h
    · exact (hasFDerivAt_twist_zero κ).differentiableAt
    · exact (twist_contDiffAt h).differentiableAt (by simp)
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases eq_or_ne z 0 with rfl | h
  · obtain ⟨C, hC, hb⟩ := twist_fderiv_bound κ
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hpos : 0 < C + 1 := by linarith
    refine ⟨ε / (C + 1), div_pos hε hpos, ?_⟩
    intro w hw
    rw [(hasFDerivAt_twist_zero κ).fderiv, dist_zero_right]
    rw [dist_zero_right, lt_div_iff₀ hpos] at hw
    exact (hb w).trans_lt (by nlinarith [norm_nonneg w])
  · exact ((twist_contDiffAt (κ := κ) h).fderiv_right (m := ⊤) le_top).continuousAt

end OMA.MO286784

end Twist

section ConeRegularity

/-! Regularity of the Cartesian cone near the polar axis and at the vertex. -/

open Set Filter
open scoped BigOperators Topology


namespace OMA.MO286784

private theorem radius_sq (x : Vector3) : radius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem radius_nonneg (x : Vector3) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem norm_le_radius (x : Vector3) : ‖x‖ ≤ radius x := by
  apply (pi_norm_le_iff_of_nonneg (radius_nonneg x)).mpr
  intro j
  rw [Real.norm_eq_abs]
  have hs : x j ^ 2 ≤ radius x ^ 2 := by
    calc
      _ ≤ ∑ k, x k ^ 2 := Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
      _ = _ := by simp [Fin.sum_univ_succ, radius_sq, add_assoc]
  nlinarith [radius_nonneg x, sq_abs (x j), abs_nonneg (x j)]

theorem radius_pos {x : Vector3} (hx : x ≠ 0) : 0 < radius x :=
  (norm_pos_iff.2 hx).trans_le (norm_le_radius x)

theorem radius_smul {a : ℝ} (ha : 0 ≤ a) (x : Vector3) : radius (a • x) = a * radius x := by
  unfold radius
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : (a * x 0) ^ 2 + (a * x 1) ^ 2 + (a * x 2) ^ 2 =
      a ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

theorem cartesianCone_smul {a : ℝ} (ha : 0 < a) (x : Vector3) :
    cartesianCone (a • x) = a • cartesianCone x := by
  have h (j : Fin 3) : a * x j / (a * radius x) = x j / radius x :=
    mul_div_mul_left _ _ ha.ne'
  funext i
  simp only [cartesianCone, radius_smul ha.le, Pi.smul_apply, smul_eq_mul, h]
  fin_cases i <;> simp [mul_assoc]

private theorem coneFDeriv_smul {a : ℝ} (ha : 0 < a) (x : Vector3) :
    fderiv ℝ cartesianCone (a • x) = fderiv ℝ cartesianCone x := by
  have h : (fun y => cartesianCone (a • y)) = a • cartesianCone := funext (cartesianCone_smul ha)
  have hD := congrArg (fun f : Vector3 → Vector5 => fderiv ℝ f x) h
  simp only [fderiv_comp_smul, fderiv_const_smul_field, Pi.smul_apply] at hD
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using congrArg (a⁻¹ • ·) hD

theorem coneJacobian_smul {a : ℝ} (ha : 0 < a) (x : Vector3) :
    coneJacobian (a • x) = coneJacobian x := by
  simp [coneJacobian, coneFDeriv_smul ha x]

theorem coneJacobianDerivative_smul {a : ℝ} (ha : 0 < a) (x : Vector3) (i : Fin 5) (j : Fin 3) :
    fderiv ℝ (fun y => coneJacobian y i j) (a • x) =
      a⁻¹ • fderiv ℝ (fun y => coneJacobian y i j) x := by
  have h : (fun y => coneJacobian (a • y) i j) = fun y => coneJacobian y i j :=
    funext fun y => by rw [coneJacobian_smul ha]
  have hD := congrArg (fun f : Vector3 → ℝ => fderiv ℝ f x) h
  rw [fderiv_comp_smul (f := fun y : Vector3 => coneJacobian y i j) a] at hD
  simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using congrArg (a⁻¹ • ·) hD

def horizontal : Vector3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1)

@[simp] theorem horizontal_re (x : Vector3) : (horizontal x).re = x 0 := by
  simp [horizontal, Complex.mul_re]

@[simp] theorem horizontal_im (x : Vector3) : (horizontal x).im = x 1 := by
  simp [horizontal, Complex.mul_im]

theorem horizontal_norm_sq (x : Vector3) : ‖horizontal x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, horizontal_re, horizontal_im]
  ring

theorem horizontal_ne_zero {x : Vector3} (hx : OffAxis x) : horizontal x ≠ 0 := by
  intro h
  have hz := horizontal_norm_sq x
  simp [h] at hz
  exact (ne_of_gt hx) hz.symm

private def coneSmoothPart (x : Vector3) : Vector5 :=
  let r := radius x
  let u := x 0 / r
  let v := x 1 / r
  let c := x 2 / r
  let z := Real.sqrt 3
  ![r * ((Real.sqrt 2 * u - c * v) / z), r * ((Real.sqrt 2 * v + c * u) / z),
    0, 0, r * (1 - (u ^ 2 + v ^ 2) / 2)]

private def insertSecond : ℂ →L[ℝ] Vector5 :=
  ContinuousLinearMap.pi ![0, 0, Complex.reCLM, Complex.imCLM, 0]

private def coneSecond (x : Vector3) : ℂ :=
  let r := radius x
  let c := x 2 / r
  let phaseAt := Real.sqrt 2 * (Real.log (1 - c) - Real.log (1 + c))
  (↑(1 / (2 * Real.sqrt 3 * r) : ℝ) : ℂ) * (horizontal x) ^ 2 *
    Complex.exp ((phaseAt : ℂ) * Complex.I)

private theorem cone_add_second {x : Vector3} (hr : 0 < radius x) :
    cartesianCone x = coneSmoothPart x + insertSecond (coneSecond x) := by
  funext i
  fin_cases i <;> simp [cartesianCone, coneSmoothPart, insertSecond, coneSecond, rotCos, rotSin,
    Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, pow_two] <;>
    field_simp [hr.ne', (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))).ne'] <;>
    ring_nf <;> norm_num [Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ)), mul_assoc]

private theorem radius_smooth {x : Vector3} (hr : 0 < radius x) : ContDiffAt ℝ ⊤ radius x := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by rw [← radius_sq]; exact pow_ne_zero _ hr.ne'
  unfold radius
  fun_prop (discharger := exact h)

private theorem smoothPart_smooth {x : Vector3} (hr : 0 < radius x) :
    ContDiffAt ℝ ⊤ coneSmoothPart x := by
  have hR := radius_smooth hr
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [coneSmoothPart] <;> fun_prop (discharger := exact hr.ne')

private def twistRate : ℝ := 2 * Real.sqrt 2

private def poleFactor (s : ℝ) (x : Vector3) : ℂ :=
  (↑(1 / (2 * Real.sqrt 3 * radius x) : ℝ) : ℂ) *
    Complex.exp ((↑(-(s * twistRate) * Real.log (radius x + s * x 2)) : ℂ) * Complex.I)

private theorem side_phase {x : Vector3} (hx : OffAxis x) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Real.sqrt 2 * (Real.log (1 - x 2 / radius x) - Real.log (1 + x 2 / radius x)) =
      (s * twistRate) * Real.log ‖horizontal x‖ -
        (s * twistRate) * Real.log (radius x + s * x 2) := by
  let r := radius x
  let ρ := ‖horizontal x‖
  have hx' : 0 < x 0 ^ 2 + x 1 ^ 2 := hx
  have hρ : 0 < ρ := norm_pos_iff.2 (horizontal_ne_zero hx)
  have hr : 0 < r := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg hx' (sq_nonneg _))
  have hleft : 0 < r - x 2 := by
    have hp := radius_sq x
    nlinarith [sq_nonneg (r - x 2)]
  have hright : 0 < r + x 2 := by
    have hp := radius_sq x
    nlinarith [sq_nonneg (r + x 2)]
  have he : (r - x 2) * (r + x 2) = ρ ^ 2 := by
    linear_combination radius_sq x - horizontal_norm_sq x
  have hlog := congrArg Real.log he
  rw [Real.log_mul hleft.ne' hright.ne', Real.log_pow] at hlog
  have hm : 1 - x 2 / r = (r - x 2) / r := by field_simp [hr.ne']
  have hp : 1 + x 2 / r = (r + x 2) / r := by field_simp [hr.ne']
  change Real.sqrt 2 * (Real.log (1 - x 2 / r) - Real.log (1 + x 2 / r)) =
    (s * twistRate) * Real.log ρ - (s * twistRate) * Real.log (r + s * x 2)
  rw [hm, hp, Real.log_div hleft.ne' hr.ne', Real.log_div hright.ne' hr.ne']
  rcases hs with rfl | rfl
  · simp only [one_mul, twistRate]
    linear_combination Real.sqrt 2 * hlog
  · simp only [neg_one_mul, ← sub_eq_add_neg, twistRate]
    linear_combination -(Real.sqrt 2) * hlog

private theorem coneSecond_eq_poleFactor (x : Vector3) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    coneSecond x = poleFactor s x * twist (s * twistRate) (horizontal x) := by
  by_cases hx : OffAxis x
  · dsimp only [coneSecond, poleFactor, twist]
    rw [side_phase hx hs, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    simp only [neg_mul, Complex.ofReal_neg, Complex.exp_neg, div_eq_mul_inv]
    ring
  · have h : horizontal x = 0 := by
      by_contra hh
      apply hx
      change 0 < x 0 ^ 2 + x 1 ^ 2
      rw [← horizontal_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.2 hh)
    simp [coneSecond, h]

private theorem poleFactor_smooth {x : Vector3} {s : ℝ} (hr : 0 < radius x)
    (hside : 0 < radius x + s * x 2) : ContDiffAt ℝ ⊤ (poleFactor s) x := by
  have hR := radius_smooth hr
  have hD : 2 * Real.sqrt 3 * radius x ≠ 0 := by positivity
  have hA : ContDiffAt ℝ ⊤ (fun y : Vector3 => 1 / (2 * Real.sqrt 3 * radius y)) x := by
    fun_prop (discharger := exact hD)
  have hB : ContDiffAt ℝ ⊤ (fun y : Vector3 => -(s * twistRate) * Real.log (radius y + s * y 2)) x := by
    fun_prop (discharger := exact hside.ne')
  have hAc : ContDiffAt ℝ ⊤ (fun y : Vector3 => (↑(1 / (2 * Real.sqrt 3 * radius y) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hA
  have hBc : ContDiffAt ℝ ⊤
      (fun y : Vector3 => (↑(-(s * twistRate) * Real.log (radius y + s * y 2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hB
  unfold poleFactor
  fun_prop

private theorem coneSecond_contDiffAt_one {x : Vector3} (hr : 0 < radius x) :
    ContDiffAt ℝ 1 coneSecond x := by
  have hSide {s : ℝ} (hs : s = 1 ∨ s = -1) (hp : 0 < radius x + s * x 2) :
      ContDiffAt ℝ 1 coneSecond x := by
    rw [show coneSecond = fun y => poleFactor s y * twist (s * twistRate) (horizontal y) from
      funext (fun y => coneSecond_eq_poleFactor y hs)]
    have hA : ContDiffAt ℝ 1 (poleFactor s) x := (poleFactor_smooth hr hp).of_le le_top
    have hT := (twist_contDiff_one (s * twistRate)).contDiffAt.comp x horizontal.contDiff.contDiffAt
    exact hA.mul hT
  rcases le_total 0 (x 2) with hx | hx
  · exact hSide (Or.inl rfl) (by simpa using add_pos_of_pos_of_nonneg hr hx)
  · exact hSide (Or.inr rfl) (by simpa using add_pos_of_pos_of_nonneg hr (neg_nonneg.mpr hx))

theorem cartesianCone_contDiffAt_one {x : Vector3} (hr : 0 < radius x) :
    ContDiffAt ℝ 1 cartesianCone x := by
  have hSmooth : ContDiffAt ℝ 1 coneSmoothPart x := (smoothPart_smooth hr).of_le le_top
  have hc := hSmooth.add
    (insertSecond.contDiff.contDiffAt.comp x (coneSecond_contDiffAt_one hr))
  apply hc.congr_of_eventuallyEq
  filter_upwards [(radius_smooth hr).continuousAt.eventually (Ioi_mem_nhds hr)] with y hy
  exact cone_add_second hy

private def coordinateDerivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vector3 → F) (j : Fin 3) (x : Vector3) : F := fderiv ℝ f x (Pi.single j 1)

private theorem coordinateDerivative_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector3 → F} {x : Vector3} (hf : ContDiffAt ℝ ⊤ f x) (j : Fin 3) :
    ContDiffAt ℝ ⊤ (coordinateDerivative f j) x :=
  (hf.fderiv_right le_top).clm_apply contDiffAt_const

private def derivativeBounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Vector3 → F) (j : Fin 3) (x : Vector3) (C : ℝ) : Prop :=
  ‖f x‖ ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧ ‖coordinateDerivative f j x‖ ≤ C ∧
    ‖fderiv ℝ (coordinateDerivative f j) x‖ ≤ C

private theorem uniform_derivativeBounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vector3 → F} {K : Set Vector3} (hK : IsCompact K) (j : Fin 3)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ⊤ f x) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, derivativeBounds f j x C := by
  let S (x : Vector3) := ‖f x‖ + ‖fderiv ℝ f x‖ + ‖coordinateDerivative f j x‖ +
    ‖fderiv ℝ (coordinateDerivative f j) x‖
  have hS : ContinuousOn S K := by
    intro x hx
    have h₀ := hf x hx
    have h₁ := h₀.fderiv_right (m := ⊤) le_top
    have h₂ := coordinateDerivative_smooth h₀ j
    have h₃ := h₂.fderiv_right (m := ⊤) le_top
    exact (((h₀.continuousAt.norm.add h₁.continuousAt.norm).add h₂.continuousAt.norm).add
      h₃.continuousAt.norm).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hS
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro x hx
  have hbound : S x ≤ max M 0 := (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  change ‖f x‖ + ‖fderiv ℝ f x‖ + ‖coordinateDerivative f j x‖ +
    ‖fderiv ℝ (coordinateDerivative f j) x‖ ≤ max M 0 at hbound
  unfold derivativeBounds
  constructor
  · linarith [norm_nonneg (fderiv ℝ f x), norm_nonneg (coordinateDerivative f j x),
      norm_nonneg (fderiv ℝ (coordinateDerivative f j) x)]
  constructor
  · linarith [norm_nonneg (f x), norm_nonneg (coordinateDerivative f j x),
      norm_nonneg (fderiv ℝ (coordinateDerivative f j) x)]
  constructor
  · linarith [norm_nonneg (f x), norm_nonneg (fderiv ℝ f x),
      norm_nonneg (fderiv ℝ (coordinateDerivative f j) x)]
  · linarith [norm_nonneg (f x), norm_nonneg (fderiv ℝ f x), norm_nonneg (coordinateDerivative f j x)]

private theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

private theorem isCompact_unit_radius : IsCompact {x : Vector3 | radius x = 1} := by
  refine (isCompact_closedBall (0 : Vector3) 1).of_isClosed_subset
    (isClosed_eq continuous_radius continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← hx]
  exact norm_le_radius x

private theorem norm_fderiv_mul_le {A B : Vector3 → ℂ} {x : Vector3}
    (ha : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ B x) :
    ‖fderiv ℝ (fun y => A y * B y) x‖ ≤
      ‖A x‖ * ‖fderiv ℝ B x‖ + ‖B x‖ * ‖fderiv ℝ A x‖ := by
  rw [fderiv_fun_mul ha hb]
  simpa only [norm_smul] using norm_add_le (A x • fderiv ℝ B x) (B x • fderiv ℝ A x)

private theorem derivative_of_product_bound {A B : Vector3 → ℂ} {x : Vector3} (j : Fin 3)
    {C D : ℝ} (hA : ContDiffAt ℝ ⊤ A x) (hB : ContDiffAt ℝ ⊤ B x)
    (hDiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y ∧ DifferentiableAt ℝ B y)
    (hAb : derivativeBounds A j x C) (hBb : derivativeBounds B j x D) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ‖fderiv ℝ (coordinateDerivative (fun y => A y * B y) j) x‖ ≤ 4 * C * D := by
  have he : coordinateDerivative (fun y => A y * B y) j =ᶠ[𝓝 x]
      fun y => A y * coordinateDerivative B j y + B y * coordinateDerivative A j y := by
    filter_upwards [hDiff] with y hy
    simp [coordinateDerivative, fderiv_fun_mul hy.1 hy.2, smul_eq_mul]
  rw [he.fderiv_eq]
  have ha := hA.differentiableAt (by simp)
  have hb := hB.differentiableAt (by simp)
  have ha' := (coordinateDerivative_smooth hA j).differentiableAt (by simp)
  have hb' := (coordinateDerivative_smooth hB j).differentiableAt (by simp)
  let g₁ : Vector3 → ℂ := fun y => A y * coordinateDerivative B j y
  let g₂ : Vector3 → ℂ := fun y => B y * coordinateDerivative A j y
  have h1 : DifferentiableAt ℝ g₁ x := ha.mul hb'
  have h2 : DifferentiableAt ℝ g₂ x := hb.mul ha'
  change ‖fderiv ℝ (fun y => g₁ y + g₂ y) x‖ ≤ _
  rw [fderiv_fun_add h1 h2]
  obtain ⟨hA0, hA1, hA2, hA3⟩ := hAb
  obtain ⟨hB0, hB1, hB2, hB3⟩ := hBb
  calc
    _ ≤ ‖fderiv ℝ (fun y => A y * coordinateDerivative B j y) x‖ +
        ‖fderiv ℝ (fun y => B y * coordinateDerivative A j y) x‖ := norm_add_le _ _
    _ ≤ (‖A x‖ * ‖fderiv ℝ (coordinateDerivative B j) x‖ +
          ‖coordinateDerivative B j x‖ * ‖fderiv ℝ A x‖) +
        (‖B x‖ * ‖fderiv ℝ (coordinateDerivative A j) x‖ +
          ‖coordinateDerivative A j x‖ * ‖fderiv ℝ B x‖) :=
      add_le_add (norm_fderiv_mul_le ha hb') (norm_fderiv_mul_le hb ha')
    _ ≤ (C * D + D * C) + (D * C + C * D) := by gcongr
    _ = 4 * C * D := by ring

private theorem twist_on_cone_bounds (κ : ℝ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vector3, radius x = 1 → OffAxis x →
      derivativeBounds (fun y => twist κ (horizontal y)) j x C := by
  obtain ⟨D, hD, hDT⟩ := twist_fderiv_bound κ
  let e : Vector3 := Pi.single j 1
  obtain ⟨H, hH, hHT⟩ := twistPartial_fderiv_bound κ (horizontal e)
  let f : Vector3 → ℂ := fun y => twist κ (horizontal y)
  let C := 1 + D * ‖horizontal‖ + (D * ‖horizontal‖) * ‖e‖ + H * ‖horizontal‖
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x hx ha
  have hz : horizontal x ≠ 0 := horizontal_ne_zero ha
  have hNorm : ‖horizontal x‖ ≤ 1 := by
    have hR := radius_sq x
    rw [hx, one_pow] at hR
    nlinarith [horizontal_norm_sq x, sq_nonneg (x 2), norm_nonneg (horizontal x)]
  have hDiff : Differentiable ℝ (twist κ) := (twist_contDiff_one κ).differentiable (by simp)
  have hDer (y : Vector3) : fderiv ℝ f y =
      (fderiv ℝ (twist κ) (horizontal y)).comp horizontal :=
    ((hDiff (horizontal y)).hasFDerivAt.comp y horizontal.hasFDerivAt).fderiv
  have hPart : coordinateDerivative f j = fun y => twistPartial κ (horizontal e) (horizontal y) := by
    funext y
    simp [coordinateDerivative, hDer, twistPartial, e]
  have hDerBound : ‖fderiv ℝ f x‖ ≤ D * ‖horizontal‖ := by
    rw [hDer]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_mul_of_nonneg_right
      ((hDT (horizontal x)).trans (by simpa using mul_le_mul_of_nonneg_left hNorm hD)) (norm_nonneg _)
  have hPartBound : ‖coordinateDerivative f j x‖ ≤ (D * ‖horizontal‖) * ‖e‖ :=
    ((fderiv ℝ f x).le_opNorm e).trans (mul_le_mul_of_nonneg_right hDerBound (norm_nonneg _))
  have hDPartBound : ‖fderiv ℝ (coordinateDerivative f j) x‖ ≤ H * ‖horizontal‖ := by
    have hFD : fderiv ℝ (fun y => twistPartial κ (horizontal e) (horizontal y)) x =
        (fderiv ℝ (twistPartial κ (horizontal e)) (horizontal x)).comp horizontal :=
      (((twistPartial_contDiffAt (κ := κ) hz (horizontal e)).differentiableAt
        (by simp)).hasFDerivAt.comp x horizontal.hasFDerivAt).fderiv
    rw [hPart, hFD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hHT (horizontal x) hz) (norm_nonneg _))
  have hfBound : ‖f x‖ ≤ 1 := by
    change ‖twist κ (horizontal x)‖ ≤ 1
    rw [norm_twist]
    nlinarith [horizontal_norm_sq x, radius_sq x, sq_nonneg (x 2)]
  refine ⟨hfBound.trans ?_, hDerBound.trans ?_, hPartBound.trans ?_, hDPartBound.trans ?_⟩ <;>
    dsimp [C] <;> linarith [mul_nonneg hD (norm_nonneg horizontal),
      mul_nonneg (mul_nonneg hD (norm_nonneg horizontal)) (norm_nonneg e),
      mul_nonneg hH (norm_nonneg horizontal)]

private theorem uniform_coneSecond_bound (j : Fin 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : Vector3, radius x = 1 → OffAxis x → ‖fderiv ℝ (coordinateDerivative coneSecond j) x‖ ≤ C := by
  have hSide (s : ℝ) (hs : s = 1 ∨ s = -1) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Vector3, radius x = 1 → OffAxis x → 0 ≤ s * x 2 →
        ‖fderiv ℝ (coordinateDerivative coneSecond j) x‖ ≤ C := by
    let K := {x : Vector3 | radius x = 1 ∧ 0 ≤ s * x 2}
    have hClosed : IsClosed {x : Vector3 | 0 ≤ s * x 2} := isClosed_le continuous_const (by fun_prop)
    have hK : IsCompact K := isCompact_unit_radius.inter_right hClosed
    have hSmooth (x : Vector3) (hx : x ∈ K) : ContDiffAt ℝ ⊤ (poleFactor s) x := by
      have hx' : radius x = 1 ∧ 0 ≤ s * x 2 := hx
      exact poleFactor_smooth (by linarith [hx'.1]) (by linarith [hx'.1, hx'.2])
    obtain ⟨A, hA, hAb⟩ := uniform_derivativeBounds hK j hSmooth
    obtain ⟨B, hB, hBb⟩ := twist_on_cone_bounds (s * twistRate) j
    refine ⟨4 * A * B, by positivity, ?_⟩
    intro x hx ha hb
    have hr : 0 < radius x := by rw [hx]; norm_num
    have hp : 0 < radius x + s * x 2 := by linarith
    have hside : Continuous (fun y : Vector3 => radius y + s * y 2) :=
      continuous_radius.add (continuous_const.mul (continuous_apply 2))
    have hDiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (poleFactor s) y ∧
        DifferentiableAt ℝ (fun x => twist (s * twistRate) (horizontal x)) y := by
      filter_upwards [continuous_radius.continuousAt.eventually (Ioi_mem_nhds hr),
        hside.continuousAt.eventually (Ioi_mem_nhds hp)] with y hy1 hy2
      exact ⟨(poleFactor_smooth hy1 hy2).differentiableAt (by simp),
        ((twist_contDiff_one (s * twistRate)).contDiffAt.comp y horizontal.contDiff.contDiffAt).differentiableAt
          (by simp)⟩
    rw [show coneSecond = fun y => poleFactor s y * twist (s * twistRate) (horizontal y) from
      funext (fun y => coneSecond_eq_poleFactor y hs)]
    exact derivative_of_product_bound j (poleFactor_smooth hr hp)
      ((twist_contDiffAt (horizontal_ne_zero ha)).comp x horizontal.contDiff.contDiffAt)
      hDiff (hAb x ⟨hx, hb⟩) (hBb x hx ha) hA hB
  obtain ⟨P, hP, hbP⟩ := hSide 1 (Or.inl rfl)
  obtain ⟨N, hN, hbN⟩ := hSide (-1) (Or.inr rfl)
  refine ⟨max P N, hP.trans (le_max_left _ _), ?_⟩
  intro x hx ha
  rcases le_total 0 (x 2) with hh | hh
  · exact (hbP x hx ha (by simpa using hh)).trans (le_max_left _ _)
  · exact (hbN x hx ha (by simpa using neg_nonneg.mpr hh)).trans (le_max_right _ _)

private theorem coneDerivative_at_radius_one (j : Fin 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : Vector3, radius x = 1 → OffAxis x → ‖fderiv ℝ (coordinateDerivative cartesianCone j) x‖ ≤ C := by
  obtain ⟨A, hA, ha⟩ := uniform_derivativeBounds isCompact_unit_radius j
    (f := coneSmoothPart) (fun x hx => smoothPart_smooth (by rw [show radius x = 1 from hx]; norm_num))
  obtain ⟨B, hB, hb⟩ := uniform_coneSecond_bound j
  refine ⟨A + ‖insertSecond‖ * B, by positivity, ?_⟩
  intro x hx hxOff
  have hr : 0 < radius x := by rw [hx]; norm_num
  have hEq : coordinateDerivative cartesianCone j =ᶠ[𝓝 x]
      fun y => coordinateDerivative coneSmoothPart j y + insertSecond (coordinateDerivative coneSecond j y) := by
    filter_upwards [continuous_radius.continuousAt.eventually (Ioi_mem_nhds hr)] with y hy
    have hE : cartesianCone =ᶠ[𝓝 y] fun z => coneSmoothPart z + insertSecond (coneSecond z) := by
      filter_upwards [continuous_radius.continuousAt.eventually (Ioi_mem_nhds hy)] with z hz
      exact cone_add_second hz
    have h1 := (smoothPart_smooth hy).differentiableAt (by simp)
    have h2 := (coneSecond_contDiffAt_one hy).differentiableAt (by simp)
    unfold coordinateDerivative
    rw [hE.fderiv_eq]
    change (fderiv ℝ (fun z => coneSmoothPart z + (insertSecond ∘ coneSecond) z) y) (Pi.single j 1) = _
    rw [fderiv_fun_add h1 (insertSecond.differentiableAt.comp y h2)]
    rw [(insertSecond.hasFDerivAt.comp y h2.hasFDerivAt).fderiv]
    rfl
  have h1 := (coordinateDerivative_smooth (smoothPart_smooth hr) j).differentiableAt (by simp)
  have h2s : ContDiffAt ℝ ⊤ coneSecond x := by
    obtain ⟨s, hs, hsign⟩ := (show ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < radius x + s * x 2 from by
      rcases le_total 0 (x 2) with hh | hh
      · exact ⟨1, Or.inl rfl, by simpa using add_pos_of_pos_of_nonneg hr hh⟩
      · exact ⟨-1, Or.inr rfl, by simpa using add_pos_of_pos_of_nonneg hr (neg_nonneg.mpr hh)⟩)
    rw [show coneSecond = fun y => poleFactor s y * twist (s * twistRate) (horizontal y) from
      funext (fun y => coneSecond_eq_poleFactor y hs)]
    exact (poleFactor_smooth hr hsign).mul
      ((twist_contDiffAt (horizontal_ne_zero hxOff)).comp x horizontal.contDiff.contDiffAt)
  have h2 := (coordinateDerivative_smooth h2s j).differentiableAt (by simp)
  let g : Vector3 → Vector5 := fun y => insertSecond (coordinateDerivative coneSecond j y)
  have hg : DifferentiableAt ℝ g x := insertSecond.differentiableAt.comp x h2
  have hDg : fderiv ℝ g x = insertSecond.comp (fderiv ℝ (coordinateDerivative coneSecond j) x) :=
    (insertSecond.hasFDerivAt.comp x h2.hasFDerivAt).fderiv
  rw [hEq.fderiv_eq]
  change ‖fderiv ℝ (fun y => coordinateDerivative coneSmoothPart j y + g y) x‖ ≤ _
  rw [fderiv_fun_add h1 hg, hDg]
  exact (norm_add_le _ _).trans (add_le_add (ha x hx).2.2.2
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hb x hx hxOff) (norm_nonneg _))))

theorem coneJacobian_boundDerivative (i : Fin 5) (j : Fin 3) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : Vector3, OffAxis x → ‖fderiv ℝ (fun y => coneJacobian y i j) x‖ ≤ C * ‖x‖⁻¹ := by
  obtain ⟨B, hB, hb⟩ := coneDerivative_at_radius_one j
  let proj : Vector5 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  refine ⟨‖proj‖ * B, by positivity, ?_⟩
  intro x hx
  have hx' : 0 < x 0 ^ 2 + x 1 ^ 2 := hx
  have hx0 : x ≠ 0 := by intro he; simp [he] at hx'
  have hr := radius_pos hx0
  let u : Vector3 := (radius x)⁻¹ • x
  have hu : radius u = 1 := by
    dsimp only [u]
    rw [radius_smul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hxu : radius x • u = x := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have huOff : OffAxis u := by
    change 0 < u 0 ^ 2 + u 1 ^ 2
    have h : u 0 ^ 2 + u 1 ^ 2 = (radius x)⁻¹ ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [u, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    positivity
  have hpart := coordinateDerivative_smooth (cartesianCone_contDiffAt huOff) j
  have hDiff := hpart.differentiableAt (by simp)
  have hProj : ‖fderiv ℝ (fun y => coneJacobian y i j) u‖ ≤ ‖proj‖ * B := by
    change ‖fderiv ℝ (proj ∘ coordinateDerivative cartesianCone j) u‖ ≤ _
    rw [(proj.hasFDerivAt.comp u hDiff.hasFDerivAt).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hb u hu huOff) (norm_nonneg _))
  have hScale := coneJacobianDerivative_smul hr u i j
  rw [hxu] at hScale
  rw [hScale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_comm]
  gcongr
  exact norm_le_radius x

end OMA.MO286784

end ConeRegularity

section Integration

/-! Weak derivatives of the cone, computed on almost every coordinate line. -/

open Set MeasureTheory Filter
open scoped BigOperators Topology


namespace OMA.MO286784

open OMA.S_mo_286784

theorem isOpen_disk_three : IsOpen (disk 3) := by
  exact isOpen_lt (by fun_prop) continuous_const

def coordinateLine (j : Fin 3) (y : Coordinates 2) (t : ℝ) : Coordinates 3 := j.insertNth t y

theorem hasDerivAt_coordinateLine (j : Fin 3) (y : Coordinates 2) (t : ℝ) :
    HasDerivAt (coordinateLine j y) (Pi.single j 1) t := by
  apply hasDerivAt_pi.mpr
  intro i
  refine Fin.succAboveCases j ?_ (fun k => ?_) i
  · convert (hasDerivAt_id t) using 1
    all_goals first
      | rfl
      | (simp [coordinateLine]; done)
      | funext x
        simp [coordinateLine]
  · simpa [coordinateLine, Pi.single_eq_of_ne (Fin.succAbove_ne j k)] using hasDerivAt_const t (y k)

private theorem test_eq_zero_outside {φ : Coordinates 3 → ℝ} (h : tsupport φ ⊆ disk 3)
    {x : Coordinates 3} (hx : x ∉ disk 3) : φ x = 0 := by
  by_contra hne
  exact hx (h (subset_tsupport φ hne))

private theorem test_product_support {u φ : Coordinates 3 → ℝ} (h : tsupport φ ⊆ disk 3) :
    Function.support (fun x => u x * φ x) ⊆ disk 3 := by
  intro x hx
  by_contra hxDisk
  exact hx (by simp [test_eq_zero_outside h hxDisk])

private theorem integrable_test_product {u φ : Coordinates 3 → ℝ}
    (hu : IntegrableOn u (disk 3)) (hφ : Continuous φ) (hK : HasCompactSupport φ)
    (hS : tsupport φ ⊆ disk 3) : Integrable (fun x => u x * φ x) := by
  have hφTop : MemLp φ ⊤ (volume.restrict (disk 3)) := hφ.memLp_top_of_hasCompactSupport hK _
  have hprod : IntegrableOn (fun x => u x * φ x) (disk 3) := by
    exact (hu.mul_of_top_right hφTop).congr (Filter.Eventually.of_forall fun x => by
      simp [Pi.mul_apply, mul_comm])
  have hind := (integrable_indicator_iff isOpen_disk_three.measurableSet).2 hprod
  have hsame : (disk 3).indicator (fun x => u x * φ x) = (fun x => u x * φ x) :=
    Set.indicator_eq_self.mpr (test_product_support hS)
  rwa [hsame] at hind

private theorem coordinate_lt_two_of_mem_disk {x : Coordinates 3} (hx : x ∈ disk 3) (j : Fin 3) :
    |x j| < 2 := by
  change (∑ i, x i ^ 2) < 1 at hx
  have hle : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
  nlinarith [sq_abs (x j), abs_nonneg (x j)]

theorem integral_restrict_of_support {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (h : Function.support f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hs, Set.indicator_eq_self.mpr h]

/-- Smoothness along almost every coordinate line suffices for the distributional identity. -/
theorem weakPartial_of_ae_coordinate_lines {u g : Coordinates 3 → ℝ} (j : Fin 3)
    (hu : IntegrableOn u (disk 3)) (hg : IntegrableOn g (disk 3))
    (hLine : ∀ᵐ y : Coordinates 2 ∂volume, ∀ t : ℝ,
      HasDerivAt (fun a => u (coordinateLine j y a)) (g (coordinateLine j y t)) t) :
    WeakPartial u g j := by
  intro φ hφ hφK hφS
  let dφ (x : Coordinates 3) := fderiv ℝ φ x (Pi.single j 1)
  have hdφ : Continuous dφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφSub : tsupport dφ ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ (Pi.single j 1)
  have hdφK : HasCompactSupport dφ := hφK.of_isClosed_subset (isClosed_tsupport dφ) hdφSub
  have hdφS : tsupport dφ ⊆ disk 3 := hdφSub.trans hφS
  have huφ := integrable_test_product hu hdφ hdφK hdφS
  have hgφ := integrable_test_product hg hφ.continuous hφK hφS
  let W (x : Coordinates 3) : ℝ := u x * dφ x + g x * φ x
  have hW : Integrable W := huφ.add hgφ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hpres : MeasurePreserving e volume
      ((volume : Measure ℝ).prod (volume : Measure (Coordinates 2))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j
  have hWprod : Integrable (fun p => W (e.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Coordinates 2))) :=
    (hpres.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hW
  have hzero : ∫ x, W x = 0 := by
    rw [← hpres.symm.integral_comp' W, integral_prod_symm _ hWprod]
    suffices hzeroLine : ∀ᵐ y : Coordinates 2 ∂volume, (∫ t : ℝ, W (e.symm (t, y))) = 0 by
      simpa using integral_congr_ae hzeroLine
    filter_upwards [hLine, hWprod.prod_left_ae] with y hdy hInt
    let L := coordinateLine j y
    change Integrable (fun t : ℝ => W (L t)) at hInt
    change (∫ t : ℝ, W (L t)) = 0
    have hD (t : ℝ) : HasDerivAt (fun a => u (L a) * φ (L a)) (W (L t)) t := by
      have hφt : HasDerivAt (fun a => φ (L a)) (dφ (L t)) t :=
        HasFDerivAt.comp_hasDerivAt t (hφ.differentiable (by simp) (L t)).hasFDerivAt
          (hasDerivAt_coordinateLine j y t)
      convert (hdy t).mul hφt using 1 <;> first | rfl | simp [W, L, add_comm]
    have hout (t : ℝ) (ht : ¬ |t| < 2) : L t ∉ disk 3 := by
      intro hmem
      apply ht
      simpa [L, coordinateLine] using coordinate_lt_two_of_mem_disk hmem j
    have hSupp : Function.support (fun t : ℝ => W (L t)) ⊆ Ioc (-2 : ℝ) 2 := by
      intro t ht
      have habs : |t| < 2 := by
        by_contra hh
        have hz := hout t hh
        exact ht (by simp [W, test_eq_zero_outside hdφS hz, test_eq_zero_outside hφS hz])
      exact ⟨(abs_lt.mp habs).1, (abs_lt.mp habs).2.le⟩
    calc
      _ = ∫ t in Ioc (-2 : ℝ) 2, W (L t) := (integral_restrict_of_support measurableSet_Ioc hSupp).symm
      _ = ∫ t in (-2 : ℝ)..2, W (L t) := (intervalIntegral.integral_of_le (by norm_num)).symm
      _ = u (L 2) * φ (L 2) - u (L (-2)) * φ (L (-2)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) hInt.intervalIntegrable
      _ = 0 := by
        simp [test_eq_zero_outside hφS (hout 2 (by norm_num)),
          test_eq_zero_outside hφS (hout (-2) (by norm_num))]
  change (∫ x in disk 3, u x * dφ x) = -(∫ x in disk 3, g x * φ x)
  rw [integral_restrict_of_support isOpen_disk_three.measurableSet (test_product_support hdφS),
    integral_restrict_of_support isOpen_disk_three.measurableSet (test_product_support hφS)]
  change (∫ x, u x * dφ x + g x * φ x) = 0 at hzero
  rw [integral_add huφ hgφ] at hzero
  linarith

end OMA.MO286784

end Integration

section ConeSobolev

/-! The Cartesian cone and its actual Jacobian satisfy the weak Sobolev definitions. -/

open MeasureTheory Set Filter
open scoped BigOperators Topology


namespace OMA.MO286784

open OMA.S_mo_286784

theorem ae_coneJacobian_gram : ∀ᵐ x ∂(volume.restrict (disk 3)),
    (coneJacobian x).transpose * coneJacobian x = 1 := by
  filter_upwards [ae_restrict_of_ae ae_offAxis] with x hx
  exact coneJacobian_gram hx

private theorem ae_line_offAxis (j : Fin 3) : ∀ᵐ y : Coordinates 2 ∂volume,
    ∀ t, OffAxis (coordinateLine j y t) := by
  have hset : {y : Coordinates 2 | y 0 = 0} =
      Set.pi Set.univ (fun k : Fin 2 => if k = 0 then ({0} : Set ℝ) else Set.univ) := by
    ext y
    constructor
    · intro hy
      refine mem_pi.mpr fun k _ => ?_
      by_cases hk : k = 0
      · simpa [hk] using hy
      · simp [hk]
    · intro hy
      simpa using mem_pi.mp hy 0 (mem_univ _)
  have hzero : volume {y : Coordinates 2 | y 0 = 0} = 0 := by
    rw [hset, volume_pi_pi]
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
    simp
  have hne : ∀ᵐ y : Coordinates 2 ∂volume, y 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  filter_upwards [hne] with y hy
  intro t
  fin_cases j
  · change 0 < t ^ 2 + y 0 ^ 2
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  · change 0 < y 0 ^ 2 + t ^ 2
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)
  · change 0 < y 0 ^ 2 + y 1 ^ 2
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)

private theorem coneCoordinate_measurable (i : Fin 5) : Measurable (fun x => cartesianCone x i) := by
  fin_cases i <;> simp [cartesianCone, radius, rotCos, rotSin] <;> fun_prop

private theorem coneCoordinate_memLp (i : Fin 5) :
    MemLp (fun x => cartesianCone x i) 2 (volume.restrict (disk 3)) := by
  apply MemLp.of_bound (coneCoordinate_measurable i).aestronglyMeasurable 1
  filter_upwards [ae_restrict_of_ae ae_offAxis, ae_restrict_mem isOpen_disk_three.measurableSet]
    with x hx hxD
  obtain ⟨r, t, θ, hr, ht, htπ, rfl⟩ := exists_polarDomain hx
  have hradSq : radius (polarDomain r t θ) ^ 2 = ∑ j, (polarDomain r t θ j) ^ 2 := by
    unfold radius
    rw [Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_succ, add_assoc]
  have hrlt : r < 1 := by
    change (∑ j, (polarDomain r t θ j) ^ 2) < 1 at hxD
    rw [← hradSq, radius_polarDomain hr.le] at hxD
    nlinarith [sq_nonneg (r - 1)]
  have hs : ‖polarSphere t θ i‖ ≤ 1 := by
    have hsum : ∑ j, (polarSphere t θ j) ^ 2 = 1 := by
      simpa [dot, pow_two] using polarSphere_unit t θ
    have hle : (polarSphere t θ i) ^ 2 ≤ ∑ j, (polarSphere t θ j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hsum] at hle
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (polarSphere t θ i), abs_nonneg (polarSphere t θ i)]
  rw [cartesianCone_polarDomain hr, polarCone, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left hs hr.le).trans (by simpa using hrlt.le)

private theorem coneJacobian_measurable (i : Fin 5) (j : Fin 3) :
    Measurable (fun x => coneJacobian x i j) :=
  (measurable_pi_apply i).comp (measurable_fderiv_apply_const ℝ cartesianCone (Pi.single j 1))

private theorem coneJacobian_memLp (i : Fin 5) (j : Fin 3) :
    MemLp (fun x => coneJacobian x i j) 2 (volume.restrict (disk 3)) := by
  apply MemLp.of_bound (coneJacobian_measurable i j).aestronglyMeasurable 1
  filter_upwards [ae_coneJacobian_gram] with x hx
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j j) hx
  have hsum : ∑ a, (coneJacobian x a j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using h
  have hle : (coneJacobian x i j) ^ 2 ≤ ∑ a, (coneJacobian x a j) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (coneJacobian x a j)) (Finset.mem_univ i)
  rw [hsum] at hle
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (coneJacobian x i j), abs_nonneg (coneJacobian x i j)]

private def coneSecondPartial (i : Fin 5) (j k : Fin 3) (x : Coordinates 3) : ℝ :=
  fderiv ℝ (fun y => coneJacobian y i j) x (Pi.single k 1)

private theorem coneSecondPartial_memLp (i : Fin 5) (j k : Fin 3) :
    MemLp (coneSecondPartial i j k) 2 (volume.restrict (disk 3)) := by
  have hmeas : Measurable (coneSecondPartial i j k) :=
    measurable_fderiv_apply_const ℝ (fun y => coneJacobian y i j) (Pi.single k 1)
  obtain ⟨C, _, hC⟩ := coneJacobian_boundDerivative i j
  let v : Coordinates 3 := Pi.single k 1
  apply memLp_two_of_inverse_norm_bound hmeas.aestronglyMeasurable (C := C * ‖v‖)
  filter_upwards [ae_restrict_of_ae ae_offAxis] with x hx
  calc
    ‖coneSecondPartial i j k x‖ ≤ ‖fderiv ℝ (fun y => coneJacobian y i j) x‖ * ‖v‖ :=
      (fderiv ℝ (fun y => coneJacobian y i j) x).le_opNorm v
    _ ≤ (C * ‖x‖⁻¹) * ‖v‖ := mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
    _ = (C * ‖v‖) * ‖x‖⁻¹ := by ring

private theorem coneJacobian_contDiffAt {x : Coordinates 3} (hx : OffAxis x) (i : Fin 5) (j : Fin 3) :
    ContDiffAt ℝ ⊤ (fun y => coneJacobian y i j) x := by
  have h := ((cartesianCone_contDiffAt hx).fderiv_right (m := ⊤) le_top).clm_apply
    (contDiffAt_const (c := Pi.single j (1 : ℝ)))
  exact (ContinuousLinearMap.proj i : Vector5 →L[ℝ] ℝ).contDiff.contDiffAt.comp x h

private theorem coneCoordinate_weakPartial (i : Fin 5) (j : Fin 3) :
    WeakPartial (fun x => cartesianCone x i) (fun x => coneJacobian x i j) j := by
  apply weakPartial_of_ae_coordinate_lines j
    ((coneCoordinate_memLp i).integrable (by norm_num)) ((coneJacobian_memLp i j).integrable (by norm_num))
  filter_upwards [ae_line_offAxis j] with y hy
  intro t
  let x := coordinateLine j y t
  have hF := ((cartesianCone_contDiffAt (hy t)).differentiableAt (by simp)).hasFDerivAt
  let P : Vector5 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hComp : HasFDerivAt (fun z => cartesianCone z i)
      (P.comp (fderiv ℝ cartesianCone x)) (coordinateLine j y t) :=
    P.hasFDerivAt.comp (coordinateLine j y t) hF
  exact hComp.comp_hasDerivAt t (hasDerivAt_coordinateLine j y t)

private theorem coneJacobian_weakPartial (i : Fin 5) (j k : Fin 3) :
    WeakPartial (fun x => coneJacobian x i j) (coneSecondPartial i j k) k := by
  apply weakPartial_of_ae_coordinate_lines k
    ((coneJacobian_memLp i j).integrable (by norm_num))
    ((coneSecondPartial_memLp i j k).integrable (by norm_num))
  filter_upwards [ae_line_offAxis k] with y hy
  intro t
  exact HasFDerivAt.comp_hasDerivAt t (l := fun z => coneJacobian z i j)
    ((coneJacobian_contDiffAt (hy t) i j).differentiableAt (by simp)).hasFDerivAt
    (hasDerivAt_coordinateLine k y t)

theorem cartesianCone_W22Jacobian : W22Jacobian cartesianCone coneJacobian := by
  refine ⟨coneCoordinate_memLp, fun i j => ⟨?_, coneCoordinate_weakPartial i j⟩⟩
  exact ⟨coneJacobian_memLp i j, fun k =>
    ⟨coneSecondPartial i j k, coneSecondPartial_memLp i j k, coneJacobian_weakPartial i j k⟩⟩

end OMA.MO286784

end ConeSobolev

section NormalTopology

/-! A determinant test for normal vectors on each meridian. -/

open Set
open scoped BigOperators Topology


namespace OMA.MO286784

private def normalBasisVector (i : Fin 5) : Vector5 := Pi.single i 1

private def augmentedFrame (t : ℝ) (u : Vector5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i => ![polarSphere t 0 i, polarMeridian t 0 i, polarUnitLongitude t 0 i,
    normalBasisVector 2 i, u i]

private def minorRows (t : ℝ) (i : Fin 5) : Matrix (Fin 3) (Fin 3) ℝ :=
  (targetFrame t 0).submatrix (![(0 : Fin 5), 1, i]) id

private def detFourth (t : ℝ) : ℝ := (augmentedFrame t (normalBasisVector 3)).det

private def detFifth (t : ℝ) : ℝ := (augmentedFrame t (normalBasisVector 4)).det

private theorem detFourth_eq_minor (t : ℝ) : detFourth t = (minorRows t 4).det := by
  rw [detFourth, Matrix.det_succ_column _ (4 : Fin 5), Finset.sum_eq_single (3 : Fin 5)]
  · rw [Matrix.det_succ_column _ (3 : Fin 4), Finset.sum_eq_single (2 : Fin 4)]
    · have hminor :
          (((augmentedFrame t (normalBasisVector 3)).submatrix (3 : Fin 5).succAbove
            (4 : Fin 5).succAbove).submatrix (2 : Fin 4).succAbove (3 : Fin 4).succAbove) =
            minorRows t 4 := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [hminor]
      have hOuter : augmentedFrame t (normalBasisVector 3) 3 4 = 1 := by
        simp [augmentedFrame, normalBasisVector]
      have hInner : ((augmentedFrame t (normalBasisVector 3)).submatrix (3 : Fin 5).succAbove
          (4 : Fin 5).succAbove) 2 3 = 1 := by
        change augmentedFrame t (normalBasisVector 3) 2 3 = 1
        simp [augmentedFrame, normalBasisVector]
      rw [hOuter, hInner]
      norm_num
    · intro b _ hb
      fin_cases b <;> simp [augmentedFrame, normalBasisVector, Matrix.submatrix,
        Fin.succAbove, Pi.single_apply] at hb ⊢
    · simp
  · intro b _ hb
    simp [augmentedFrame, normalBasisVector, Pi.single_eq_of_ne hb]
  · simp

private theorem detFifth_eq_minor (t : ℝ) : detFifth t = -(minorRows t 3).det := by
  rw [detFifth, Matrix.det_succ_column _ (4 : Fin 5), Finset.sum_eq_single (4 : Fin 5)]
  · rw [Matrix.det_succ_column _ (3 : Fin 4), Finset.sum_eq_single (2 : Fin 4)]
    · have hminor :
          (((augmentedFrame t (normalBasisVector 4)).submatrix (4 : Fin 5).succAbove
            (4 : Fin 5).succAbove).submatrix (2 : Fin 4).succAbove (3 : Fin 4).succAbove) =
            minorRows t 3 := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [hminor]
      have hOuter : augmentedFrame t (normalBasisVector 4) 4 4 = 1 := by
        simp [augmentedFrame, normalBasisVector]
      have hInner : ((augmentedFrame t (normalBasisVector 4)).submatrix (4 : Fin 5).succAbove
          (4 : Fin 5).succAbove) 2 3 = 1 := by
        change augmentedFrame t (normalBasisVector 4) 2 3 = 1
        simp [augmentedFrame, normalBasisVector]
      rw [hOuter, hInner]
      norm_num
    · intro b _ hb
      fin_cases b <;> simp [augmentedFrame, normalBasisVector, Matrix.submatrix,
        Fin.succAbove, Pi.single_apply] at hb ⊢
    · simp
  · intro b _ hb
    simp [augmentedFrame, normalBasisVector, Pi.single_eq_of_ne hb]
  · simp

private theorem detFourth_eq (t : ℝ) : detFourth t = Real.cos t * (1 - Real.sin t ^ 2 / 6) := by
  have hM : meridianProjection t = Matrix.diagonal ![Real.sqrt 3, Real.sqrt 3, 1] * minorRows t 4 := by
    ext i j
    rw [Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> first | rfl | simp [meridianProjection, minorRows, targetFrame]
  have hd := meridianProjection_det t
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ] at hd
  simp [Fin.prod_univ_succ, ← pow_two, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))] at hd
  rw [detFourth_eq_minor]
  linarith only [hd]

private theorem detFifth_ne_zero_of_cos_zero {t : ℝ} (ht : t ∈ Icc 0 Real.pi)
    (hc : Real.cos t = 0) : detFifth t ≠ 0 := by
  have hs : Real.sin t = 1 := by
    have h0 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t - 1)]
  have h2 := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  have h3 := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have h2p := Real.sqrt_pos.2 (by norm_num : 0 < (2 : ℝ))
  have h3p := Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ))
  have hd : detFifth t = Real.sqrt 2 / Real.sqrt 3 := by
    rw [detFifth_eq_minor, Matrix.det_fin_three]
    simp [minorRows, targetFrame, polarSphere, polarMeridian, polarUnitLongitude, pack, rotCos, rotSin,
      hc, hs, phase]
    field_simp [h3p.ne']
    ring_nf
    norm_num [h2, h3]
  rw [hd]
  exact (div_pos h2p h3p).ne'

private theorem detFifth_north : detFifth 0 = 0 := by
  rw [detFifth]
  apply Matrix.det_zero_of_column_eq (i := 0) (j := 4) (by decide)
  intro i
  simp [augmentedFrame, polarSphere_north, normalBasisVector]

private theorem detFifth_south : detFifth Real.pi = 0 := by
  rw [detFifth]
  apply Matrix.det_zero_of_column_eq (i := 0) (j := 4) (by decide)
  intro i
  simp [augmentedFrame, polarSphere_south, normalBasisVector]

private def meridionalTest (t : ℝ) : Vector5 :=
  detFourth t • normalBasisVector 3 + detFifth t • normalBasisVector 4

private theorem augmented_updateCol (t : ℝ) (u : Vector5) :
    (augmentedFrame t 0).updateCol 4 u = augmentedFrame t u := by
  ext i j
  fin_cases j <;> simp [augmentedFrame, Matrix.updateCol]

private theorem augmented_test_det (t : ℝ) :
    (augmentedFrame t (meridionalTest t)).det = detFourth t ^ 2 + detFifth t ^ 2 := by
  rw [← augmented_updateCol, meridionalTest, Matrix.det_updateCol_add,
    Matrix.det_updateCol_smul, Matrix.det_updateCol_smul,
    augmented_updateCol, augmented_updateCol, ← detFourth, ← detFifth]
  ring

private theorem augmented_test_det_pos {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    0 < (augmentedFrame t (meridionalTest t)).det := by
  rw [augmented_test_det]
  by_cases hc : Real.cos t = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (detFifth_ne_zero_of_cos_zero ht hc))
  · have hk : 0 < 1 - Real.sin t ^ 2 / 6 := by
      nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
    have h4 : detFourth t ≠ 0 := by rw [detFourth_eq]; exact mul_ne_zero hc hk.ne'
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h4) (sq_nonneg _)

private theorem continuousOn_detFifth : ContinuousOn detFifth (Icc 0 Real.pi) := by
  have h (i j : Fin 3) : ContinuousOn (fun t => minorRows t 3 i j) (Icc 0 Real.pi) := by
    let row := (![0, 1, 3] : Fin 3 → Fin 5) i
    fin_cases j
    · exact continuousOn_pi.mp continuousOn_polarSphere_meridian row
    · exact continuousOn_pi.mp continuousOn_polarMeridian_meridian row
    · exact continuousOn_pi.mp continuousOn_polarUnitLongitude_meridian row
  rw [show detFifth = (fun t => -(minorRows t 3).det) from funext detFifth_eq_minor]
  simp_rw [Matrix.det_fin_three]
  repeat' first
    | exact h _ _
    | apply ContinuousOn.neg
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.mul

private theorem dot_basis (i : Fin 5) (v : Vector5) : dot (normalBasisVector i) v = v i := by
  simp [dot, normalBasisVector, Pi.single_apply, ite_mul]

private theorem dot_meridionalTest (t : ℝ) (v : Vector5) :
    dot (meridionalTest t) v = detFourth t * v 3 + detFifth t * v 4 := by
  have h : dot (detFourth t • normalBasisVector 3 + detFifth t • normalBasisVector 4) v =
      dot (detFourth t • normalBasisVector 3) v + dot (detFifth t • normalBasisVector 4) v := by
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [meridionalTest, h, dot_smul_left, dot_smul_left, dot_basis, dot_basis]

private theorem rotation_zero (v : Vector5) : targetRotate 0 v = v := by
  funext i
  fin_cases i <;> simp [targetRotate, pack, rotCos, rotSin]

private theorem rotation_full_turn (v : Vector5) : targetRotate (-(2 * Real.pi)) v = v := by
  funext i
  fin_cases i <;> norm_num [targetRotate, pack, rotCos, rotSin, Real.cos_two_mul, Real.sin_two_mul] <;> rfl

private theorem rotation_second_north (θ : ℝ) (v : Vector5) :
    (⟨targetRotate (-θ) v 2, targetRotate (-θ) v 3⟩ : ℂ) =
      Complex.exp ((↑(-2 * θ) : ℂ) * Complex.I) * (⟨v 2, v 3⟩ : ℂ) := by
  apply Complex.ext <;> simp [targetRotate, pack, rotCos, rotSin, Complex.exp_re, Complex.exp_im,
    Complex.mul_re, Complex.mul_im, mul_neg] <;> ring

private theorem rotation_second_south (θ : ℝ) (v : Vector5) :
    (⟨targetRotate (-θ) v 2, -targetRotate (-θ) v 3⟩ : ℂ) =
      Complex.exp ((↑(2 * θ) : ℂ) * Complex.I) * (⟨v 2, -v 3⟩ : ℂ) := by
  apply Complex.ext <;> simp [targetRotate, pack, rotCos, rotSin, Complex.exp_re, Complex.exp_im,
    Complex.mul_re, Complex.mul_im, mul_neg] <;> ring

def colatitude (p : unitInterval × unitInterval) : ℝ := Real.pi * (p.1 : ℝ)

def azimuth (p : unitInterval × unitInterval) : ℝ := 2 * Real.pi * (p.2 : ℝ)

theorem colatitude_mem (p : unitInterval × unitInterval) : colatitude p ∈ Icc 0 Real.pi := by
  refine ⟨mul_nonneg Real.pi_pos.le p.1.prop.1, ?_⟩
  simpa [colatitude] using mul_le_mul_of_nonneg_left p.1.prop.2 Real.pi_pos.le

/-- The spherical tangent frames do not admit a continuous unit normal on the sphere. -/
theorem no_continuous_polar_normal
    (n : unitInterval × unitInterval → Vector5) (hn : Continuous n)
    (hunit : ∀ p, dot (n p) (n p) = 1)
    (horth : ∀ p, (targetFrame (colatitude p) (azimuth p)).transpose.mulVec (n p) = 0)
    (hperiodic : ∀ a, n (a, 0) = n (a, 1))
    (hnorth : ∀ a, n (0, a) = n (0, 0)) (hsouth : ∀ a, n (1, a) = n (1, 0)) : False := by
  let v (p : unitInterval × unitInterval) := targetRotate (-(azimuth p)) (n p)
  let u (p : unitInterval × unitInterval) : ℂ :=
    ⟨v p 2, detFourth (colatitude p) * v p 3 + detFifth (colatitude p) * v p 4⟩
  have hAz : Continuous azimuth := by unfold azimuth; fun_prop
  have hv : Continuous v := continuous_targetRotate.comp (hAz.neg.prodMk hn)
  have hv2 : Continuous (fun p => v p 2) := (continuous_apply 2).comp hv
  have hv3 : Continuous (fun p => v p 3) := (continuous_apply 3).comp hv
  have hv4 : Continuous (fun p => v p 4) := (continuous_apply 4).comp hv
  have hl : Continuous colatitude := by unfold colatitude; fun_prop
  have hd4 : Continuous (fun p => detFourth (colatitude p)) := by
    simp_rw [detFourth_eq]
    fun_prop
  have hd5 : Continuous (fun p => detFifth (colatitude p)) :=
    continuousOn_detFifth.comp_continuous hl colatitude_mem
  have hu : Continuous u := by
    unfold u
    exact Complex.equivRealProdCLM.symm.continuous.comp (hv2.prodMk ((hd4.mul hv3).add (hd5.mul hv4)))
  have hne (p : unitInterval × unitInterval) : u p ≠ 0 := by
    intro he
    have h2 : v p 2 = 0 := congrArg Complex.re he
    have h45 : detFourth (colatitude p) * v p 3 + detFifth (colatitude p) * v p 4 = 0 :=
      congrArg Complex.im he
    let M := augmentedFrame (colatitude p) (meridionalTest (colatitude p))
    have hMd : M.transpose.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact (augmented_test_det_pos (colatitude_mem p)).ne'
    have hv0 : M.transpose.mulVec (v p) = 0 := by
      funext j
      fin_cases j
      · change dot (polarSphere (colatitude p) 0) (v p) = 0
        dsimp only [v]
        rw [dot_comm, dot_targetRotate_neg, targetRotate_polarSphere, dot_comm]
        exact congrFun (horth p) 0
      · change dot (polarMeridian (colatitude p) 0) (v p) = 0
        dsimp only [v]
        rw [dot_comm, dot_targetRotate_neg, targetRotate_polarMeridian, dot_comm]
        exact congrFun (horth p) 1
      · change dot (polarUnitLongitude (colatitude p) 0) (v p) = 0
        dsimp only [v]
        rw [dot_comm, dot_targetRotate_neg, targetRotate_polarUnitLongitude, dot_comm]
        exact congrFun (horth p) 2
      · change dot (normalBasisVector 2) (v p) = 0
        rw [dot_basis, h2]
      · change dot (meridionalTest (colatitude p)) (v p) = 0
        rw [dot_meridionalTest, h45]
    have hvzero : v p = 0 := Matrix.mulVec_injective_of_det_ne_zero hMd (by simpa using hv0)
    have hrot : dot (v p) (v p) = 1 := (dot_targetRotate_self (-(azimuth p)) (n p)).trans (hunit p)
    simp [hvzero, dot] at hrot
  have hloop (a : unitInterval) : u (a, 0) = u (a, 1) := by
    simp [u, v, azimuth, colatitude, rotation_zero, rotation_full_turn, hperiodic a]
  let cNorth : ℂ := ⟨n (0, 0) 2, n (0, 0) 3⟩
  let cSouth : ℂ := ⟨n (1, 0) 2, -n (1, 0) 3⟩
  have hN : cNorth ≠ 0 := by
    simpa [cNorth, u, v, colatitude, azimuth, rotation_zero, detFourth_eq, detFifth_north] using hne (0, 0)
  have hS : cSouth ≠ 0 := by
    simpa [cSouth, u, v, colatitude, azimuth, rotation_zero, detFourth_eq, detFifth_south] using hne (1, 0)
  have hstart (a : unitInterval) : u (0, a) = Complex.exp (linearLift (-2) (Complex.log cNorth) a) := by
    have h := rotation_second_north (azimuth (0, a)) (n (0, 0))
    have hmain : u (0, a) = Complex.exp ((↑(-2 * azimuth (0, a)) : ℂ) * Complex.I) * cNorth := by
      simpa [u, v, colatitude, hnorth a, detFourth_eq, detFifth_north, cNorth] using h
    rw [hmain, linearLift, Complex.exp_add, Complex.exp_log hN, mul_comm cNorth]
    congr 2
    norm_num [azimuth, fullTurn]
    ring
  have hend (a : unitInterval) : u (1, a) = Complex.exp (linearLift 2 (Complex.log cSouth) a) := by
    have h := rotation_second_south (azimuth (1, a)) (n (1, 0))
    have hmain : u (1, a) = Complex.exp ((↑(2 * azimuth (1, a)) : ℂ) * Complex.I) * cSouth := by
      simpa [u, v, colatitude, hsouth a, detFourth_eq, detFifth_south, cSouth] using h
    rw [hmain, linearLift, Complex.exp_add, Complex.exp_log hS, mul_comm cSouth]
    congr 2
    norm_num [azimuth, fullTurn]
    ring
  have hc := equal_endpoint_turns u hu hne hloop (-2) 2 (Complex.log cNorth) (Complex.log cSouth) hstart hend
  norm_num at hc

end OMA.MO286784

end NormalTopology

section NormalProjection

/-! The cone's tangent-plane projection, extended across both polar rays. -/

open Set Filter
open scoped BigOperators Topology


namespace OMA.MO286784

def tangentProjection (x : Vector3) : Matrix (Fin 5) (Fin 5) ℝ :=
  coneJacobian x * (coneJacobian x).transpose

private theorem continuousOn_mul_transpose {X : Type*} [TopologicalSpace X] {D : Set X}
    {J : X → Matrix (Fin 5) (Fin 3) ℝ} (hJ : ContinuousOn J D) :
    ContinuousOn (fun x => J x * (J x).transpose) D := by
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  change ContinuousOn (fun x => ∑ k, J x i k * J x j k) D
  apply continuousOn_finsetSum
  intro k _
  exact (continuousOn_pi.mp (continuousOn_pi.mp hJ i) k).mul
    (continuousOn_pi.mp (continuousOn_pi.mp hJ j) k)

theorem continuousOn_tangentProjection : ContinuousOn tangentProjection {x : Vector3 | x ≠ 0} := by
  have hJ : ContinuousOn coneJacobian {x : Vector3 | x ≠ 0} := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j x hx
    have hD := ((cartesianCone_contDiffAt_one (radius_pos hx)).fderiv_right (m := 0)
      (by simp)).continuousAt
    exact ((continuous_apply i).continuousAt.comp (hD.clm_apply continuousAt_const)).continuousWithinAt
  exact continuousOn_mul_transpose hJ

private theorem continuousOn_targetFrame_latitude (θ : ℝ) :
    ContinuousOn (fun t => targetFrame t θ) (Icc 0 Real.pi) := by
  have hrot : Continuous (targetRotate θ) := continuous_targetRotate.comp
    (continuous_const.prodMk continuous_id)
  have hP : ContinuousOn (fun t => polarSphere t θ) (Icc 0 Real.pi) := by
    simpa only [Function.comp_def, targetRotate_polarSphere] using hrot.comp_continuousOn
      continuousOn_polarSphere_meridian
  have hM : ContinuousOn (fun t => polarMeridian t θ) (Icc 0 Real.pi) := by
    simpa only [Function.comp_def, targetRotate_polarMeridian] using hrot.comp_continuousOn
      continuousOn_polarMeridian_meridian
  have hL : ContinuousOn (fun t => polarUnitLongitude t θ) (Icc 0 Real.pi) := by
    simpa only [Function.comp_def, targetRotate_polarUnitLongitude] using hrot.comp_continuousOn
      continuousOn_polarUnitLongitude_meridian
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  fin_cases j
  · simpa [targetFrame] using continuousOn_pi.mp hP i
  · simpa [targetFrame] using continuousOn_pi.mp hM i
  · simpa [targetFrame] using continuousOn_pi.mp hL i

theorem tangentProjection_polar {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 Real.pi) (θ : ℝ) :
    tangentProjection (polarDomain r t θ) = targetFrame t θ * (targetFrame t θ).transpose := by
  let A (s : ℝ) := tangentProjection (polarDomain r s θ)
  let B (s : ℝ) := targetFrame s θ * (targetFrame s θ).transpose
  have hA : ContinuousOn A (Icc 0 Real.pi) := by
    apply continuousOn_tangentProjection.comp
    · have hc : Continuous (fun s => polarDomain r s θ) := by
        apply continuous_pi
        intro i
        fin_cases i <;> simp [polarDomain] <;> fun_prop
      exact hc.continuousOn
    · intro s _
      change polarDomain r s θ ≠ 0
      intro h0
      have h := radius_polarDomain hr.le s θ
      simp [h0, radius] at h
      exact hr.ne' h.symm
  have hB : ContinuousOn B (Icc 0 Real.pi) :=
    continuousOn_mul_transpose (continuousOn_targetFrame_latitude θ)
  have he : EqOn A B (Ioo 0 Real.pi) := by
    intro s hs
    change tangentProjection (polarDomain r s θ) = B s
    rw [tangentProjection, coneJacobian_polar_eq hr hs.1 hs.2 θ, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc ((sourceFrame s θ).transpose),
      sourceFrame_transpose_mul, Matrix.one_mul]
  have hClosure : closure (Ioo (0 : ℝ) Real.pi) = Icc 0 Real.pi := closure_Ioo Real.pi_pos.ne
  exact he.of_subset_closure hA hB Ioo_subset_Icc_self (by rw [hClosure]) ht

theorem sourceRadial_ne_zero (t θ : ℝ) : sourceRadial t θ ≠ 0 := by
  have h : (sourceRadial t θ 0) ^ 2 + (sourceRadial t θ 1) ^ 2 + (sourceRadial t θ 2) ^ 2 = 1 := by
    simp [sourceRadial]
    linear_combination Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq t
  intro h0
  simp [h0] at h

def cubeSurfacePoint (a : ℝ) (p : unitInterval × unitInterval) : Vector3 :=
  let ω := sourceRadial (colatitude p) (azimuth p)
  (a / ‖ω‖) • ω

theorem continuous_cubeSurfacePoint (a : ℝ) : Continuous (cubeSurfacePoint a) := by
  have hω : Continuous (fun p : unitInterval × unitInterval => sourceRadial (colatitude p) (azimuth p)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [sourceRadial, colatitude, azimuth] <;> fun_prop
  exact (continuous_const.div hω.norm (fun p => norm_ne_zero_iff.2 (sourceRadial_ne_zero _ _))).smul hω

theorem norm_cubeSurfacePoint {a : ℝ} (ha : 0 ≤ a) (p : unitInterval × unitInterval) :
    ‖cubeSurfacePoint a p‖ = a := by
  let ω := sourceRadial (colatitude p) (azimuth p)
  have hω : ‖ω‖ ≠ 0 := norm_ne_zero_iff.2 (sourceRadial_ne_zero _ _)
  change ‖(a / ‖ω‖) • ω‖ = a
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha (norm_nonneg _)), div_mul_cancel₀ _ hω]

theorem cubeSurfacePoint_periodic (a : ℝ) (p : unitInterval) :
    cubeSurfacePoint a (p, 0) = cubeSurfacePoint a (p, 1) := by
  simp [cubeSurfacePoint, sourceRadial, colatitude, azimuth]

theorem cubeSurfacePoint_north (a : ℝ) (p : unitInterval) :
    cubeSurfacePoint a (0, p) = cubeSurfacePoint a (0, 0) := by
  simp [cubeSurfacePoint, sourceRadial, colatitude]

theorem cubeSurfacePoint_south (a : ℝ) (p : unitInterval) :
    cubeSurfacePoint a (1, p) = cubeSurfacePoint a (1, 0) := by
  simp [cubeSurfacePoint, sourceRadial, colatitude]

theorem tangentProjection_cubeSurfacePoint {a : ℝ} (ha : 0 < a) (p : unitInterval × unitInterval) :
    tangentProjection (cubeSurfacePoint a p) =
      targetFrame (colatitude p) (azimuth p) * (targetFrame (colatitude p) (azimuth p)).transpose := by
  let r := a / ‖sourceRadial (colatitude p) (azimuth p)‖
  have hr : 0 < r := div_pos ha (norm_pos_iff.2 (sourceRadial_ne_zero _ _))
  have he : cubeSurfacePoint a p = polarDomain r (colatitude p) (azimuth p) := by
    funext i
    fin_cases i <;> simp [cubeSurfacePoint, polarDomain, sourceRadial, r, smul_eq_mul, mul_assoc]
  rw [he]
  exact tangentProjection_polar hr (colatitude_mem p) (azimuth p)

end OMA.MO286784

end NormalProjection

section Mollifier

/-! Local convolution of the weak derivatives from the statement. -/

open MeasureTheory Set Filter
open scoped Convolution Topology ContDiff


namespace OMA.MO286784

open OMA.S_mo_286784

def extendFromDisk (f : Coordinates 3 → ℝ) : Coordinates 3 → ℝ := (disk 3).indicator f

theorem integrable_extendFromDisk {f : Coordinates 3 → ℝ} (hf : IntegrableOn f (disk 3)) :
    Integrable (extendFromDisk f) := (integrable_indicator_iff isOpen_disk_three.measurableSet).2 hf

def mollify (b : ContDiffBump (0 : Coordinates 3)) (f : Coordinates 3 → ℝ) : Coordinates 3 → ℝ :=
  b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem mollify_eq_integral (b : ContDiffBump (0 : Coordinates 3)) (f : Coordinates 3 → ℝ)
    (x : Coordinates 3) : mollify b f x = ∫ y, b.normed volume (x - y) * f y := by
  rw [mollify, convolution_eq_swap]
  rfl

theorem mollify_smooth (b : ContDiffBump (0 : Coordinates 3)) {f : Coordinates 3 → ℝ}
    (hf : Integrable f) : ContDiff ℝ ∞ (mollify b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hf.locallyIntegrable

private theorem kernel_support (b : ContDiffBump (0 : Coordinates 3)) (x : Coordinates 3) :
    tsupport (fun y => b.normed volume (x - y)) ⊆ Metric.closedBall x b.rOut := by
  refine (tsupport_comp_subset_preimage (b.normed volume) (by fun_prop)).trans ?_
  rw [ContDiffBump.tsupport_normed_eq]
  intro y hy
  simpa only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_sub_rev] using hy

private theorem kernel_dir_deriv (b : ContDiffBump (0 : Coordinates 3)) (x y : Coordinates 3)
    (v : Coordinates 3) :
    fderiv ℝ (fun z => b.normed volume (x - z)) y v =
      -fderiv ℝ (b.normed volume) (x - y) v := by
  have hd : HasFDerivAt (fun z => x - z) (-(ContinuousLinearMap.id ℝ (Coordinates 3))) y := by
    exact (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y) |>.congr_fderiv (by simp)
  have hb : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hc : fderiv ℝ (fun z => b.normed volume (x - z)) y =
      (fderiv ℝ (b.normed volume) (x - y)).comp (-(ContinuousLinearMap.id ℝ (Coordinates 3))) :=
    ((hb.differentiable one_ne_zero (x - y)).hasFDerivAt.comp y hd).fderiv
  rw [hc]
  simp

private theorem mollify_fderiv_eq_integral (b : ContDiffBump (0 : Coordinates 3))
    {f : Coordinates 3 → ℝ} (hf : Integrable f) (x v : Coordinates 3) :
    fderiv ℝ (mollify b f) x v = ∫ y, fderiv ℝ (b.normed volume) (x - y) v * f y := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hb : ContDiff ℝ 1 (b.normed volume) := b.contDiff_normed
  have hd := b.hasCompactSupport_normed.hasFDerivAt_convolution_left L hb hf.locallyIntegrable x
  change (fderiv ℝ ((b.normed volume) ⋆[L, volume] f) x) v = _
  rw [hd.fderiv, convolution_eq_swap]
  let ψ (y : Coordinates 3) := (L.precompL (Coordinates 3)) (fderiv ℝ (b.normed volume) (x - y)) (f y)
  have hDcont : Continuous (fun y => fderiv ℝ (b.normed volume) (x - y)) :=
    (hb.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have hDK : HasCompactSupport (fun y => fderiv ℝ (b.normed volume) (x - y)) := by
    exact ((b.hasCompactSupport_normed (μ := volume)).fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)
  have hint : Integrable ψ := by
    have htop := hDcont.memLp_top_of_hasCompactSupport hDK volume
    apply (hf.smul_of_top_left htop).congr
    filter_upwards with y
    ext a
    simp [ψ, L, smul_eq_mul, mul_comm]
  change (∫ y, ψ y) v = _
  rw [ContinuousLinearMap.integral_apply hint]
  apply integral_congr_ae
  filter_upwards with y
  simp [ψ, L, smul_eq_mul]

theorem mollify_weakPartial (b : ContDiffBump (0 : Coordinates 3))
    {f g : Coordinates 3 → ℝ} {j : Fin 3} (hf : IntegrableOn f (disk 3))
    (hWeak : WeakPartial f g j) (x : Coordinates 3)
    (hx : Metric.closedBall x b.rOut ⊆ disk 3) :
    fderiv ℝ (mollify b (extendFromDisk f)) x (Pi.single j 1) =
      mollify b (extendFromDisk g) x := by
  let ψ (y : Coordinates 3) := b.normed volume (x - y)
  have hcs : tsupport ψ ⊆ Metric.closedBall x b.rOut := kernel_support b x
  have hcomp : HasCompactSupport ψ := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) hcs
  have hc : ContDiff ℝ ∞ ψ := b.contDiff_normed.comp (by fun_prop)
  have he := hWeak ψ hc hcomp (hcs.trans hx)
  have hder := kernel_dir_deriv b x
  simp only [ψ, hder, mul_neg, integral_neg, neg_inj] at he
  rw [mollify_fderiv_eq_integral b (integrable_extendFromDisk hf), mollify_eq_integral]
  have hExchange (k u : Coordinates 3 → ℝ) :
      (∫ y, k y * extendFromDisk u y) = ∫ y in disk 3, u y * k y := by
    rw [← integral_indicator isOpen_disk_three.measurableSet]
    apply congrArg (fun h : Coordinates 3 → ℝ => ∫ y, h y)
    funext y
    by_cases hy : y ∈ disk 3 <;> simp [extendFromDisk, hy, mul_comm]
  rw [hExchange, hExchange]
  exact he

private theorem kernel_integrable (b : ContDiffBump (0 : Coordinates 3)) :
    Integrable (b.normed volume) :=
  b.integrable_normed

theorem mollify_bounded (b : ContDiffBump (0 : Coordinates 3)) {f : Coordinates 3 → ℝ}
    (hf : Integrable f) (hb : ∀ᵐ y ∂volume, ‖f y‖ ≤ 1) (x : Coordinates 3) :
    ‖mollify b f x‖ ≤ 1 := by
  have hK : Integrable (fun y => b.normed volume (x - y)) :=
    (kernel_integrable b).comp_sub_left x
  have htop : MemLp (fun y => b.normed volume (x - y)) ⊤ volume :=
    (b.continuous_normed.comp (by fun_prop)).memLp_top_of_hasCompactSupport
      (b.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)) volume
  have hInt : Integrable (fun y => b.normed volume (x - y) * f y) := hf.mul_of_top_right htop
  rw [mollify_eq_integral]
  calc
    _ ≤ ∫ y, ‖b.normed volume (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, b.normed volume (x - y) := by
      apply integral_mono_ae hInt.norm hK
      filter_upwards [hb] with y hy
      rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed (μ := volume) _)]
      exact mul_le_of_le_one_right (b.nonneg_normed (μ := volume) _) hy
    _ = _ := by
      rw [← integral_neg_eq_self]
      simp only [sub_neg_eq_add, integral_add_left_eq_self, ContDiffBump.integral_normed]

private theorem shifted_norm_integral_bound {f : Coordinates 3 → ℝ} (hf : Integrable f)
    (p y : Coordinates 3) (r : ℝ) (hy : ‖y‖ < r) :
    (∫ x in Metric.ball p r, ‖f (x - y)‖) ≤ ∫ x in Metric.ball p (2 * r), ‖f x‖ := by
  let g := (Metric.ball p (2 * r)).indicator (fun x => ‖f x‖)
  have hg : Integrable g := hf.norm.indicator (Metric.isOpen_ball.measurableSet)
  have hShift : Integrable (fun x => g (x - y)) := by
    simpa only [sub_eq_add_neg] using hg.comp_add_right (-y)
  calc
    _ = ∫ x in Metric.ball p r, g (x - y) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet)] with x hx
      have hdist : dist (x - y) p < 2 * r := by
        have h := dist_triangle (x - y) x p
        have hx' : dist x p < r := hx
        simp [dist_eq_norm] at h
        rw [dist_eq_norm] at hx' ⊢
        linarith
      simp [g, (show x - y ∈ Metric.ball p (2 * r) from hdist)]
    _ ≤ ∫ x, g (x - y) := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => indicator_nonneg (fun z _ => norm_nonneg (f z)) _)
      hShift
    _ = _ := by
      simp_rw [sub_eq_add_neg]
      rw [integral_add_right_eq_self]
      unfold g
      rw [integral_indicator Metric.isOpen_ball.measurableSet]

theorem mollify_integral_norm_on_ball (b : ContDiffBump (0 : Coordinates 3))
    {f : Coordinates 3 → ℝ} (hf : Integrable f) (p : Coordinates 3) {r : ℝ} (hr : b.rOut ≤ r) :
    (∫ x in Metric.ball p r, ‖mollify b f x‖) ≤ ∫ x in Metric.ball p (2 * r), ‖f x‖ := by
  let μ := (volume : Measure (Coordinates 3)).restrict (Metric.ball p r)
  let G (q : Coordinates 3 × Coordinates 3) := b.normed volume q.2 * ‖f (q.1 - q.2)‖
  have hG_full : Integrable G (volume.prod volume) :=
    (kernel_integrable b).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf.norm
  have hG : Integrable G (μ.prod volume) := hG_full.mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hM : Integrable (mollify b f) :=
    (kernel_integrable b).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  change (∫ x, ‖mollify b f x‖ ∂μ) ≤ _
  calc
    _ ≤ ∫ x, (∫ y, G (x, y)) ∂μ := by
      apply integral_mono (hM.norm.mono_measure Measure.restrict_le_self) hG.integral_prod_left
      intro x
      change ‖mollify b f x‖ ≤ ∫ y, G (x, y)
      rw [mollify, convolution_def]
      apply (norm_integral_le_integral_norm _).trans_eq
      apply integral_congr_ae
      filter_upwards with y
      simp [G, norm_mul, Real.norm_of_nonneg (b.nonneg_normed (μ := volume) y)]
    _ = ∫ y, ∫ x, G (x, y) ∂μ := (integral_prod _ hG).symm.trans (integral_prod_symm _ hG)
    _ ≤ ∫ y, b.normed volume y * (∫ x in Metric.ball p (2 * r), ‖f x‖) := by
      apply integral_mono_ae hG.integral_prod_right ((kernel_integrable b).mul_const _)
      filter_upwards with y
      change (∫ x, b.normed volume y * ‖f (x - y)‖ ∂μ) ≤ _
      rw [integral_const_mul]
      by_cases hy : y ∈ Metric.ball (0 : Coordinates 3) b.rOut
      · have hnorm : ‖y‖ < b.rOut := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact mul_le_mul_of_nonneg_left (shifted_norm_integral_bound hf p y r (lt_of_lt_of_le hnorm hr))
          (b.nonneg_normed (μ := volume) _)
      · have hzero : b.normed volume y = 0 := by
          apply Function.notMem_support.mp
          rwa [b.support_normed_eq]
        simp [hzero]
    _ = _ := by rw [integral_mul_const, b.integral_normed, one_mul]

end OMA.MO286784

end Mollifier

section Poincare

/-! Integral oscillation on a ball for smooth scalar functions. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators Topology


namespace OMA.MO286784

open OMA.S_mo_286784

abbrev Space3 := Coordinates 3

theorem continuous_integrableOn_ball {f : Space3 → ℝ} (hf : Continuous f) (p : Space3) (r : ℝ) :
    IntegrableOn f (ball p r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall

private def segment (x y : Space3) (t : ℝ) : Space3 := (1 - t) • x + t • y

private theorem segment_mem_ball {p x y : Space3} {r t : ℝ} (hx : x ∈ ball p r)
    (hy : y ∈ ball p r) (ht : t ∈ Icc 0 1) : segment x y t ∈ ball p r := by
  exact (convex_ball p r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem segment_deriv (x y : Space3) (t : ℝ) :
    HasDerivAt (segment x y) (y - x) t := by
  have he : segment x y = fun a => x + a • (y - x) := by
    funext a
    simp only [segment, sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x

private theorem affine_integral_bound {f : Space3 → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (p q : Space3) (r a : ℝ) (ha : 1 / 2 ≤ a)
    (hIn : MapsTo (fun x => a • x + q) (ball p r) (ball p r)) :
    (∫ x in ball p r, f (a • x + q)) ≤ 8 * ∫ x in ball p r, f x := by
  let g := (ball p r).indicator f
  have ha0 : 0 < a := by linarith
  have hg : Integrable g := integrable_indicator_iff measurableSet_ball |>.2
    (continuous_integrableOn_ball hf p r)
  have hTrans : Integrable (fun x => g (x + q)) := hg.comp_add_right q
  have hAffine : Integrable (fun x => g (a • x + q)) :=
    (integrable_comp_smul_iff volume (fun x => g (x + q)) ha0.ne').2 hTrans
  have hReal : ∫ x, g (a • x + q) = (a ^ 3)⁻¹ * ∫ x in ball p r, f x := by
    calc
      _ = (a ^ 3)⁻¹ * ∫ x, g (x + q) := by
        simpa [Space3, Coordinates, smul_eq_mul] using
          Measure.integral_comp_smul_of_nonneg (volume : Measure Space3) (fun x => g (x + q)) a (hR := ha0.le)
      _ = _ := by
        rw [integral_add_right_eq_self]
        unfold g
        rw [integral_indicator measurableSet_ball]
  have hi : (a ^ 3)⁻¹ ≤ 8 := by
    rw [inv_eq_one_div, div_le_iff₀ (pow_pos ha0 3)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ha 3
    norm_num at hpow ⊢
    linarith
  calc
    _ = ∫ x in ball p r, g (a • x + q) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [g, hIn hx]
    _ ≤ ∫ x, g (a • x + q) :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun x => indicator_nonneg (fun z _ => hn z) _) hAffine
    _ = (a ^ 3)⁻¹ * ∫ x in ball p r, f x := hReal
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (integral_nonneg hn)

private theorem pairIntegrable {f : Space3 × Space3 → ℝ} (hf : Continuous f) (p : Space3) (r : ℝ) :
    Integrable f ((volume.restrict (ball p r)).prod (volume.restrict (ball p r))) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    ((isCompact_closedBall p r).prod (isCompact_closedBall p r))).mono_set
    (prod_mono ball_subset_closedBall ball_subset_closedBall)

private theorem mean_segment_bound {f : Space3 → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (p : Space3) (r : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ w, f (segment w.1 w.2 t) ∂((volume.restrict (ball p r)).prod
      (volume.restrict (ball p r)))) ≤
      8 * volume.real (ball p r) * ∫ w in ball p r, f w := by
  let μ := (volume : Measure Space3).restrict (ball p r)
  let h (w : Space3 × Space3) := f (segment w.1 w.2 t)
  have hInt : Integrable h (μ.prod μ) := pairIntegrable (by unfold h segment; fun_prop) p r
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top⟩
  change (∫ w, h w ∂(μ.prod μ)) ≤ _
  by_cases htHalf : t ≤ 1 / 2
  · rw [integral_prod_symm _ hInt]
    calc
      _ ≤ ∫ y, 8 * (∫ w in ball p r, f w) ∂μ := by
        apply integral_mono_ae hInt.integral_prod_right (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        exact affine_integral_bound hf hn p (t • y) r (1 - t) (by linarith)
          (fun x hx => segment_mem_ball hx hy ht)
      _ = _ := by simp [μ, measureReal_def, mul_left_comm, mul_comm, mul_assoc]
  · rw [integral_prod _ hInt]
    calc
      _ ≤ ∫ x, 8 * (∫ w in ball p r, f w) ∂μ := by
        apply integral_mono_ae hInt.integral_prod_left (integrable_const _)
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simpa only [h, segment, add_comm] using affine_integral_bound hf hn p ((1 - t) • x) r t
          (by linarith) (fun y hy => by simpa only [segment, add_comm] using segment_mem_ball hx hy ht)
      _ = _ := by simp [μ, measureReal_def, mul_left_comm, mul_comm, mul_assoc]

private theorem oscillation_on_segment {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) {p x y : Space3}
    {r : ℝ} (hx : x ∈ ball p r) (hy : y ∈ ball p r) :
    ‖f x - f y‖ ≤ (2 * r) * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (segment x y t)‖ := by
  let D (t : ℝ) := fderiv ℝ f (segment x y t)
  have hDc : Continuous D := (hf.continuous_fderiv one_ne_zero).comp (by unfold segment; fun_prop)
  have hDvc : Continuous (fun t => D t (y - x)) := hDc.clm_apply continuous_const
  have hDer (t : ℝ) : HasDerivAt (fun a => f (segment x y a)) (D t (y - x)) t :=
    HasFDerivAt.comp_hasDerivAt t (l := f) (l' := D t)
      ((hf.differentiable one_ne_zero) (segment x y t)).hasFDerivAt (segment_deriv x y t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDer t)
    (hDvc.intervalIntegrable 0 1)
  simp only [segment, sub_zero, sub_self, one_smul, zero_smul, zero_add, add_zero] at hFTC
  rw [intervalIntegral.integral_of_le (by norm_num)] at hFTC
  have hDist : ‖y - x‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    have hx' : dist x p < r := hx
    have hy' : dist y p < r := hy
    have ht := dist_triangle y p x
    rw [dist_comm p x] at ht
    linarith
  rw [norm_sub_rev, ← hFTC]
  calc
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖D t (y - x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (2 * r) * ‖D t‖ := by
      apply integral_mono_ae
        (hDvc.norm.intervalIntegrable 0 1).1 (by simpa using (hDc.norm.intervalIntegrable 0 1).1.const_mul (2 * r))
      filter_upwards with t
      calc
        _ ≤ ‖D t‖ * ‖y - x‖ := (D t).le_opNorm _
        _ ≤ _ := by rw [mul_comm (2 * r)]; exact mul_le_mul_of_nonneg_left hDist (norm_nonneg _)
    _ = _ := integral_const_mul _ _

private theorem pair_oscillation_bound {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f)
    (p : Space3) {r : ℝ} (hr : 0 < r) :
    (∫ w, ‖f w.1 - f w.2‖ ∂((volume.restrict (ball p r)).prod (volume.restrict (ball p r)))) ≤
      16 * r * volume.real (ball p r) * ∫ x in ball p r, ‖fderiv ℝ f x‖ := by
  let μ := (volume : Measure Space3).restrict (ball p r)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let h (x : Space3) := ‖fderiv ℝ f x‖
  let G (w : (Space3 × Space3) × ℝ) := h (segment w.1.1 w.1.2 w.2)
  have hh : Continuous h := (hf.continuous_fderiv one_ne_zero).norm
  have hg : Continuous G := by unfold G segment; fun_prop
  have hG : Integrable G ((μ.prod μ).prod ν) := by
    simp only [μ, ν, Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact
      (((isCompact_closedBall p r).prod (isCompact_closedBall p r)).prod isCompact_Icc)).mono_set
      (prod_mono (prod_mono ball_subset_closedBall ball_subset_closedBall) Ioc_subset_Icc_self)
  have hleft : Integrable (fun w : Space3 × Space3 => ‖f w.1 - f w.2‖) (μ.prod μ) :=
    pairIntegrable (by have := hf.continuous; fun_prop) p r
  have hmem : ∀ᵐ w ∂(μ.prod μ), w ∈ (ball p r) ×ˢ (ball p r) := by
    simpa only [μ, Measure.prod_restrict] using
      (ae_restrict_mem (μ := (volume : Measure Space3).prod volume)
        (measurableSet_ball.prod measurableSet_ball : MeasurableSet ((ball p r) ×ˢ (ball p r))))
  have hmain : (∫ w, ‖f w.1 - f w.2‖ ∂(μ.prod μ)) ≤
      ∫ w, (2 * r) * (∫ t, G (w, t) ∂ν) ∂(μ.prod μ) := by
    apply integral_mono_ae hleft (hG.integral_prod_left.const_mul _)
    filter_upwards [hmem] with w hw
    exact oscillation_on_segment hf hw.1 hw.2
  calc
    _ ≤ _ := hmain
    _ = (2 * r) * (∫ t, ∫ w, G (w, t) ∂(μ.prod μ) ∂ν) := by
      rw [integral_const_mul, ← integral_prod G hG, integral_prod_symm G hG]
    _ ≤ (2 * r) * (∫ _t : ℝ, 8 * volume.real (ball p r) * (∫ w in ball p r, h w) ∂ν) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply integral_mono_ae hG.integral_prod_right (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mean_segment_bound hh (fun x => norm_nonneg _) p r (Ioc_subset_Icc_self ht)
    _ = _ := by simp [ν, h, measureReal_def, mul_assoc]; ring

def ballAverage (f : Space3 → ℝ) (p : Space3) (r : ℝ) : ℝ :=
  (volume.real (ball p r))⁻¹ * ∫ x in ball p r, f x

theorem smooth_ball_poincare {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (p : Space3) {r : ℝ}
    (hr : 0 < r) :
    (∫ x in ball p r, ‖f x - ballAverage f p r‖) ≤ 16 * r * ∫ x in ball p r, ‖fderiv ℝ f x‖ := by
  let μ := (volume : Measure Space3).restrict (ball p r)
  let V := volume.real (ball p r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume p hr).ne'
    (((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top)).ne
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top⟩
  have hIf : Integrable f μ := continuous_integrableOn_ball hf.continuous p r
  have hpoint (x : Space3) : ‖f x - ballAverage f p r‖ ≤
      V⁻¹ * ∫ y, ‖f x - f y‖ ∂μ := by
    have he : f x - ballAverage f p r = V⁻¹ * ∫ y, f x - f y ∂μ := by
      rw [integral_sub (integrable_const _) hIf, integral_const]
      simp only [ballAverage, V, μ, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
      field_simp [by exact hV.ne']
    rw [he, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hV.le)
  have hp : Integrable (fun w : Space3 × Space3 => ‖f w.1 - f w.2‖) (μ.prod μ) :=
    pairIntegrable (by have := hf.continuous; fun_prop) p r
  change (∫ x, ‖f x - ballAverage f p r‖ ∂μ) ≤ _
  calc
    _ ≤ ∫ x, V⁻¹ * ∫ y, ‖f x - f y‖ ∂μ ∂μ :=
      integral_mono (hIf.sub (integrable_const _)).norm (hp.integral_prod_left.const_mul _) hpoint
    _ = V⁻¹ * (∫ w, ‖f w.1 - f w.2‖ ∂(μ.prod μ)) := by
      rw [integral_const_mul, integral_prod _ hp]
    _ ≤ V⁻¹ * (16 * r * V * ∫ x in ball p r, ‖fderiv ℝ f x‖) :=
      mul_le_mul_of_nonneg_left (pair_oscillation_bound hf p hr) (inv_nonneg.mpr hV.le)
    _ = _ := by field_simp [hV.ne']

end OMA.MO286784

end Poincare

section WeakPoincare

/-! Local integral oscillation for the weak derivatives of the original statement. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators Convolution Topology ContDiff


namespace OMA.MO286784

open OMA.S_mo_286784

private theorem norm_clm_le_coordinate_sum (D : Space3 →L[ℝ] ℝ) :
    ‖D‖ ≤ ∑ j : Fin 3, ‖D (Pi.single j 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hx : (∑ j : Fin 3, x j • Pi.single j (1 : ℝ)) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    ‖D x‖ = ‖∑ j : Fin 3, x j • D (Pi.single j 1)‖ := by
      congr 1
      have hh := congrArg (fun y : Space3 => D y) hx
      simpa only [map_sum, map_smul] using hh.symm
    _ ≤ ∑ j : Fin 3, ‖x j • D (Pi.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ‖x‖ * ‖D (Pi.single j 1)‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

private theorem integral_mollified_gradient_bound (b : ContDiffBump (0 : Space3))
    {p : Space3} {r : ℝ} (hRadius : b.rOut < r) (hDisk : closedBall p (2 * r) ⊆ disk 3)
    {u : Space3 → ℝ} {g : Fin 3 → Space3 → ℝ} (hu : IntegrableOn u (disk 3))
    (hg : ∀ j, IntegrableOn (g j) (disk 3)) (hw : ∀ j, WeakPartial u (g j) j) :
    (∫ x in ball p r, ‖fderiv ℝ (mollify b (extendFromDisk u)) x‖) ≤
      ∑ j : Fin 3, ∫ x in ball p (2 * r), ‖g j x‖ := by
  let F := mollify b (extendFromDisk u)
  let G (j : Fin 3) := mollify b (extendFromDisk (g j))
  have hF := mollify_smooth b (integrable_extendFromDisk hu)
  have hD (x : Space3) (hx : x ∈ ball p r) (j : Fin 3) :
      fderiv ℝ F x (Pi.single j 1) = G j x := by
    apply mollify_weakPartial b hu (hw j) x
    intro y hy
    apply hDisk
    change dist y p ≤ 2 * r
    have h1 : dist y x ≤ b.rOut := hy
    have h2 : dist x p < r := hx
    linarith [dist_triangle y x p]
  have hGi (j : Fin 3) : IntegrableOn (fun x => ‖G j x‖) (ball p r) :=
    continuous_integrableOn_ball (mollify_smooth b (integrable_extendFromDisk (hg j))).continuous.norm p r
  calc
    _ ≤ ∫ x in ball p r, ∑ j : Fin 3, ‖G j x‖ := by
      apply integral_mono_ae
        (continuous_integrableOn_ball ((hF.of_le (by simp)).continuous_fderiv one_ne_zero).norm p r)
        (integrable_finsetSum _ (fun j _ => hGi j))
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simpa only [hD x hx] using norm_clm_le_coordinate_sum (fderiv ℝ F x)
    _ = ∑ j : Fin 3, ∫ x in ball p r, ‖G j x‖ := integral_finsetSum _ (fun j _ => hGi j)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have h := mollify_integral_norm_on_ball b (integrable_extendFromDisk (hg j)) p hRadius.le
      refine h.trans_eq (integral_congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [extendFromDisk, hDisk (ball_subset_closedBall hx)]

private def smallBump (r : ℝ) (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : Space3) where
  rIn := r / (4 * ((n : ℝ) + 1))
  rOut := r / (2 * ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h₂ : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have h₄ : 0 < 4 * ((n : ℝ) + 1) := by positivity
    rw [div_lt_div_iff₀ h₄ h₂]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem smallBump_rOut_lt (r : ℝ) (hr : 0 < r) (n : ℕ) : (smallBump r hr n).rOut < r := by
  change r / (2 * ((n : ℝ) + 1)) < r
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem smallBump_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (smallBump r hr n).rOut) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have he : (fun n : ℕ => (smallBump r hr n).rOut) = fun n : ℕ => r / 2 * (1 / ((n : ℝ) + 1)) := by
    funext n
    simp only [smallBump]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  rw [he]
  simpa using h.const_mul (r / 2)

private theorem ballAverage_sub_bound {f g : Space3 → ℝ} (p : Space3) {r : ℝ} (hr : 0 < r)
    (hf : IntegrableOn f (ball p r)) (hg : IntegrableOn g (ball p r)) :
    volume.real (ball p r) * ‖ballAverage f p r - ballAverage g p r‖ ≤
      ∫ x in ball p r, ‖f x - g x‖ := by
  have hV : 0 < volume.real (ball p r) := ENNReal.toReal_pos (measure_ball_pos volume p hr).ne'
    (((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top)).ne
  rw [ballAverage, ballAverage, ← mul_sub, ← integral_sub hf hg, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hV.le), ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  exact norm_integral_le_integral_norm _

theorem weak_ball_poincare {p : Space3} {r : ℝ} (hr : 0 < r)
    (hDisk : closedBall p (2 * r) ⊆ disk 3) {u : Space3 → ℝ} {g : Fin 3 → Space3 → ℝ}
    (hu : IntegrableOn u (disk 3)) (hg : ∀ j, IntegrableOn (g j) (disk 3))
    (hw : ∀ j, WeakPartial u (g j) j) (hbound : ∀ᵐ x ∂(volume.restrict (disk 3)), ‖u x‖ ≤ 1) :
    (∫ x in ball p r, ‖u x - ballAverage u p r‖) ≤
      16 * r * ∑ j : Fin 3, ∫ x in ball p (2 * r), ‖g j x‖ := by
  let μ := (volume : Measure Space3).restrict (ball p r)
  let b := smallBump r hr
  let f (n : ℕ) := mollify (b n) (extendFromDisk u)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top⟩
  have hSub : ball p r ⊆ disk 3 :=
    (ball_subset_ball (by linarith : r ≤ 2 * r)).trans (ball_subset_closedBall.trans hDisk)
  have huQ : Integrable u μ := hu.mono_set hSub
  have hfC (n : ℕ) : ContDiff ℝ ∞ (f n) := mollify_smooth _ (integrable_extendFromDisk hu)
  have hfI (n : ℕ) : Integrable (f n) μ := continuous_integrableOn_ball (hfC n).continuous p r
  have hφ : ∀ᵐ x ∂volume, ‖extendFromDisk u x‖ ≤ 1 := by
    filter_upwards [(ae_restrict_iff' isOpen_disk_three.measurableSet).mp hbound] with x hx
    by_cases hxD : x ∈ disk 3
    · simpa [extendFromDisk, hxD] using hx hxD
    · simp [extendFromDisk, hxD]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (u x)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := b) (K := 2) (smallBump_tendsto r hr)
      (Filter.Eventually.of_forall fun n => by
        simp only [b, smallBump]
        apply le_of_eq
        field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        ring)
      (integrable_extendFromDisk hu).locallyIntegrable
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_ball] with x hx hxQ
    simpa [f, mollify, extendFromDisk, hSub hxQ] using hx
  have hDistLim : Tendsto (fun n => ∫ x, ‖f n x - u x‖ ∂μ) atTop (𝓝 0) := by
    have huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := ae_mono (Measure.restrict_mono hSub le_rfl) hbound
    have hB n : ∀ᵐ x ∂μ, ‖‖f n x - u x‖‖ ≤ 2 := by
      filter_upwards [huBound] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [mollify_bounded (b n) (integrable_extendFromDisk hu) hφ x])
    have hT : ∀ᵐ x ∂μ, Tendsto (fun n => ‖f n x - u x‖) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [hlim] with x hx
      have hc : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
      simpa using (hx.sub hc).norm
    simpa using tendsto_integral_of_dominated_convergence (fun _ : Space3 => (2 : ℝ))
      (fun n => ((hfI n).sub huQ).norm.aestronglyMeasurable) (integrable_const _) hB hT
  let L := 16 * r * ∑ j : Fin 3, ∫ x in ball p (2 * r), ‖g j x‖
  have hP (n : ℕ) : (∫ x, ‖f n x - ballAverage (f n) p r‖ ∂μ) ≤ L := by
    have h1 := smooth_ball_poincare ((hfC n).of_le (by simp)) p hr
    have h2 := integral_mollified_gradient_bound (b n) (smallBump_rOut_lt r hr n) hDisk hu hg hw
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hTri (n : ℕ) : (∫ x, ‖u x - ballAverage u p r‖ ∂μ) ≤
      L + 2 * ∫ x, ‖f n x - u x‖ ∂μ := by
    have hI1 : Integrable (fun x => ‖u x - f n x‖) μ := (huQ.sub (hfI n)).norm
    have hI2 : Integrable (fun x => ‖f n x - ballAverage (f n) p r‖) μ :=
      ((hfI n).sub (integrable_const _)).norm
    have hI3 : Integrable (fun x => ‖u x - f n x‖ + ‖f n x - ballAverage (f n) p r‖) μ :=
      hI1.add hI2
    have hAm := ballAverage_sub_bound p hr (hfI n) huQ
    calc
      _ ≤ ∫ x, (‖u x - f n x‖ + ‖f n x - ballAverage (f n) p r‖) +
          ‖ballAverage (f n) p r - ballAverage u p r‖ ∂μ := by
        apply integral_mono (huQ.sub (integrable_const _)).norm (hI3.add (integrable_const _))
        intro x
        calc
          _ ≤ ‖u x - f n x‖ + ‖f n x - ballAverage u p r‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ _ := by
            change _ ≤ (‖u x - f n x‖ + ‖f n x - ballAverage (f n) p r‖) +
              ‖ballAverage (f n) p r - ballAverage u p r‖
            linarith only [norm_sub_le_norm_sub_add_norm_sub (f n x)
              (ballAverage (f n) p r) (ballAverage u p r)]
      _ = (∫ x, ‖f n x - u x‖ ∂μ) + (∫ x, ‖f n x - ballAverage (f n) p r‖ ∂μ) +
          volume.real (ball p r) * ‖ballAverage (f n) p r - ballAverage u p r‖ := by
        rw [integral_add hI3 (integrable_const _), integral_add hI1 hI2, integral_const]
        simp [norm_sub_rev (u _) (f n _), μ, measureReal_def, smul_eq_mul]
      _ ≤ _ := by linarith [hP n, hAm]
  have hEnd : Tendsto (fun n => L + 2 * ∫ x, ‖f n x - u x‖ ∂μ) atTop (𝓝 L) := by
    have hc : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
    simpa using hc.add (hDistLim.const_mul (2 : ℝ))
  exact ge_of_tendsto hEnd (Filter.Eventually.of_forall hTri)

end OMA.MO286784

end WeakPoincare

section ShellAveraging

/-! Selection of a radius with small energy in the shell around it. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators Topology


namespace OMA.MO286784

open OMA.S_mo_286784

def radialShell (a ε : ℝ) : Set (Coordinates 3) := {x | |‖x‖ - a| < 2 * ε}

theorem isOpen_radialShell (a ε : ℝ) : IsOpen (radialShell a ε) :=
  isOpen_lt (by fun_prop) continuous_const

theorem ball_subset_radialShell {p : Coordinates 3} {a ε : ℝ} (hp : ‖p‖ = a) :
    ball p (2 * ε) ⊆ radialShell a ε := by
  intro x hx
  change |‖x‖ - a| < 2 * ε
  rw [← hp]
  exact (abs_norm_sub_norm_le _ _).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hx)

theorem exists_small_shell {E : Coordinates 3 → ℝ} (hE : Integrable E)
    (h0 : ∀ x, 0 ≤ E x) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Icc (1 / 8 : ℝ) (1 / 4),
      (∫ x in radialShell a ε, E x) ≤ 64 * ε * ∫ x, E x := by
  let I := Icc (1 / 8 : ℝ) (1 / 4)
  let μ := (volume : Measure ℝ).restrict I
  let A := {p : ℝ × Coordinates 3 | |‖p.2‖ - p.1| < 2 * ε}
  let f := A.indicator (fun p : ℝ × Coordinates 3 => E p.2)
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hf : Integrable f (μ.prod volume) := (hE.comp_snd μ).indicator hA
  have hcalc (a : ℝ) : (∫ x, f (a, x)) = ∫ x in radialShell a ε, E x := by
    rw [← integral_indicator (isOpen_radialShell a ε).measurableSet]
    rfl
  have hb (x : Coordinates 3) : (∫ a, f (a, x) ∂μ) ≤ (4 * ε) * E x := by
    let J := Ioo (‖x‖ - 2 * ε) (‖x‖ + 2 * ε)
    have he : (fun a => f (a, x)) = J.indicator (fun _ => E x) := by
      funext a
      have hBand : ((a, x) : ℝ × Coordinates 3) ∈ A ↔ a ∈ J := by
        change |‖x‖ - a| < 2 * ε ↔ _
        rw [abs_sub_comm, abs_lt]
        simp only [J, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      change A.indicator (fun p => E p.2) (a, x) = J.indicator (fun _ => E x) a
      by_cases ha : a ∈ J
      · rw [indicator_of_mem (hBand.mpr ha), indicator_of_mem ha]
      · rw [indicator_of_notMem (fun h => ha (hBand.mp h)), indicator_of_notMem ha]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩
    have hInt : Integrable (J.indicator (fun _ => E x)) :=
      (integrable_indicator_iff measurableSet_Ioo).2 (integrable_const _)
    rw [he]
    calc
      _ ≤ ∫ a, J.indicator (fun _ => E x) a := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun _ => indicator_nonneg (fun _ _ => h0 x) _) hInt
      _ = _ := by
        rw [integral_indicator measurableSet_Ioo, integral_const]
        simp only [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by linarith)]
        ring
  have hUpper : (∫ a, (∫ x in radialShell a ε, E x) ∂μ) ≤ (4 * ε) * ∫ x, E x := by
    simp_rw [← hcalc]
    rw [← integral_prod _ hf, integral_prod_symm _ hf, ← integral_const_mul]
    exact integral_mono hf.integral_prod_right (hE.const_mul _) hb
  have hpos : 0 ≤ ∫ x, E x := integral_nonneg h0
  by_cases hMass : (∫ x, E x) = 0
  · refine ⟨1 / 8, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [hMass, mul_zero]
    exact (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall h0) hE).trans_eq hMass
  · by_contra! hn
    have hLower : (∫ _a : ℝ, 64 * ε * (∫ x, E x) ∂μ) ≤ ∫ a, (∫ x in radialShell a ε, E x) ∂μ := by
      simp_rw [← hcalc]
      apply integral_mono_ae (integrable_const _) hf.integral_prod_left
      filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
      rw [hcalc]
      exact (hn a ha).le
    have hC : (∫ _a : ℝ, 64 * ε * (∫ x, E x) ∂μ) = 8 * ε * (∫ x, E x) := by
      rw [integral_const]
      simp only [μ, I, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
      norm_num
      ring
    rw [hC] at hLower
    nlinarith [hLower.trans hUpper, mul_pos hε (lt_of_le_of_ne hpos (Ne.symm hMass))]

theorem exists_integral_tail_lt {E : Coordinates 3 → ℝ} (hE : Integrable E) (hm : Measurable E)
    (h0 : ∀ x, 0 ≤ E x) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ (∫ x, ({y | M < E y} : Set (Coordinates 3)).indicator E x) < η := by
  let f (n : ℕ) := ({x | (n : ℝ) < E x} : Set (Coordinates 3)).indicator E
  have hMeas n : AEStronglyMeasurable (f n) volume :=
    (hm.indicator (measurableSet_lt measurable_const hm)).aestronglyMeasurable
  have hdom n : ∀ᵐ x ∂volume, ‖f n x‖ ≤ E x := by
    filter_upwards with x
    change |f n x| ≤ E x
    rw [abs_of_nonneg (indicator_nonneg (fun y _ => h0 y) x)]
    exact indicator_le_self' (fun y _ => h0 y) x
  have hPoint : ∀ᵐ x ∂volume, Tendsto (fun n => f n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    obtain ⟨N, hN⟩ := exists_nat_gt (E x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hge : E x ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
    simp [f, not_lt.mpr hge]
  have hl : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence E hMeas hE hdom hPoint
  have helst := hl.eventually (Iio_mem_nhds hη)
  obtain ⟨n, hn⟩ := helst.exists
  exact ⟨n, Nat.cast_nonneg _, hn⟩

end OMA.MO286784

end ShellAveraging

section BallAveraging

/-! Continuity of ball averages and the quantitative energy estimate on a cube surface. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators Topology ENNReal


namespace OMA.MO286784

open OMA.S_mo_286784

theorem real_volume_ball_three (p : Space3) {r : ℝ} (hr : 0 < r) :
    volume.real (ball p r) = (2 * r) ^ 3 := by
  rw [measureReal_def, Real.volume_pi_ball p hr]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r) ^ 3)]

theorem continuous_ballAverage {f : Space3 → ℝ} (hf : Integrable f) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p => ballAverage f p r) := by
  simp only [ballAverage, real_volume_ball_three _ hr]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun p => ?_)
  simp_rw [← integral_indicator measurableSet_ball]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Filter.Eventually.of_forall fun x => hf.aestronglyMeasurable.indicator measurableSet_ball
  · filter_upwards with x
    filter_upwards with y
    by_cases hy : y ∈ ball x r <;> simp [hy]
  · exact hf.norm
  · have hSphere : ∀ᵐ y ∂volume, dist y p ≠ r := by
      rw [ae_iff]
      simpa only [not_not, Metric.sphere] using Measure.addHaar_sphere (volume : Measure Space3) p r
    filter_upwards [hSphere] with y hy
    have hD : Continuous (fun q : Space3 => dist y q) := continuous_const.dist continuous_id
    rcases lt_or_gt_of_ne hy with hnear | hfar
    · have hEv : ∀ᶠ q in 𝓝 p, y ∈ ball q r := hD.continuousAt.eventually (Iio_mem_nhds hnear)
      have hLim : Tendsto (fun _ : Space3 => f y) (𝓝 p) (𝓝 (f y)) := tendsto_const_nhds
      simpa [indicator_of_mem (show y ∈ ball p r from hnear)] using hLim.congr'
        (hEv.mono fun q hq => (indicator_of_mem hq f).symm)
    · have hEv : ∀ᶠ q in 𝓝 p, y ∉ ball q r := by
        filter_upwards [hD.continuousAt.eventually (Ioi_mem_nhds hfar)] with q hq
        exact not_lt_of_ge hq.le
      have hLim : Tendsto (fun _ : Space3 => (0 : ℝ)) (𝓝 p) (𝓝 (0 : ℝ)) := tendsto_const_nhds
      simpa [indicator_of_notMem (show y ∉ ball p r from not_lt_of_ge hfar.le)] using hLim.congr'
        (hEv.mono fun q hq => (indicator_of_notMem hq f).symm)

theorem integral_norm_sq_le_volume_energy {f : Space3 → ℝ} (p : Space3) (r : ℝ)
    (hf : MemLp f 2 (volume.restrict (ball p r))) :
    (∫ x in ball p r, ‖f x‖) ^ 2 ≤ volume.real (ball p r) * ∫ x in ball p r, f x ^ 2 := by
  let μ := (volume : Measure Space3).restrict (ball p r)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall p r).measure_lt_top⟩
  have hc : (2 : ℝ).HolderConjugate 2 := by
    have hq : Real.conjExponent 2 = 2 := by norm_num [Real.conjExponent]
    simpa only [hq] using (Real.HolderConjugate.conjExponent (p := (2 : ℝ)) (by norm_num))
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (g := fun _ => (1 : ℝ)) hc
    (by simpa using hf) (memLp_const _)
  have h1 : (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (volume.real (ball p r)) := by
    simpa [μ, Real.rpow_two, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow, measureReal_def,
      smul_eq_mul] using h
  exact (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) h1 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (show 0 ≤ volume.real (ball p r) from ENNReal.toReal_nonneg), mul_comm])

theorem exists_shell_with_small_ball_energy {E : Space3 → ℝ} (hE : Integrable E) (hm : Measurable E)
    (h0 : ∀ x, 0 ≤ E x) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ ε, 0 < ε ∧ ε < R ∧ ε < 1 / 32 ∧ ∃ a ∈ Icc (1 / 8 : ℝ) (1 / 4),
      ∀ p : Space3, ‖p‖ = a → (∫ x in ball p (2 * ε), E x) ≤ δ * ε := by
  obtain ⟨M, hM, ht⟩ := exists_integral_tail_lt hE hm h0 (show 0 < δ / 128 by positivity)
  let T := ({x | M < E x} : Set Space3).indicator E
  have hT : Integrable T := hE.indicator (measurableSet_lt measurable_const hm)
  have hT0 : ∀ x, 0 ≤ T x := indicator_nonneg (fun x _ => h0 x)
  let ε := min (R / 2) (min (1 / 64) (δ / (128 * (M + 1))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεR : ε < R := (min_le_left _ _).trans_lt (by linarith)
  have hε64 : ε ≤ 1 / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε ≤ δ / (128 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a, ha, hs⟩ := exists_small_shell hT hT0 hε
  refine ⟨ε, hε, hεR, hε64.trans_lt (by norm_num), a, ha, ?_⟩
  intro p hp
  let μ := (volume : Measure Space3).restrict (ball p (2 * ε))
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have hDom (x : Space3) : E x ≤ M + T x := by
    by_cases hh : M < E x
    · simp [T, hh, hM]
    · simpa [T, hh] using not_lt.mp hh
  have hInt : (∫ x, E x ∂μ) ≤ (∫ x : Space3, M ∂μ) + (∫ x, T x ∂μ) := by
    rw [← integral_add (integrable_const _) (hT.mono_measure Measure.restrict_le_self)]
    exact integral_mono (hE.mono_measure Measure.restrict_le_self)
      ((integrable_const _).add (hT.mono_measure Measure.restrict_le_self)) hDom
  have hBallVol : (∫ _x : Space3, M ∂μ) = M * (4 * ε) ^ 3 := by
    rw [integral_const, smul_eq_mul, mul_comm]
    change M * (volume.restrict (ball p (2 * ε))).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
      real_volume_ball_three p (by positivity)]
    ring
  have hTail : (∫ x, T x ∂μ) ≤ δ * ε / 2 := by
    have hMono : (∫ x, T x ∂μ) ≤ ∫ x in radialShell a ε, T x :=
      integral_mono_measure (Measure.restrict_mono (ball_subset_radialShell hp) le_rfl)
        (Filter.Eventually.of_forall hT0) (hT.mono_measure Measure.restrict_le_self)
    exact (hMono.trans hs).trans (by nlinarith [mul_le_mul_of_nonneg_left ht.le hε.le])
  have hSmall : M * (4 * ε) ^ 3 ≤ δ * ε / 2 := by
    have hδ' := (le_div_iff₀ (by positivity)).mp hεM
    have h1 : M * ε * 128 ≤ δ := by nlinarith
    have h2 : M * ε ^ 2 * 128 ≤ M * ε * 128 := by
      calc
        _ = (M * ε * 128) * ε := by ring
        _ ≤ (M * ε * 128) * 1 :=
          mul_le_mul_of_nonneg_left (hε64.trans (by norm_num)) (by positivity)
        _ = _ := mul_one _
    nlinarith [mul_le_mul_of_nonneg_right (h2.trans h1) hε.le]
  have hFinal := hInt
  rw [hBallVol] at hFinal
  exact hFinal.trans (by linarith [hSmall, hTail])

end OMA.MO286784

end BallAveraging

section NoWeakNormal

/-! A weak unit normal would yield a continuous nonzero normal on one cube surface. -/

open MeasureTheory Set Filter Metric
open scoped BigOperators Topology ENNReal


namespace OMA.MO286784

open OMA.S_mo_286784

private theorem norm_coord_le_one {v : Vector5} (hv : dot v v = 1) (i : Fin 5) : ‖v i‖ ≤ 1 := by
  have hsum : ∑ j, v j ^ 2 = 1 := by simpa [dot, pow_two] using hv
  have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  rw [hsum] at hi
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (v i), abs_nonneg (v i)]

private theorem one_le_sum_norms {v : Vector5} (hv : dot v v = 1) : 1 ≤ ∑ j, ‖v j‖ := by
  rw [← hv]
  exact Finset.sum_le_sum fun j _ => by
    have h := mul_le_of_le_one_right (norm_nonneg (v j)) (norm_coord_le_one hv j)
    simpa [Real.norm_eq_abs, ← pow_two, sq_abs] using h

private theorem dot_self_pos_of_nonzero {v : Vector5} (hv : v ≠ 0) : 0 < dot v v := by
  have he : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j, hj⟩ := he
  have hle : v j ^ 2 ≤ ∑ i, v i ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  exact (sq_pos_of_ne_zero hj).trans_le (by simpa [dot, pow_two] using hle)

def compactAnnulus : Set Space3 := {x | 1 / 16 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 / 3}

theorem compactAnnulus_compact : IsCompact compactAnnulus := by
  refine (isCompact_closedBall (0 : Space3) (1 / 3)).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

theorem compactAnnulus_subset_disk : compactAnnulus ⊆ disk 3 := by
  intro x hx
  change ∑ j, x j ^ 2 < 1
  have hi (j : Fin 3) : x j ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    have hAbs : |x j| ≤ 1 / 3 := (norm_le_pi_norm x j).trans hx.2
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  exact (Finset.sum_le_sum (fun j _ => hi j)).trans_lt (by norm_num)

private theorem compactAnnulus_nonzero {x : Space3} (hx : x ∈ compactAnnulus) : x ≠ 0 := by
  intro h
  have hh := hx.1
  norm_num [h] at hh

private theorem ball_in_annulus {p : Space3} {a ε : ℝ} (ha : a ∈ Icc (1 / 8 : ℝ) (1 / 4))
    (hp : ‖p‖ = a) (hε : ε < 1 / 32) : closedBall p (2 * ε) ⊆ compactAnnulus := by
  intro x hx
  have h : |‖x‖ - a| ≤ 2 * ε := by
    rw [← hp]
    exact (abs_norm_sub_norm_le _ _).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

private theorem projection_uniform_entries : ∃ R : ℝ, 0 < R ∧
    ∀ p ∈ compactAnnulus, ∀ q ∈ compactAnnulus, dist p q < R → ∀ (i j : Fin 5), ‖tangentProjection p i j - tangentProjection q i j‖ ≤ 1 / 100 := by
  have hT := continuousOn_tangentProjection.mono (fun _ => compactAnnulus_nonzero)
  let W (z : Space3 × Space3) : ℝ := ∑ i : Fin 5, ∑ j : Fin 5,
     ‖tangentProjection z.1 i j - tangentProjection z.2 i j‖
  have hW : ContinuousOn W (compactAnnulus ×ˢ compactAnnulus) := by
    unfold W
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have h := continuousOn_pi.mp (continuousOn_pi.mp hT i) j
    exact ((h.comp continuous_fst.continuousOn (fun _ hx => hx.1)).sub
      (h.comp continuous_snd.continuousOn (fun _ hx => hx.2))).norm
  obtain ⟨R, hR, hEst⟩ := Metric.uniformContinuousOn_iff.mp
    ((compactAnnulus_compact.prod compactAnnulus_compact).uniformContinuousOn_of_continuous hW)
    (1 / 100) (by norm_num)
  refine ⟨R, hR, ?_⟩
  intro p hp q hq hD i j
  have hWself : W (p, p) = 0 := by simp [W]
  have hdist : dist ((p, q) : Space3 × Space3) (p, p) < R := by
    simpa [Prod.dist_eq, dist_comm q p] using hD
  have hM := hEst (p, q) ⟨hp, hq⟩ (p, p) ⟨hp, hp⟩ hdist
  have hMW : W (p, q) < 1 / 100 := by
    rw [hWself, dist_zero_right, Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => norm_nonneg (tangentProjection p i j - tangentProjection q i j)))] at hM
    exact hM
  exact ((Finset.single_le_sum (fun k _ => norm_nonneg (tangentProjection p i k - tangentProjection q i k))
    (Finset.mem_univ j)).trans (Finset.single_le_sum (fun k _ =>
      Finset.sum_nonneg fun l _ => norm_nonneg (tangentProjection p k l - tangentProjection q k l))
      (Finset.mem_univ i))).trans hMW.le

private theorem projection_of_average_nonzero {u : Space3 → Vector5} {p : Space3} {ε : ℝ}
    (hε : 0 < ε) (m : Vector5)
    (hU : ∀ i, IntegrableOn (fun x => u x i) (ball p ε))
    (hNorm : ∀ᵐ x ∂(volume.restrict (ball p ε)), dot (u x) (u x) = 1)
    (hOrth : ∀ᵐ x ∂(volume.restrict (ball p ε)), (tangentProjection x).mulVec (u x) = 0)
    (hAve : ∀ i, m i = ballAverage (fun x => u x i) p ε)
    (hOsc : ∀ i, (∫ x in ball p ε, ‖u x i - m i‖) ≤ volume.real (ball p ε) / 10)
    (hClose : ∀ᵐ x ∂(volume.restrict (ball p ε)), ∀ i j,
      ‖tangentProjection p i j - tangentProjection x i j‖ ≤ 1 / 100) :
    m - (tangentProjection p).mulVec m ≠ 0 := by
  let V := volume.real (ball p ε)
  let μ := (volume : Measure Space3).restrict (ball p ε)
  have hV : 0 < V := by
    change 0 < volume.real (ball p ε)
    rw [real_volume_ball_three p hε]
    positivity
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_pi_ball p hε]; finiteness⟩
  intro hz
  have hz' : m = (tangentProjection p).mulVec m := sub_eq_zero.mp hz
  have hm (i : Fin 5) : ‖m i‖ ≤ 1 / 100 * 5 := by
    let F (x : Space3) : ℝ := ∑ j : Fin 5, (tangentProjection p i j - tangentProjection x i j) * u x j
    let G (x : Space3) : ℝ := ∑ j : Fin 5, tangentProjection p i j * u x j
    have hEq : F =ᵐ[μ] G := by
      filter_upwards [hOrth] with x hx
      have hx' : ∑ j : Fin 5, tangentProjection x i j * u x j = 0 := congrFun hx i
      simp only [F, G, sub_mul, Finset.sum_sub_distrib, hx', sub_zero]
    have hG : Integrable G μ := integrable_finsetSum _ (fun j _ => (hU j).const_mul _)
    have hF : Integrable F μ := hG.congr hEq.symm
    have hmEq : m i = V⁻¹ * ∫ x, F x ∂μ := by
      rw [integral_congr_ae hEq, integral_finsetSum _ (fun j _ => (hU j).const_mul _)]
      simp_rw [integral_const_mul]
      rw [congrFun hz' i]
      simp [Matrix.mulVec, dotProduct, hAve, ballAverage, Finset.mul_sum, mul_left_comm, V]
    have hEst : (∫ x, ‖F x‖ ∂μ) ≤ V * (1 / 100 * 5) := by
      calc
        _ ≤ ∫ _x : Space3, (1 / 100 : ℝ) * 5 ∂μ := by
          apply integral_mono_ae hF.norm (integrable_const _)
          filter_upwards [hClose, hNorm] with x hx hxNorm
          unfold F
          refine (norm_sum_le _ _).trans ?_
          simp_rw [norm_mul]
          calc
            _ ≤ ∑ _j : Fin 5, (1 / 100 : ℝ) * 1 := by
              exact Finset.sum_le_sum fun j _ => mul_le_mul (hx i j) (norm_coord_le_one hxNorm j)
                (norm_nonneg _) (by norm_num)
            _ = _ := by norm_num
        _ = _ := by simp [μ, V, measureReal_def, smul_eq_mul]
    rw [hmEq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le)]
    calc
      _ ≤ V⁻¹ * (V * (1 / 100 * 5)) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hEst) (inv_nonneg.mpr hV.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  have hLow : V ≤ ∑ j : Fin 5, ∫ x, ‖u x j‖ ∂μ := by
    calc
      _ = ∫ _x : Space3, (1 : ℝ) ∂μ := by simp [V, μ, measureReal_def]
      _ ≤ ∫ x, ∑ j : Fin 5, ‖u x j‖ ∂μ := by
        apply integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun j _ => (hU j).norm))
        filter_upwards [hNorm] with x hx
        exact one_le_sum_norms hx
      _ = _ := integral_finsetSum _ (fun j _ => (hU j).norm)
  have hHigh : (∑ j : Fin 5, ∫ x, ‖u x j‖ ∂μ) ≤ 5 * (V / 10 + V * (1 / 100 * 5)) := by
    calc
      _ ≤ ∑ j : Fin 5, (V / 10 + V * (1 / 100 * 5)) := by
        apply Finset.sum_le_sum
        intro j _
        have h1 : Integrable (fun x => ‖u x j - m j‖) μ := ((hU j).sub (integrable_const _)).norm
        calc
          _ ≤ ∫ x, ‖u x j - m j‖ + ‖m j‖ ∂μ :=
            integral_mono (hU j).norm (h1.add (integrable_const _)) (fun x => norm_le_norm_sub_add _ _)
          _ = (∫ x, ‖u x j - m j‖ ∂μ) + V * ‖m j‖ := by
            rw [integral_add h1 (integrable_const _)]
            simp [μ, V, measureReal_def, smul_eq_mul]
          _ ≤ _ := add_le_add (hOsc j) (mul_le_mul_of_nonneg_left (hm j) hV.le)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith [hLow.trans hHigh]

theorem cone_has_no_weak_unit_normal : ¬ HasWeakUnitNormal coneJacobian := by
  rintro ⟨u, hu, huAE⟩
  choose g hg hgWeak using fun (i : Fin 5) (j : Fin 3) => (hu i).2 j
  have huInt (i : Fin 5) : IntegrableOn (fun x => u x i) (disk 3) := (hu i).1.integrable (by norm_num)
  have hgInt (i : Fin 5) (j : Fin 3) : IntegrableOn (g i j) (disk 3) :=
    (hg i j).integrable (by norm_num)
  have huBound (i : Fin 5) : ∀ᵐ x ∂(volume.restrict (disk 3)), ‖u x i‖ ≤ 1 := by
    filter_upwards [huAE] with x hx
    exact norm_coord_le_one hx.1 i
  have hgSq (i : Fin 5) (j : Fin 3) : IntegrableOn (fun x => g i j x ^ 2) (disk 3) := by
    simpa [IntegrableOn, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (hg i j).integrable_norm_rpow (by simp) (by simp)
  let G (i : Fin 5) (j : Fin 3) := extendFromDisk (g i j)
  have hG (i : Fin 5) (j : Fin 3) : Integrable (fun x => (G i j x) ^ 2) := by
    apply (integrable_extendFromDisk (hgSq i j)).congr
    filter_upwards with x
    by_cases hx : x ∈ disk 3 <;> simp [G, extendFromDisk, hx]
  let rawEnergy (x : Space3) : ℝ := ∑ i : Fin 5, ∑ j : Fin 3, (G i j x) ^ 2
  have hRaw : Integrable rawEnergy := integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hG i j))
  let E (x : Space3) : ℝ := |hRaw.aestronglyMeasurable.mk rawEnergy x|
  have hEq : rawEnergy =ᵐ[volume] E := by
    filter_upwards [hRaw.aestronglyMeasurable.ae_eq_mk] with x hx
    change rawEnergy x = |hRaw.aestronglyMeasurable.mk rawEnergy x|
    rw [← hx, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hE : Integrable E := hRaw.congr hEq
  have hEm : Measurable E := hRaw.aestronglyMeasurable.stronglyMeasurable_mk.measurable.abs
  obtain ⟨R, hR, hUniform⟩ := projection_uniform_entries
  obtain ⟨ε, hε, hεR, hε32, a, ha, hSmall⟩ := exists_shell_with_small_ball_energy hE hEm
    (fun x => abs_nonneg _) (δ := 1 / 640000) (by norm_num) hR
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  let m (p : Space3) : Vector5 := fun i => ballAverage (extendFromDisk (fun x => u x i)) p ε
  have hm : Continuous m := continuous_pi fun i => continuous_ballAverage (integrable_extendFromDisk (huInt i)) hε
  let v (p : Space3) : Vector5 := m p - (tangentProjection p).mulVec (m p)
  have hT := continuousOn_tangentProjection.mono (fun _ => compactAnnulus_nonzero)
  have hvCont : ContinuousOn v compactAnnulus := by
    apply continuousOn_pi.mpr
    intro i
    apply ((continuous_apply i).comp hm).continuousOn.sub
    change ContinuousOn (fun p => ∑ j : Fin 5, tangentProjection p i j * m p j) compactAnnulus
    apply continuousOn_finsetSum
    intro j _
    exact (continuousOn_pi.mp (continuousOn_pi.mp hT i) j).mul ((continuous_apply j).comp hm).continuousOn
  have hProjected (p : Space3) (hp : ‖p‖ = a) : v p ≠ 0 := by
    let Q := ball p ε
    let Q₂ := ball p (2 * ε)
    have hAnn := ball_in_annulus ha hp hε32
    have hDisk : closedBall p (2 * ε) ⊆ disk 3 := hAnn.trans compactAnnulus_subset_disk
    have hQ₂ : Q₂ ⊆ disk 3 := ball_subset_closedBall.trans hDisk
    have hQ : Q ⊆ disk 3 := (ball_subset_ball (by linarith)).trans hQ₂
    have hAnnP : p ∈ compactAnnulus := hAnn (mem_closedBall_self (by positivity))
    have hAve (i : Fin 5) : m p i = ballAverage (fun x => u x i) p ε := by
      simp only [m, ballAverage]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp [extendFromDisk, hQ hx]
    have hE_gSq (i : Fin 5) (j : Fin 3) : (∫ x in Q₂, g i j x ^ 2) ≤ ε / 640000 := by
      have hE_le : (∫ x in Q₂, g i j x ^ 2) ≤ ∫ x in Q₂, E x := by
        apply integral_mono_ae ((hgSq i j).mono_set hQ₂) (hE.mono_measure Measure.restrict_le_self)
        filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hEq] with x hx he
        rw [← he]
        have h1 : (G i j x) ^ 2 ≤ ∑ k : Fin 3, (G i k x) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (G i k x)) (Finset.mem_univ j)
        have h2 : (∑ k : Fin 3, (G i k x) ^ 2) ≤ rawEnergy x := by
          unfold rawEnergy
          exact Finset.single_le_sum (f := fun a : Fin 5 => ∑ k : Fin 3, (G a k x) ^ 2)
            (fun a _ => Finset.sum_nonneg fun k _ => sq_nonneg (G a k x)) (Finset.mem_univ i)
        simpa [G, extendFromDisk, hQ₂ hx] using h1.trans h2
      refine hE_le.trans ?_
      calc
        _ ≤ (1 / 640000 : ℝ) * ε := hSmall p hp
        _ = ε / 640000 := by ring
    have hL1 (i : Fin 5) (j : Fin 3) : (∫ x in Q₂, ‖g i j x‖) ≤ ε ^ 2 / 100 := by
      have h := integral_norm_sq_le_volume_energy p (2 * ε)
        ((hg i j).mono_measure (Measure.restrict_mono hQ₂ le_rfl))
      rw [real_volume_ball_three p (by positivity)] at h
      have hs := h.trans (mul_le_mul_of_nonneg_left (hE_gSq i j) (by positivity))
      have hs' : (∫ x in Q₂, ‖g i j x‖) ^ 2 ≤ (ε ^ 2 / 100) ^ 2 := by
        calc
          _ ≤ (2 * (2 * ε)) ^ 3 * (ε / 640000) := hs
          _ = _ := by ring
      have hnonneg : 0 ≤ ∫ x in Q₂, ‖g i j x‖ := integral_nonneg fun _ => norm_nonneg _
      nlinarith [sq_nonneg ε]
    have hOsc (i : Fin 5) : (∫ x in Q, ‖u x i - m p i‖) ≤ volume.real Q / 10 := by
      rw [hAve i]
      have he := weak_ball_poincare hε hDisk (huInt i) (hgInt i) (hgWeak i) (huBound i)
      have hs : (∑ j : Fin 3, ∫ x in Q₂, ‖g i j x‖) ≤ 3 * (ε ^ 2 / 100) := by
        exact (Finset.sum_le_sum (fun j _ => hL1 i j)).trans_eq (by simp)
      rw [real_volume_ball_three p hε]
      exact he.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans (by nlinarith [pow_nonneg hε.le 3]))
    have hAE := ae_mono (Measure.restrict_mono hQ le_rfl) huAE
    have hUnit : ∀ᵐ x ∂(volume.restrict Q), dot (u x) (u x) = 1 := by
      filter_upwards [hAE] with x hx
      exact hx.1
    have hOrth : ∀ᵐ x ∂(volume.restrict Q), (tangentProjection x).mulVec (u x) = 0 := by
      filter_upwards [hAE] with x hx
      have hj : (coneJacobian x).transpose.mulVec (u x) = 0 := by
        funext j
        exact hx.2 j
      rw [tangentProjection, ← Matrix.mulVec_mulVec, hj, Matrix.mulVec_zero]
    have hClose : ∀ᵐ x ∂(volume.restrict Q), ∀ i j,
        ‖tangentProjection p i j - tangentProjection x i j‖ ≤ 1 / 100 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hDist : dist x p < ε := hx
      have hxAnn : x ∈ compactAnnulus := hAnn (show dist x p ≤ 2 * ε by linarith)
      exact hUniform p hAnnP x hxAnn (by rw [dist_comm]; exact hDist.trans hεR)
    exact projection_of_average_nonzero hε (m p) (fun i => (huInt i).mono_set hQ)
      hUnit hOrth hAve hOsc hClose
  let X := cubeSurfacePoint a
  have hX (p : unitInterval × unitInterval) : ‖X p‖ = a := norm_cubeSurfacePoint ha0.le p
  let b (p : unitInterval × unitInterval) := v (X p)
  have hb : Continuous b := hvCont.comp_continuous (continuous_cubeSurfacePoint a) (fun p =>
    ball_in_annulus ha (hX p) hε32 (mem_closedBall_self (by positivity)))
  have hb0 (p : unitInterval × unitInterval) : b p ≠ 0 := hProjected (X p) (hX p)
  let r (p : unitInterval × unitInterval) := Real.sqrt (dot (b p) (b p))
  have hr (p : unitInterval × unitInterval) : 0 < r p := Real.sqrt_pos.2 (dot_self_pos_of_nonzero (hb0 p))
  have hcR : Continuous r := by unfold r dot; fun_prop
  let n (p : unitInterval × unitInterval) := (r p)⁻¹ • b p
  have hn : Continuous n := (hcR.inv₀ (fun p => (hr p).ne')).smul hb
  have hnUnit (p : unitInterval × unitInterval) : dot (n p) (n p) = 1 := by
    have hsq : r p ^ 2 = dot (b p) (b p) := Real.sq_sqrt (dot_self_pos_of_nonzero (hb0 p)).le
    change dot ((r p)⁻¹ • b p) ((r p)⁻¹ • b p) = 1
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← pow_two, inv_pow, hsq,
      inv_mul_cancel₀ (dot_self_pos_of_nonzero (hb0 p)).ne']
  have hnOrth (p : unitInterval × unitInterval) :
      (targetFrame (colatitude p) (azimuth p)).transpose.mulVec (n p) = 0 := by
    let A := targetFrame (colatitude p) (azimuth p)
    have he : tangentProjection (X p) = A * A.transpose := tangentProjection_cubeSurfacePoint ha0 p
    have hMul : A.transpose * tangentProjection (X p) = A.transpose := by
      rw [he, ← Matrix.mul_assoc, targetFrame_transpose_mul, Matrix.one_mul]
    have hB : A.transpose.mulVec (b p) = 0 := by
      change A.transpose.mulVec (m (X p) - (tangentProjection (X p)).mulVec (m (X p))) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMul, sub_self]
    change A.transpose.mulVec ((r p)⁻¹ • b p) = 0
    rw [Matrix.mulVec_smul, hB, smul_zero]
  exact no_continuous_polar_normal n hn hnUnit hnOrth
    (fun p => by simp [n, r, b, X, cubeSurfacePoint_periodic])
    (fun p => by simp [n, r, b, X, cubeSurfacePoint_north])
    (fun p => by simp [n, r, b, X, cubeSurfacePoint_south])

end OMA.MO286784

end NoWeakNormal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286784.main) :=
  OMA.MO286784.refute_of_no_weak_unit_normal OMA.MO286784.cartesianCone
    OMA.MO286784.coneJacobian OMA.MO286784.cartesianCone_W22Jacobian
    OMA.MO286784.ae_coneJacobian_gram OMA.MO286784.cone_has_no_weak_unit_normal

end
