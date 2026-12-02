import OMAStatements.S_mo_328348
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_328348
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Matrix Topology

private def potential (z : Plane) : ℝ := z.1 ^ 3 * (3 + z.2 ^ 2)

private noncomputable def exampleMap (z : Plane) : Plane :=
  (partialX potential z, partialY potential z)

private theorem exampleMap_formula :
    exampleMap = fun z => (3 * z.1 ^ 2 * (3 + z.2 ^ 2), 2 * z.1 ^ 3 * z.2) := by
  funext z
  apply Prod.ext
  · simp [exampleMap, partialX, potential]
  · simp [exampleMap, partialY, potential]
    ring

private theorem exampleMap_analytic : AnalyticOnNhd ℝ exampleMap disk := by
  rw [exampleMap_formula]
  intro z _
  have hx : AnalyticAt ℝ (fun v : Plane => v.1) z := analyticAt_fst
  have hy : AnalyticAt ℝ (fun v : Plane => v.2) z := analyticAt_snd
  have hthree : AnalyticAt ℝ (fun _ : Plane => (3 : ℝ)) z := analyticAt_const
  have htwo : AnalyticAt ℝ (fun _ : Plane => (2 : ℝ)) z := analyticAt_const
  exact ((hthree.mul (hx.pow 2)).mul (hthree.add (hy.pow 2))).prod
    ((htwo.mul (hx.pow 3)).mul hy)

private theorem exampleMap_smooth : ContDiffOn ℝ ∞ exampleMap closedDisk := by
  rw [exampleMap_formula]
  apply ContDiff.contDiffOn
  fun_prop

private theorem jacobian_formula (z : Plane) :
    jacobian exampleMap z =
      !![6 * z.1 * (3 + z.2 ^ 2), 6 * z.1 ^ 2 * z.2;
         6 * z.1 ^ 2 * z.2, 2 * z.1 ^ 3] := by
  rw [exampleMap_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, partialX, partialY] <;> ring_nf <;> simp

private theorem determinant_formula (z : Plane) :
    (jacobian exampleMap z).det = 12 * z.1 ^ 4 * (3 - 2 * z.2 ^ 2) := by
  rw [jacobian_formula, Matrix.det_fin_two]
  simp
  ring

private theorem determinant_pos {z : Plane} (hz : z ∈ disk) (hx : z.1 ≠ 0) :
    0 < (jacobian exampleMap z).det := by
  rw [determinant_formula]
  have hd : z.1 ^ 2 + z.2 ^ 2 < 1 := hz
  have hy : 0 < 3 - 2 * z.2 ^ 2 := by nlinarith [sq_nonneg z.1]
  have hx4 : 0 < z.1 ^ 4 := by
    rw [show z.1 ^ 4 = (z.1 ^ 2) ^ 2 by ring]
    exact sq_pos_of_ne_zero (sq_pos_of_ne_zero hx).ne'
  exact mul_pos (mul_pos (by norm_num) hx4) hy

private theorem ae_nonzero_first (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hμ : μ {0} = 0) : ∀ᵐ z : Plane ∂ μ.prod ν, z.1 ≠ 0 := by
  rw [ae_iff]
  have hset : {z : Plane | ¬z.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext z
    simp
  rw [hset, Measure.prod_prod, hμ, zero_mul]

private theorem ae_nonzero_volume : ∀ᵐ z : Plane ∂volume, z.1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact ae_nonzero_first volume volume (by simp)

private theorem measurableSet_disk : MeasurableSet disk := by
  apply IsOpen.measurableSet
  exact isOpen_lt (by fun_prop : Continuous (fun z : Plane => z.1 ^ 2 + z.2 ^ 2)) continuous_const

private theorem exampleMap_ae_det :
    ∀ᵐ z ∂volume.restrict disk, 0 < (jacobian exampleMap z).det := by
  filter_upwards [ae_restrict_mem measurableSet_disk, ae_restrict_of_ae ae_nonzero_volume] with z hz hx
  exact determinant_pos hz hx

private theorem positiveDefinite_two (a b c : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) : (!![a,b;b,c] : Mat).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · change Matrix.conjTranspose (!![a,b;b,c] : Mat) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro v hv
    have hq : star v ⬝ᵥ ((!![a,b;b,c] : Mat) *ᵥ v) =
        v 0 * (a * v 0 + b * v 1) + v 1 * (b * v 0 + c * v 1) := by
      simp [Matrix.vecHead, Matrix.vecTail]
    rw [hq]
    apply (mul_pos_iff_of_pos_left ha).mp
    calc
      0 < (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * (v 1) ^ 2 := by
        by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := by
            intro h
            apply hv
            funext i
            fin_cases i <;> simp [h, hv1]
          simpa [hv1] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hv0)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hv1))
      _ = a * (v 0 * (a * v 0 + b * v 1) + v 1 * (b * v 0 + c * v 1)) := by ring

private noncomputable def signX (z : Plane) : ℝ := if 0 < z.1 then 1 else -1

private noncomputable def examplePolar (z : Plane) : Mat := if 0 < z.1 then 1 else -1

private theorem examplePolar_entry (z : Plane) : examplePolar z 0 0 = signX z := by
  by_cases h : 0 < z.1 <;> simp [examplePolar, signX, h]

private theorem examplePolar_ae :
    ∀ᵐ z ∂volume.restrict disk, IsPolarFactor (jacobian exampleMap z) (examplePolar z) := by
  filter_upwards [ae_restrict_mem measurableSet_disk, ae_restrict_of_ae ae_nonzero_volume] with z hz hx
  let a := 6 * z.1 * (3 + z.2 ^ 2)
  let b := 6 * z.1 ^ 2 * z.2
  let c := 2 * z.1 ^ 3
  have hmatrix : jacobian exampleMap z = !![a,b;b,c] := jacobian_formula z
  have hdet : 0 < a * c - b ^ 2 := by
    have hd := determinant_pos hz hx
    rw [hmatrix, Matrix.det_fin_two] at hd
    simpa [pow_two] using hd
  by_cases hxpos : 0 < z.1
  · have ha : 0 < a := by dsimp [a]; positivity
    unfold IsPolarFactor examplePolar
    rw [if_pos hxpos]
    refine ⟨by simp, jacobian exampleMap z, ?_, by simp⟩
    rw [hmatrix]
    exact positiveDefinite_two a b c ha hdet
  · have hxneg : z.1 < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx
    have ha : 0 < -a := by
      exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hxneg)
        (by positivity))
    have hdet' : 0 < (-a) * (-c) - (-b) ^ 2 := by simpa using hdet
    unfold IsPolarFactor examplePolar
    rw [if_neg hxpos]
    refine ⟨by simp, -jacobian exampleMap z, ?_, by simp⟩
    have hneg : -jacobian exampleMap z = !![-a,-b;-b,-c] := by
      rw [hmatrix]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hneg]
    exact positiveDefinite_two (-a) (-b) (-c) ha hdet'

private noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def scaledBump (n : ℕ) (x : ℝ) : ℝ :=
  bump (((n : ℝ) + 1) * x)

private noncomputable def testFunction (n : ℕ) (z : Plane) : ℝ :=
  scaledBump n z.1 * bump z.2

private theorem bump_at_zero : bump (0 : ℝ) = 1 :=
  bump.one_of_mem_closedBall (by norm_num [bump, Metric.mem_closedBall])

private theorem bump_zero_of_le_abs {x : ℝ} (hx : 1 / 4 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, Real.dist_eq] using hx

private theorem abs_le_stretch (n : ℕ) (x : ℝ) : |x| ≤ |((n : ℝ) + 1) * x| := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem scaledBump_zero_of_le_abs (n : ℕ) {x : ℝ} (hx : 1 / 4 ≤ |x|) :
    scaledBump n x = 0 :=
  bump_zero_of_le_abs (hx.trans (abs_le_stretch n x))

private theorem scaledBump_smooth (n : ℕ) : ContDiff ℝ ∞ (scaledBump n) :=
  bump.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => ((n : ℝ) + 1) * x))

private theorem testFunction_smooth (n : ℕ) : ContDiff ℝ ∞ (testFunction n) :=
  ((scaledBump_smooth n).comp contDiff_fst).mul (bump.contDiff.comp contDiff_snd)

private theorem testFunction_deriv (n : ℕ) (z : Plane) :
    partialX (testFunction n) z = deriv (scaledBump n) z.1 * bump z.2 := by
  simp [partialX, testFunction, deriv_mul_const_field]

private theorem testFunction_abs_le (n : ℕ) (z : Plane) : |testFunction n z| ≤ 1 := by
  have h1 : 0 ≤ scaledBump n z.1 := bump.nonneg
  have h2 : 0 ≤ bump z.2 := bump.nonneg
  have h3 : scaledBump n z.1 ≤ 1 := bump.le_one
  rw [testFunction, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  calc
    scaledBump n z.1 * bump z.2 ≤ 1 * bump z.2 := mul_le_mul_of_nonneg_right h3 h2
    _ ≤ 1 := by simpa using (bump.le_one (x := z.2))

private theorem testFunction_support (n : ℕ) :
    tsupport (testFunction n) ⊆ openRectangle (-1 / 2, -1 / 2) (1 / 2, 1 / 2) := by
  let B := closedRectangle (-(1 / 4), -(1 / 4)) (1 / 4, 1 / 4)
  have hsupport : Function.support (testFunction n) ⊆ B := by
    intro z hz
    change testFunction n z ≠ 0 at hz
    have hx : |z.1| < 1 / 4 := by
      by_contra! h
      exact hz (by simp [testFunction, scaledBump_zero_of_le_abs n h])
    have hy : |z.2| < 1 / 4 := by
      by_contra! h
      exact hz (by simp [testFunction, bump_zero_of_le_abs h])
    exact ⟨⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩,
      ⟨(abs_lt.mp hy).1.le, (abs_lt.mp hy).2.le⟩⟩
  have hB : IsClosed B := isClosed_Icc.prod isClosed_Icc
  have hclosure : tsupport (testFunction n) ⊆ B := closure_minimal hsupport hB
  intro z hz
  obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := hclosure hz
  change z.1 ∈ Ioo (-1 / 2) (1 / 2) ∧ z.2 ∈ Ioo (-1 / 2) (1 / 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private noncomputable def testIntervalMeasure : Measure ℝ :=
  volume.restrict (Ioc (-1 / 2) (1 / 2))

private noncomputable def testMeasure : Measure Plane := testIntervalMeasure.prod testIntervalMeasure

private instance : IsFiniteMeasure testIntervalMeasure := by
  unfold testIntervalMeasure
  exact isFiniteMeasure_restrict.mpr (by simp)

private theorem testRectangle_subset :
    closedRectangle (-1 / 2, -1 / 2) (1 / 2, 1 / 2) ⊆ disk := by
  intro z hz
  have hx : z.1 ∈ Icc (-1 / 2) (1 / 2) := hz.1
  have hy : z.2 ∈ Icc (-1 / 2) (1 / 2) := hz.2
  change z.1 ^ 2 + z.2 ^ 2 < 1
  have hx' := mul_nonneg (show 0 ≤ z.1 + 1 / 2 by linarith [hx.1])
    (show 0 ≤ 1 / 2 - z.1 by linarith [hx.2])
  have hy' := mul_nonneg (show 0 ≤ z.2 + 1 / 2 by linarith [hy.1])
    (show 0 ≤ 1 / 2 - z.2 by linarith [hy.2])
  nlinarith

private theorem bump_segment_integral_pos : 0 < ∫ x, bump x ∂testIntervalMeasure := by
  have hout : ∀ x : ℝ, x ∉ Ioc (-1 / 2) (1 / 2) → bump x = 0 := by
    intro x hx
    apply bump_zero_of_le_abs
    by_contra! h
    exact hx ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
  unfold testIntervalMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact ContDiffBump.integral_pos bump

private theorem integral_sign_scaled_deriv (n : ℕ) :
    (∫ x, (if 0 < x then (1 : ℝ) else -1) * deriv (scaledBump n) x ∂testIntervalMeasure) = -2 := by
  let s : ℝ → ℝ := fun x => (if 0 < x then (1 : ℝ) else -1) * deriv (scaledBump n) x
  have hdiff : ∀ x, DifferentiableAt ℝ (scaledBump n) x :=
    fun x => (scaledBump_smooth n).differentiable (by simp) x
  have hcont : Continuous (deriv (scaledBump n)) :=
    (scaledBump_smooth n).continuous_deriv (by simp)
  have hFTC (a b : ℝ) : (∫ x in a..b, deriv (scaledBump n) x) =
      scaledBump n b - scaledBump n a :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hcont.intervalIntegrable a b)
  have h0 : scaledBump n 0 = 1 := by simp [scaledBump, bump_at_zero]
  have hneg : scaledBump n (-1 / 2) = 0 :=
    scaledBump_zero_of_le_abs n (by norm_num)
  have hpos : scaledBump n (1 / 2) = 0 :=
    scaledBump_zero_of_le_abs n (by norm_num)
  have hleftEq : EqOn s (fun x => -deriv (scaledBump n) x) (Ioc (-1 / 2) (0 : ℝ)) := by
    intro x hx
    simp [s, not_lt_of_ge hx.2]
  have hrightEq : EqOn s (deriv (scaledBump n)) (Ioc (0 : ℝ) (1 / 2)) := by
    intro x hx
    simp [s, hx.1]
  have hleftInt : IntegrableOn s (Ioc (-1 / 2) (0 : ℝ)) := by
    apply (hcont.intervalIntegrable (-1 / 2) 0).1.neg.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hleftEq hx).symm
  have hrightInt : IntegrableOn s (Ioc (0 : ℝ) (1 / 2)) := by
    apply (hcont.intervalIntegrable 0 (1 / 2)).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (hrightEq hx).symm
  have ha : (-1 / 2 : ℝ) ≤ 0 := by norm_num
  have hb : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hleft : (∫ x in Ioc (-1 / 2) (0 : ℝ), s x) = -1 := by
    calc
      _ = ∫ x in Ioc (-1 / 2) (0 : ℝ), -deriv (scaledBump n) x :=
        setIntegral_congr_fun measurableSet_Ioc hleftEq
      _ = -1 := by
        rw [integral_neg, ← intervalIntegral.integral_of_le ha, hFTC, h0, hneg]
        norm_num
  have hright : (∫ x in Ioc (0 : ℝ) (1 / 2), s x) = -1 := by
    calc
      _ = ∫ x in Ioc (0 : ℝ) (1 / 2), deriv (scaledBump n) x :=
        setIntegral_congr_fun measurableSet_Ioc hrightEq
      _ = -1 := by rw [← intervalIntegral.integral_of_le hb, hFTC, h0, hpos]; norm_num
  have hdisj : Disjoint (Ioc (-1 / 2) (0 : ℝ)) (Ioc 0 (1 / 2)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  change (∫ x in Ioc (-1 / 2 : ℝ) (1 / 2), s x) = -2
  rw [← Ioc_union_Ioc_eq_Ioc ha hb,
    setIntegral_union hdisj measurableSet_Ioc hleftInt hrightInt, hleft, hright]
  norm_num

private theorem integral_sign_test (n : ℕ) :
    (∫ z, signX z * partialX (testFunction n) z ∂testMeasure) =
      -2 * (∫ x, bump x ∂testIntervalMeasure) := by
  calc
    _ = ∫ z, ((if 0 < z.1 then (1 : ℝ) else -1) * deriv (scaledBump n) z.1) *
          bump z.2 ∂testIntervalMeasure.prod testIntervalMeasure := by
        simp only [testMeasure, testFunction_deriv, signX, mul_assoc]
    _ = (∫ x, (if 0 < x then (1 : ℝ) else -1) * deriv (scaledBump n) x ∂testIntervalMeasure) *
        (∫ x, bump x ∂testIntervalMeasure) :=
      integral_prod_mul (μ := testIntervalMeasure) (ν := testIntervalMeasure)
        (fun x : ℝ => (if 0 < x then (1 : ℝ) else -1) * deriv (scaledBump n) x)
        (fun y : ℝ => bump y)
    _ = _ := by rw [integral_sign_scaled_deriv]

private theorem integral_test_tendsto_zero {g : Plane → ℝ} (hg : Integrable g testMeasure) :
    Tendsto (fun n : ℕ => ∫ z, g z * testFunction n z ∂testMeasure) atTop (𝓝 0) := by
  have hfirst : ∀ᵐ z : Plane ∂testMeasure, z.1 ≠ 0 :=
    ae_nonzero_first testIntervalMeasure testIntervalMeasure (by simp [testIntervalMeasure])
  have hlim : ∀ᵐ z ∂testMeasure,
      Tendsto (fun n : ℕ => g z * testFunction n z) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hfirst] with z hz
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / 4 : ℝ) / |z.1|)
    have hzabs : 0 < |z.1| := abs_pos.mpr hz
    have he : (fun n : ℕ => g z * testFunction n z) =ᶠ[atTop] (fun _ => 0) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hNn' : (1 / 4 : ℝ) / |z.1| ≤ (n : ℝ) + 1 := by linarith
      have hscale : (1 / 4 : ℝ) ≤ |((n : ℝ) + 1) * z.1| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
        exact (div_le_iff₀ hzabs).mp hNn'
      simp [testFunction, scaledBump, bump_zero_of_le_abs hscale]
    exact (tendsto_congr' he).2 tendsto_const_nhds
  have h := tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (F := fun n z => g z * testFunction n z) (f := fun _ => (0 : ℝ))
    (fun z => ‖g z‖)
    (Eventually.of_forall fun n => hg.aestronglyMeasurable.mul
      (testFunction_smooth n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        simpa only [Real.norm_eq_abs] using testFunction_abs_le n z))
    hg.norm hlim
  simpa using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328348.main) := by
  intro universal
  obtain ⟨p, hp, hloc⟩ := universal exampleMap examplePolar
    exampleMap_analytic exampleMap_smooth exampleMap_ae_det examplePolar_ae
  obtain ⟨_, gx, gy, hgx, _, hweak⟩ :=
    hloc (-1 / 2, -1 / 2) (1 / 2, 1 / 2) (by norm_num) (by norm_num)
      testRectangle_subset 0 0
  have hfinite : IsFiniteMeasure testMeasure := by unfold testMeasure; infer_instance
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hg : Integrable gx testMeasure :=
    MemLp.integrable hle (show MemLp gx (ENNReal.ofReal p) testMeasure from hgx)
  have hconstant : (fun n : ℕ => ∫ z, gx z * testFunction n z ∂testMeasure) =
      fun _ => 2 * (∫ x, bump x ∂testIntervalMeasure) := by
    funext n
    have h := (hweak (testFunction n) (testFunction_smooth n) (testFunction_support n)).1
    change (∫ z, examplePolar z 0 0 * partialX (testFunction n) z ∂testMeasure) =
      -(∫ z, gx z * testFunction n z ∂testMeasure) at h
    simp only [examplePolar_entry, integral_sign_test] at h
    linarith
  have hlim := integral_test_tendsto_zero hg
  rw [hconstant] at hlim
  have hz : 2 * (∫ x, bump x ∂testIntervalMeasure) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  linarith [bump_segment_integral_pos]
