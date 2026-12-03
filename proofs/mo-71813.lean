import OMAStatements.S_mo_71813
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# A two-element counterexample to MathOverflow 71813

The witness uses the normalized Hermite and B-spline bases with two equal elements.
Diffusion and reaction are sums of weighted box densities. The interval integrals
reduce to rational monomial moments, and all finite arithmetic is checked by Lean.
-/

namespace OMA.Mo71813Counterexample

open MeasureTheory Polynomial Set
open scoped BigOperators Interval Polynomial
open OMA.S_mo_71813

private abbrev Coefficients := Fin 4 → ℚ

private def hermiteCoeffs : Fin 2 → Fin 4 → Coefficients :=
  ![![![0, 0, 12, -16], ![0, 1, -4, 4], ![0, 0, -2, 4], ![0, 0, 0, 0] ],
    ![![-4, 24, -36, 16], ![0, 0, 0, 0], ![-2, 8, -10, 4], ![-1, 5, -8, 4] ] ]

private def bsplineCoeffs : Fin 2 → Fin 4 → Coefficients :=
  ![![![0, 6, -24, 24], ![0, 0, 12, -20], ![0, 0, 0, 4], ![0, 0, 0, 0] ],
    ![![0, 0, 0, 0], ![4, -12, 12, -4], ![-8, 36, -48, 20], ![6, -30, 48, -24] ] ]

private noncomputable def cubic (c : Coefficients) : ℝ[X] :=
  C (c 0 : ℝ) + C (c 1 : ℝ) * X + C (c 2 : ℝ) * X^2 + C (c 3 : ℝ) * X^3

private def derivativeCoeffs (c : Coefficients) : Coefficients :=
  ![c 1, 2 * c 2, 3 * c 3, 0]

private theorem cubic_derivative (c : Coefficients) :
    (cubic c).derivative = cubic (derivativeCoeffs c) := by
  apply Polynomial.funext
  intro x
  simp [cubic, derivativeCoeffs, Polynomial.derivative_add, Polynomial.derivative_mul,
    Matrix.cons_val_two, Matrix.cons_val_three]
  ring

private theorem hermite_pieces :
    hermitePiece 2 = fun e j => cubic (hermiteCoeffs e j) := by
  funext e j
  fin_cases e <;> fin_cases j <;> apply Polynomial.funext <;> intro x <;>
    norm_num [hermitePiece, mesh, hermiteCoeffs, cubic, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> ring

private theorem bspline_pieces :
    bsplinePiece 2 = fun e j => cubic (bsplineCoeffs e j) := by
  funext e j
  fin_cases e <;> fin_cases j <;> apply Polynomial.funext <;> intro x <;>
    norm_num [bsplinePiece, coxPiece, doubleKnot, mesh, bsplineCoeffs, cubic, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> ring

private noncomputable def evaluate (c : Coefficients) (x : ℝ) : ℝ :=
  ∑ i : Fin 4, (c i : ℝ) * x^i.val

private theorem cubic_eval (c : Coefficients) (x : ℝ) :
    (cubic c).eval x = evaluate c x := by
  simp [cubic, evaluate, Fin.sum_univ_four]

/-- Both normalized bases join in value and first derivative and vanish at the endpoints. -/
private theorem basis_endpoint_jets (c : Fin 2 → Fin 4 → Coefficients)
    (hc : c = hermiteCoeffs ∨ c = bsplineCoeffs) (j : Fin 4) :
    (cubic (c 0 j)).eval 0 = 0 ∧ (cubic (c 1 j)).eval 1 = 0 ∧
    (cubic (c 0 j)).eval (1/2) = (cubic (c 1 j)).eval (1/2) ∧
    (cubic (c 0 j)).derivative.eval (1/2) = (cubic (c 1 j)).derivative.eval (1/2) := by
  rcases hc with rfl | rfl <;> fin_cases j <;>
    norm_num [hermiteCoeffs, bsplineCoeffs, cubic_derivative, cubic_eval, evaluate,
      derivativeCoeffs, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

private def moment (n : ℕ) (lo hi : ℚ) : ℚ :=
  (hi^(n+1) - lo^(n+1)) / (n+1)

private def productIntegral (c d : Coefficients) (lo hi : ℚ) : ℚ :=
  ∑ i : Fin 4, ∑ j : Fin 4, c i * d j * moment (i.val+j.val) lo hi

private theorem continuous_evaluate (c : Coefficients) : Continuous (evaluate c) := by
  fun_prop [evaluate]

private theorem integral_evaluate_mul (c d : Coefficients) (lo hi : ℚ) :
    (∫ x in (lo : ℝ)..(hi : ℝ), evaluate c x * evaluate d x) =
      (productIntegral c d lo hi : ℝ) := by
  have hc (i j : Fin 4) : Continuous (fun x : ℝ => ((c i : ℝ) * (d j : ℝ)) * x^(i.val+j.val)) :=
    continuous_const.mul (continuous_id.pow _)
  calc
    _ = ∫ x in (lo : ℝ)..(hi : ℝ),
        ∑ i : Fin 4, ∑ j : Fin 4, ((c i : ℝ) * (d j : ℝ)) * x^(i.val+j.val) := by
      congr 1
      funext x
      simp only [evaluate]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, pow_add]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [productIntegral, Rat.cast_sum, Rat.cast_mul]
      rw [intervalIntegral.integral_finsetSum (fun i _ =>
        (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      push_cast [moment]
      rfl



private def delta : ℚ := 1/2400

private noncomputable def weightedBox (center weight : ℚ) (x : ℝ) : ℝ :=
  (Icc ((center - delta : ℚ) : ℝ) ((center + delta : ℚ) : ℝ)).indicator
    (fun _ => ((weight / (2 * delta) : ℚ) : ℝ)) x

private abbrev Boxes := Fin 3 → ℚ × ℚ

private def diffusionBoxes : Boxes := ![(23/24, 10), (13/24, 1000), (7/24, 1)]
private def reactionBoxes : Boxes := ![(3/24, 100), (5/24, 1), (2/24, 1)]

private noncomputable def material (background : ℚ) (boxes : Boxes) (x : ℝ) : ℝ :=
  (background : ℝ) + ∑ k : Fin 3, weightedBox (boxes k).1 (boxes k).2 x

private noncomputable def aWitness := material (1/10000) diffusionBoxes
private noncomputable def bWitness := material 0 reactionBoxes

private theorem weightedBox_nonneg (center weight : ℚ) (hw : 0 ≤ weight) (x : ℝ) :
    0 ≤ weightedBox center weight x := by
  classical
  simp only [weightedBox, Set.indicator_apply]
  split_ifs
  · exact_mod_cast (div_nonneg hw (by norm_num [delta] : 0 ≤ (2 : ℚ) * delta))
  · exact le_rfl

private theorem material_lower (background : ℚ) (boxes : Boxes)
    (hw : ∀ k, 0 ≤ (boxes k).2) (x : ℝ) : (background : ℝ) ≤ material background boxes x := by
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
    weightedBox_nonneg _ _ (hw k) x)

private theorem diffusion_lower (x : ℝ) : (1/10000 : ℝ) ≤ aWitness x := by
  have h := material_lower (1/10000) diffusionBoxes (by
    intro k
    fin_cases k <;> norm_num [diffusionBoxes, Matrix.cons_val_two]) x
  simpa [aWitness] using h

private theorem reaction_nonneg (x : ℝ) : 0 ≤ bWitness x := by
  have h := material_lower 0 reactionBoxes (by
    intro k
    fin_cases k <;> norm_num [reactionBoxes, Matrix.cons_val_two]) x
  simpa [bWitness] using h

private theorem weightedBox_mul (center weight : ℚ) (f : ℝ → ℝ) :
    (fun x => weightedBox center weight x * f x) =
      (Icc ((center - delta : ℚ) : ℝ) ((center + delta : ℚ) : ℝ)).indicator
        (fun x => ((weight / (2 * delta) : ℚ) : ℝ) * f x) := by
  funext x
  rw [weightedBox]
  by_cases hx : x ∈ Icc ((center - delta : ℚ) : ℝ) ((center + delta : ℚ) : ℝ)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

private theorem weightedBox_integrable_mul (center weight : ℚ) {f : ℝ → ℝ}
    (hf : Continuous f) (lo hi : ℝ) :
    IntervalIntegrable (fun x => weightedBox center weight x * f x) volume lo hi := by
  rw [weightedBox_mul, intervalIntegrable_iff]
  exact ((continuous_const.mul hf).intervalIntegrable lo hi).def'.indicator measurableSet_Icc

private theorem material_integrable_mul (background : ℚ) (boxes : Boxes)
    {f : ℝ → ℝ} (hf : Continuous f) (lo hi : ℝ) :
    IntervalIntegrable (fun x => material background boxes x * f x) volume lo hi := by
  simp only [material, add_mul, Finset.sum_mul]
  refine ((continuous_const.mul hf).intervalIntegrable lo hi).add ?_
  exact IntervalIntegrable.sum Finset.univ (fun k _ =>
    weightedBox_integrable_mul (boxes k).1 (boxes k).2 hf lo hi)

private theorem material_integrable (background : ℚ) (boxes : Boxes) :
    IntervalIntegrable (material background boxes) volume 0 1 := by
  simpa using material_integrable_mul background boxes (continuous_const (y := (1 : ℝ))) 0 1

private def clippedBoxIntegral (center weight : ℚ) (c d : Coefficients)
    (lo hi : ℚ) : ℚ :=
  let left := max (center - delta) lo
  let right := min (center + delta) hi
  if left ≤ right then weight / (2 * delta) * productIntegral c d left right else 0

/-- Restriction to a cell clips the support of the closed box. Interval endpoints have zero mass. -/
private theorem integral_weightedBox (center weight : ℚ) (c d : Coefficients)
    (lo hi : ℚ) (hab : lo ≤ hi) :
    (∫ x in (lo : ℝ)..(hi : ℝ), weightedBox center weight x * (evaluate c x * evaluate d x)) =
      (clippedBoxIntegral center weight c d lo hi : ℝ) := by
  let left := max (center - delta) lo
  let right := min (center + delta) hi
  have hlohi : (lo : ℝ) ≤ hi := by exact_mod_cast hab
  have hclip :
      Icc ((center - delta : ℚ) : ℝ) ((center + delta : ℚ) : ℝ) ∩
        Icc (lo : ℝ) (hi : ℝ) = Icc (left : ℝ) (right : ℝ) := by
    rw [Icc_inter_Icc]
    simp [left, right, Rat.cast_max, Rat.cast_min]
  rw [weightedBox_mul, intervalIntegral.integral_of_le hlohi, restrict_Ioc_eq_restrict_Icc,
    MeasureTheory.integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    hclip]
  by_cases h : left ≤ right
  · have hR : (left : ℝ) ≤ right := by exact_mod_cast h
    rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hR,
      intervalIntegral.integral_const_mul, integral_evaluate_mul]
    simp [clippedBoxIntegral, left, right, h, Rat.cast_mul]
  · have hR : (right : ℝ) < left := by exact_mod_cast lt_of_not_ge h
    rw [Icc_eq_empty_of_lt hR, Measure.restrict_empty, integral_zero_measure]
    simp [clippedBoxIntegral, left, right, h]

private def materialIntegral (background : ℚ) (boxes : Boxes) (c d : Coefficients)
    (lo hi : ℚ) : ℚ :=
  background * productIntegral c d lo hi +
    ∑ k : Fin 3, clippedBoxIntegral (boxes k).1 (boxes k).2 c d lo hi

private theorem integral_material (background : ℚ) (boxes : Boxes) (c d : Coefficients)
    (lo hi : ℚ) (hab : lo ≤ hi) :
    (∫ x in (lo : ℝ)..(hi : ℝ), material background boxes x * (evaluate c x * evaluate d x)) =
      (materialIntegral background boxes c d lo hi : ℝ) := by
  have hc : Continuous (fun x => evaluate c x * evaluate d x) :=
    (continuous_evaluate c).mul (continuous_evaluate d)
  have hconstant : IntervalIntegrable
      (fun x => (background : ℝ) * (evaluate c x * evaluate d x)) volume (lo : ℝ) (hi : ℝ) :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hb (k : Fin 3) := weightedBox_integrable_mul (boxes k).1 (boxes k).2 hc (lo : ℝ) hi
  have hsum : IntervalIntegrable
      (fun x => ∑ k : Fin 3, weightedBox (boxes k).1 (boxes k).2 x * (evaluate c x * evaluate d x))
      volume (lo : ℝ) (hi : ℝ) :=
    IntervalIntegrable.sum Finset.univ (fun k _ => hb k)
  simp only [material, add_mul, Finset.sum_mul, materialIntegral, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul]
  rw [intervalIntegral.integral_add hconstant hsum,
    intervalIntegral.integral_const_mul, integral_evaluate_mul,
    intervalIntegral.integral_finsetSum (fun k _ => hb k)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => integral_weightedBox _ _ c d lo hi hab

private def cellPoint (e : ℕ) : ℚ := (e : ℚ) / 2

private def ratStiffness (c : Fin 2 → Fin 4 → Coefficients) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => ∑ e : Fin 2,
    let lo := cellPoint e.val
    let hi := cellPoint (e.val + 1)
    materialIntegral (1/10000) diffusionBoxes (derivativeCoeffs (c e i))
      (derivativeCoeffs (c e j)) lo hi +
    materialIntegral 0 reactionBoxes (c e i) (c e j) lo hi

private theorem stiffness_eq_rat (c : Fin 2 → Fin 4 → Coefficients) :
    stiffness (fun e j => cubic (c e j)) aWitness bWitness =
      (ratStiffness c).map (Rat.castHom ℝ) := by
  ext i j
  simp only [stiffness, ratStiffness, Matrix.map_apply, Rat.coe_castHom, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : cellPoint e.val ≤ cellPoint (e.val + 1) := by
    unfold cellPoint
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ e.val) (by norm_num)
  have hmesh (k : ℕ) : mesh 2 k = (cellPoint k : ℝ) := by simp [mesh, cellPoint]
  rw [hmesh, hmesh]
  simp only [cubic_derivative, cubic_eval, Rat.cast_add, aWitness, bWitness]
  have hprod (p q : Coefficients) : Continuous (fun x => evaluate p x * evaluate q x) :=
    (continuous_evaluate p).mul (continuous_evaluate q)
  rw [intervalIntegral.integral_add
    (material_integrable_mul (1/10000) diffusionBoxes
      (hprod (derivativeCoeffs (c e i)) (derivativeCoeffs (c e j))) _ _)
    (material_integrable_mul 0 reactionBoxes (hprod (c e i) (c e j)) _ _),
    integral_material _ _ _ _ _ _ he, integral_material _ _ _ _ _ _ he]





private noncomputable def joinPieces (p q : ℝ[X]) (x : ℝ) : ℝ :=
  if x ≤ 1/2 then p.eval x else q.eval x

private theorem joinPieces_hasDerivAt (p q : ℝ[X])
    (hval : p.eval (1/2) = q.eval (1/2))
    (hslope : p.derivative.eval (1/2) = q.derivative.eval (1/2)) (x : ℝ) :
    HasDerivAt (joinPieces p q) (joinPieces p.derivative q.derivative x) x := by
  rcases lt_trichotomy x (1/2) with hx | hx | hx
  · rw [joinPieces, if_pos hx.le]
    refine (p.hasDerivAt x).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact if_pos (mem_Iio.mp hy).le
  · subst x
    rw [joinPieces, if_pos le_rfl]
    have hl : HasDerivWithinAt (joinPieces p q) (p.derivative.eval (1/2)) (Iic (1/2)) (1/2) :=
      (p.hasDerivAt (1/2)).hasDerivWithinAt.congr_of_mem
        (fun _ hy => if_pos (mem_Iic.mp hy)) (mem_Iic.mpr le_rfl)
    have hr : HasDerivWithinAt (joinPieces p q) (p.derivative.eval (1/2)) (Ici (1/2)) (1/2) := by
      rw [hslope]
      apply (q.hasDerivAt (1/2)).hasDerivWithinAt.congr_of_mem _ (mem_Ici.mpr le_rfl)
      intro y hy
      by_cases h : y ≤ 1/2
      · obtain rfl := le_antisymm h (mem_Ici.mp hy)
        simpa only [joinPieces, if_pos le_rfl] using hval
      · exact if_neg h
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1/2 : ℝ))]
    exact hl.union hr
  · rw [joinPieces, if_neg hx.not_ge]
    refine (q.hasDerivAt x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact if_neg (mem_Ioi.mp hy).not_ge

private theorem joinPieces_C1 (p q : ℝ[X])
    (hval : p.eval (1/2) = q.eval (1/2))
    (hslope : p.derivative.eval (1/2) = q.derivative.eval (1/2)) :
    ContDiff ℝ 1 (joinPieces p q) := by
  have hD := joinPieces_hasDerivAt p q hval hslope
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (hD x).differentiableAt, ?_⟩
  rw [show deriv (joinPieces p q) = joinPieces p.derivative q.derivative from
    funext fun x => (hD x).deriv]
  exact p.derivative.continuous.if_le q.derivative.continuous continuous_id continuous_const
    (fun _ hx => hx ▸ hslope)

private theorem basis_C1_endpoints (c : Fin 2 → Fin 4 → Coefficients)
    (hc : c = hermiteCoeffs ∨ c = bsplineCoeffs) (j : Fin 4) :
    let f := joinPieces (cubic (c 0 j)) (cubic (c 1 j))
    ContDiff ℝ 1 f ∧ f 0 = 0 ∧ f 1 = 0 := by
  obtain ⟨h0, h1, hv, hd⟩ := basis_endpoint_jets c hc j
  refine ⟨joinPieces_C1 _ _ hv hd, ?_, ?_⟩
  · simpa only [joinPieces, if_pos (by norm_num : (0 : ℝ) ≤ 1/2)] using h0
  · simpa only [joinPieces, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1/2)] using h1


/-- The matrices and candidate inverses are over the rationals. -/
private def hermiteMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(83200606699446638113 / 96768000000000000), (2279593107516192949 / 10450944000000000000), (-6580683479309864827051 / 10450944000000000000), (3668572988101 / 28800000000);
    (2279593107516192949 / 10450944000000000000), (25099823039224969051 / 41803776000000000000), (-191188561827945887 / 1548288000000000000), 0;
    (-6580683479309864827051 / 10450944000000000000), (-191188561827945887 / 1548288000000000000), (19771163944497859649051 / 41803776000000000000), (-34995945075697 / 345600000000);
    (3668572988101 / 28800000000), 0, (-34995945075697 / 345600000000), (8983625404303 / 345600000000)]

private def hermiteInverse : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(14857623196076180579677867869338392729671685821421500000 / 128515229306562559042900383304349221541017203946781740759), (-201715880067018483755749021608793120889265101157000000 / 128515229306562559042900383304349221541017203946781740759), (25263852294537259313410437204472979931619556898843000000 / 128515229306562559042900383304349221541017203946781740759), (25608490498263555893255192444580120604814727975471000000 / 128515229306562559042900383304349221541017203946781740759);
    (-201715880067018483755749021608793120889265101157000000 / 128515229306562559042900383304349221541017203946781740759), (214114240703184809941846320300558481700572203733686000000 / 128515229306562559042900383304349221541017203946781740759), (-6126821609608542721330449394136937501367114314000000 / 128515229306562559042900383304349221541017203946781740759), (964610482303663993351379438784178649406083838942000000 / 128515229306562559042900383304349221541017203946781740759);
    (25263852294537259313410437204472979931619556898843000000 / 128515229306562559042900383304349221541017203946781740759), (-6126821609608542721330449394136937501367114314000000 / 128515229306562559042900383304349221541017203946781740759), (44596545188551644475686133817051905556892291733686000000 / 128515229306562559042900383304349221541017203946781740759), (49925368942054228531064266272275906502744816990942000000 / 128515229306562559042900383304349221541017203946781740759);
    (25608490498263555893255192444580120604814727975471000000 / 128515229306562559042900383304349221541017203946781740759), (964610482303663993351379438784178649406083838942000000 / 128515229306562559042900383304349221541017203946781740759), (49925368942054228531064266272275906502744816990942000000 / 128515229306562559042900383304349221541017203946781740759), (73939072995472097006756178372936227456612639503974000000 / 128515229306562559042900383304349221541017203946781740759)]

set_option maxRecDepth 8192 in
private theorem hermite_rat_assembly : ratStiffness hermiteCoeffs = hermiteMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem hermite_inverse_certificate : hermiteInverse * hermiteMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> decide +kernel

private def bsplineMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(25099823039224969051 / 1161216000000000000), (4009091944619200549 / 1393459200000000000), (-10927087293031230949 / 6967296000000000000), 0;
    (4009091944619200549 / 1393459200000000000), (3545257903676524689097 / 557383680000000000), (-3754551332820899998339 / 928972800000000000), (-14111030350633 / 6400000000);
    (-10927087293031230949 / 6967296000000000000), (-3754551332820899998339 / 928972800000000000), (35985979757434198611017 / 13934592000000000000), (5531759819899 / 3840000000);
    0, (-14111030350633 / 6400000000), (5531759819899 / 3840000000), (8983625404303 / 9600000000)]

private def bsplineInverse : Matrix (Fin 4) (Fin 4) ℚ :=
  !![(5947617797310689165051286675015513380571450103713500000 / 128515229306562559042900383304349221541017203946781740759), (-33449123855347287772587880007183938550950652573000000 / 128515229306562559042900383304349221541017203946781740759), (-33789502833658873479328460529080435078804381146000000 / 128515229306562559042900383304349221541017203946781740759), (-26794735619546222037538317744004962483502328859500000 / 128515229306562559042900383304349221541017203946781740759);
    (-33449123855347287772587880007183938550950652573000000 / 128515229306562559042900383304349221541017203946781740759), (7675132019801306488421225851654396795712174958854000000 / 128515229306562559042900383304349221541017203946781740759), (13618830274171968233131030818864728686424677717708000000 / 128515229306562559042900383304349221541017203946781740759), (-2881265945764641856346302455422356031281765301719000000 / 128515229306562559042900383304349221541017203946781740759);
    (-33789502833658873479328460529080435078804381146000000 / 128515229306562559042900383304349221541017203946781740759), (13618830274171968233131030818864728686424677717708000000 / 128515229306562559042900383304349221541017203946781740759), (24517700216159479364028183987969716750125212891416000000 / 128515229306562559042900383304349221541017203946781740759), (-5654897553656543441405428359437684170323144023438000000 / 128515229306562559042900383304349221541017203946781740759);
    (-26794735619546222037538317744004962483502328859500000 / 128515229306562559042900383304349221541017203946781740759), (-2881265945764641856346302455422356031281765301719000000 / 128515229306562559042900383304349221541017203946781740759), (-5654897553656543441405428359437684170323144023438000000 / 128515229306562559042900383304349221541017203946781740759), (2053863138763113805743227177026006318239239986221500000 / 128515229306562559042900383304349221541017203946781740759)]

set_option maxRecDepth 8192 in
private theorem bspline_rat_assembly : ratStiffness bsplineCoeffs = bsplineMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem bspline_inverse_certificate : bsplineInverse * bsplineMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> decide +kernel

private theorem cast_inverse {K U : Matrix (Fin 4) (Fin 4) ℚ} (h : U * K = 1) :
    IsUnit (K.map (Rat.castHom ℝ)) ∧
      (K.map (Rat.castHom ℝ))⁻¹ = U.map (Rat.castHom ℝ) := by
  have hR : U.map (Rat.castHom ℝ) * K.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.map_mul, h]
    exact Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hR),
    Matrix.inv_eq_left_inv hR⟩

private def rationalRowSum (A : Matrix (Fin 4) (Fin 4) ℚ) (i : Fin 4) : ℚ :=
  ∑ j : Fin 4, |A i j|

private theorem rowNorm_of_max (A : Matrix (Fin 4) (Fin 4) ℚ) (k : Fin 4)
    (h : ∀ i, rationalRowSum A i ≤ rationalRowSum A k) :
    rowNorm (A.map (Rat.castHom ℝ)) = (rationalRowSum A k : ℝ) := by
  have hrow (i : Fin 4) :
      (∑ j : Fin 4, |(A.map (Rat.castHom ℝ)) i j|) = (rationalRowSum A i : ℝ) := by
    simp only [rationalRowSum, Rat.cast_sum, Rat.cast_abs, Matrix.map_apply, Rat.coe_castHom]
  unfold rowNorm
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    change (∑ j : Fin 4, |(A.map (Rat.castHom ℝ)) i j|) ≤ _
    rw [hrow i]
    exact_mod_cast h i
  · rw [← hrow k]
    exact le_csSup (Set.finite_range _).bddAbove ⟨k, rfl⟩

private theorem hermite_norm :
    rowNorm (hermiteMatrix.map (Rat.castHom ℝ)) = (rationalRowSum hermiteMatrix 0 : ℝ) := by
  apply rowNorm_of_max
  intro i
  fin_cases i <;> simp only [rationalRowSum, Fin.sum_univ_four] <;> decide +kernel

private theorem hermite_inverse_norm :
    rowNorm (hermiteInverse.map (Rat.castHom ℝ)) = (rationalRowSum hermiteInverse 1 : ℝ) := by
  apply rowNorm_of_max
  intro i
  fin_cases i <;> simp only [rationalRowSum, Fin.sum_univ_four] <;> decide +kernel

private theorem hermite_condition :
    conditionInfinity (hermiteMatrix.map (Rat.castHom ℝ)) < 3000 := by
  rw [conditionInfinity, (cast_inverse hermite_inverse_certificate).2, hermite_norm, hermite_inverse_norm]
  exact_mod_cast (show rationalRowSum hermiteMatrix 0 * rationalRowSum hermiteInverse 1 < (3000 : ℚ) by
    simp only [rationalRowSum, Fin.sum_univ_four]
    decide +kernel)

private theorem bspline_norm :
    rowNorm (bsplineMatrix.map (Rat.castHom ℝ)) = (rationalRowSum bsplineMatrix 1 : ℝ) := by
  apply rowNorm_of_max
  intro i
  fin_cases i <;> simp only [rationalRowSum, Fin.sum_univ_four] <;> decide +kernel

private theorem bspline_inverse_norm :
    rowNorm (bsplineInverse.map (Rat.castHom ℝ)) = (rationalRowSum bsplineInverse 2 : ℝ) := by
  apply rowNorm_of_max
  intro i
  fin_cases i <;> simp only [rationalRowSum, Fin.sum_univ_four] <;> decide +kernel

private theorem bspline_condition :
    4000 < conditionInfinity (bsplineMatrix.map (Rat.castHom ℝ)) := by
  rw [conditionInfinity, (cast_inverse bspline_inverse_certificate).2, bspline_norm, bspline_inverse_norm]
  exact_mod_cast (show (4000 : ℚ) < rationalRowSum bsplineMatrix 1 * rationalRowSum bsplineInverse 2 by
    simp only [rationalRowSum, Fin.sum_univ_four]
    decide +kernel)

private theorem hermite_stiffness :
    stiffness (hermitePiece 2) aWitness bWitness = hermiteMatrix.map (Rat.castHom ℝ) := by
  rw [hermite_pieces, stiffness_eq_rat, hermite_rat_assembly]

private theorem bspline_stiffness :
    stiffness (bsplinePiece 2) aWitness bWitness = bsplineMatrix.map (Rat.castHom ℝ) := by
  rw [bspline_pieces, stiffness_eq_rat, bspline_rat_assembly]

end OMA.Mo71813Counterexample

open OMA.Mo71813Counterexample OMA.S_mo_71813 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71813.main) := by
  intro h
  have ha : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x ∈ Icc (0 : ℝ) 1, a₀ ≤ aWitness x :=
    ⟨1/10000, by norm_num, fun x _ => diffusion_lower x⟩
  have hH : IsUnit (stiffness (hermitePiece 2) aWitness bWitness) := by
    rw [hermite_stiffness]
    exact (cast_inverse hermite_inverse_certificate).1
  have hB : IsUnit (stiffness (bsplinePiece 2) aWitness bWitness) := by
    rw [bspline_stiffness]
    exact (cast_inverse bspline_inverse_certificate).1
  have hineq := h 2 (by decide +kernel) aWitness bWitness ha (fun x _ => reaction_nonneg x)
    (material_integrable _ _) (material_integrable _ _) hH hB
  rw [hermite_stiffness, bspline_stiffness] at hineq
  linarith [hermite_condition, bspline_condition]
