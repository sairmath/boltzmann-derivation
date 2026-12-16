module

public import Boltzmann.Molecule.NativeTerminalPositionJointInverse
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix

/-!
# The actual residual Jacobian on the joint separated domain


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 81--82, the substitution following (9.45). Directional difference
quotients of the actual jointly Borel residual give its partial derivative
matrix on the separated domain. Taking the actual determinant and extending
by zero gives a jointly measurable Jacobian there, including all outer
phase, signed-clock and native sphere parameters.

No global continuity of the total reflection, global measurability of an
arbitrary parameterized derivative, supplied derivative or measure law is
assumed. This is a parameter-measurability prerequisite, not a density,
physical fixed-fiber or source identity. The zero extension makes no claim
about the actual derivative outside the separated domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeResidualJointJacobianMeasurable

open MeasureTheory HardSphere Filter
open HardSphere.NativePositionResidualDerivative
open HardSphere.MeasurableNormalReflection HardSphere.ActualOutputNormal
open NativeTerminalPositionJointInverse
open scoped Topology ENNReal

noncomputable section

private theorem measurable_abs_det_partial_on_set
    {P : Type*} [MeasurableSpace P] {d : ℕ}
    (f : P → Velocity d → Velocity d)
    (hf : Measurable (fun z : P × Velocity d => f z.1 z.2))
    (A : Set (P × Velocity d))
    (differentiable : ∀ z ∈ A, DifferentiableAt ℝ (f z.1) z.2) :
    Measurable (fun z : A => |(fderiv ℝ (f z.1.1) z.1.2).det|) := by
  classical
  letI : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSpace (Fin d → Fin d → ℝ))
  letI : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have columns (j : Fin d) :
      Measurable (fun z : A => fderiv ℝ (f z.1.1) z.1.2 (b j)) := by
    let quotient : ℕ → A → Velocity d := fun n z =>
      (n : ℝ) • (f z.1.1 (z.1.2 + (n : ℝ)⁻¹ • b j) - f z.1.1 z.1.2)
    have quotientMeasurable (n : ℕ) : Measurable (quotient n) := by
      have shifted : Measurable (fun z : A =>
          (z.1.1, z.1.2 + (n : ℝ)⁻¹ • b j)) := by fun_prop
      exact (measurable_const : Measurable (fun _ : A => (n : ℝ))).smul
        ((hf.comp shifted).sub (hf.comp measurable_subtype_coe))
    apply measurable_of_tendsto_metrizable quotientMeasurable
    apply tendsto_pi_nhds.mpr
    intro z
    exact ((differentiable z.1 z.2).hasFDerivAt.lim_real (b j)).comp
      tendsto_natCast_atTop_atTop
  let matrix : A → Matrix (Fin d) (Fin d) ℝ := fun z i j =>
    (fderiv ℝ (f z.1.1) z.1.2 (b j)) i
  have matrixMeasurable : Measurable matrix := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (EuclideanSpace.proj i).measurable.comp (columns j)
  have matrixEq (z : A) : matrix z = LinearMap.toMatrix b b
      (fderiv ℝ (f z.1.1) z.1.2).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact ((EuclideanSpace.basisFun (Fin d) ℝ).coe_toBasis_repr_apply
      (fderiv ℝ (f z.1.1) z.1.2 (b j)) i).symm
  have determinantEq (z : A) : (matrix z).det =
      (fderiv ℝ (f z.1.1) z.1.2).det := by
    rw [matrixEq z]
    exact LinearMap.det_toMatrix b _
  have continuousDeterminant :
      Continuous (fun m : Matrix (Fin d) (Fin d) ℝ => m.det) :=
    continuous_id.matrix_det
  have determinantMeasurable := continuousDeterminant.measurable.comp matrixMeasurable
  simpa only [Function.comp_apply, determinantEq] using determinantMeasurable.abs

/-- The literal residual determinant is jointly measurable on the SAME
separated parameter domain as the terminal-position inverse. Its ENNReal
zero extension is measurable on the entire joint carrier. All partial
differentiability and joint Borel regularity are derived from the actual
residual formula; neither is an additional hypothesis. -/
theorem measurable_abs_det_nativeResidualMap_on_separatedDomain
    {d : ℕ} (n0 refF refG : CollisionNormal d) (epsilon gamma delta : ℝ)
    (gammaPositive : 0 < gamma) :
    let f := fun p : Parameters refF refG =>
      nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2
        p.1 (0, p.2.2.1)
        ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
        ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
    let A := separatedDomain epsilon gamma delta refF refG
    Measurable (fun z : A => |(fderiv ℝ (f z.1.1) z.1.2).det|) ∧
      Measurable (A.indicator (fun z =>
        ENNReal.ofReal |(fderiv ℝ (f z.1) z.2).det|)) := by
  classical
  let f := fun p : Parameters refF refG =>
    nativeResidualMap n0 refF refG epsilon p.2.1.1 p.2.1.2
      p.1 (0, p.2.2.1)
      ((p.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((p.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)
  let A := separatedDomain epsilon gamma delta refF refG
  have residualMeasurable :
      Measurable (fun z : Parameters refF refG × Velocity d => f z.1 z.2) := by
    have relativeF : Measurable (fun z : Parameters refF refG × Velocity d =>
        z.2 - z.1.1.2) := by fun_prop
    have relativeG : Measurable (fun z : Parameters refF refG × Velocity d =>
        z.1.2.2.1 - z.2) := by fun_prop
    have normalF := (measurable_outputNormal n0 0).comp relativeF
    have normalG := (measurable_outputNormal n0 0).comp relativeG
    have vectorF : Measurable (fun z : Parameters refF refG × Velocity d =>
        ((z.1.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)) := by
      fun_prop
    have vectorG : Measurable (fun z : Parameters refF refG × Velocity d =>
        ((z.1.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d)) := by
      fun_prop
    have frameF := (measurable_normalReflection refF).comp (normalF.prodMk vectorF)
    have frameG := (measurable_normalReflection refG).comp (normalG.prodMk vectorG)
    have center : Measurable (fun z : Parameters refF refG × Velocity d =>
        (z.1.2.1.2 - z.1.2.1.1)⁻¹ •
          (((0 : Position d) + z.1.2.1.2 • z.1.2.2.1) -
            (z.1.1.1 + z.1.2.1.1 • z.1.1.2))) := by fun_prop
    have coefficient : Measurable (fun z : Parameters refF refG × Velocity d =>
        epsilon / (z.1.2.1.2 - z.1.2.1.1)) := by fun_prop
    exact (measurable_snd.sub center).add (coefficient.smul (frameF.add frameG))
  have differentiable : ∀ z ∈ A, DifferentiableAt ℝ (f z.1) z.2 := by
    intro z hz
    rcases hz with ⟨_, _, firstSpeed, secondSpeed, firstHemisphere, secondHemisphere⟩
    exact (contDiffAt_nativeResidualMap n0 refF refG epsilon z.1.2.1.1 z.1.2.1.2
      z.1.1 (0, z.1.2.2.1)
      ((z.1.2.2.2.1 : (Submodule.span ℝ {(refF : Velocity d)})ᗮ) : Velocity d)
      ((z.1.2.2.2.2 : (Submodule.span ℝ {(refG : Velocity d)})ᗮ) : Velocity d) z.2
      (norm_pos_iff.mp (gammaPositive.trans_le firstSpeed))
      (norm_pos_iff.mp (gammaPositive.trans_le secondSpeed))
      firstHemisphere secondHemisphere).differentiableAt (by simp)
  have onDomain := measurable_abs_det_partial_on_set f residualMeasurable A differentiable
  change Measurable (fun z : A => |(fderiv ℝ (f z.1.1) z.1.2).det|) ∧
    Measurable (A.indicator (fun z => ENNReal.ofReal |(fderiv ℝ (f z.1) z.2).det|))
  refine ⟨onDomain, ?_⟩
  have measurableA : MeasurableSet A :=
    measurableSet_separatedDomain epsilon gamma delta refF refG
  let J := fun z : Parameters refF refG × Velocity d =>
    ENNReal.ofReal |(fderiv ℝ (f z.1) z.2).det|
  have onDomainEq : A.domRestrict (A.indicator J) = fun z : A => J z.1 := by
    funext z
    exact Set.indicator_of_mem z.2 J
  have offDomainEq : Aᶜ.domRestrict (A.indicator J) = fun _ : ↥(Aᶜ) => (0 : ℝ≥0∞) := by
    funext z
    exact Set.indicator_of_notMem z.2 J
  apply measurable_of_restrict_of_restrict_compl measurableA
  · rw [onDomainEq]
    exact onDomain.ennreal_ofReal
  · rw [offDomainEq]
    exact measurable_const

end

end Boltzmann.Molecule.NativeResidualJointJacobianMeasurable
