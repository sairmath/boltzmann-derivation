module

public import Boltzmann.Molecule.ActualResidualSliceApproximation
public import Boltzmann.Molecule.ActualResidualSliceJointMeasurability
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint integrability and bottom-integrated complementary residual approximation

Locked paper: Definition 7.3, Remark 7.4 and Proposition 7.5, printed
pp. 64--67; Proposition 8.14 and Remark 8.15, printed pp. 72--74.
The original bottom tuple is integrated against its native volume, and only
the actual consumed O-vector residuals are inserted as zero. Every other
vector residual and every radial residual retains its complementary volume.
The test is the existing inverse-coordinate test of the SAME continuous
compact original Q, with its inverse Jacobian and printed flux unchanged.

A Borel representative is chosen solely on the native complementary space.
Nonzero scalar dilation and the product projection preserve its AE agreement.
There is no pullback of ambient AE facts to the zero slice. The existing
pointwise compact-bottom bound times the integrable scaled profile proves
joint L1, hence genuine Fubini and integrability of the bottom fiber integral.
The existing bottom-AE slice limit then gives real-atTop dominated convergence.

No inverse-continuity, L1, domination or source-identity premise is supplied.
The target is the bottom integral of the existing fixed-bottom residual-Dirac
fibers, not a newly asserted hybrid vector/history source or physical Delta.
Empty atom and complementary vector carriers are retained. Positive dimension
and epsilon remain the actual approximation hypotheses.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualResidualSliceJointLimit

open Classical MeasureTheory Set Filter
open ActualConsumedResidualSlice
open scoped Topology

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "B" => Definition73BottomEndPhaseConfiguration d M
local notation "R" => M.Atom → Definition73LocalPhaseTimeOutput d

/-- Positive-scale joint L1 and exact Fubini precede the bottom-integrated
limit. Both the iterated and joint native complementary-volume integrals
converge to the SAME original fixed-bottom residual-Dirac pairing. -/
theorem integrable_and_tendsto_joint_complementResidual
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (selection : Finset M.Atom)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : B × R → ℝ) (hQ : Continuous Q) (hcompact : HasCompactSupport Q)
    (profile : ComplementResidual hpath presentations selection d → ℝ)
    (hprofile : ∀ residual, 0 ≤ profile residual)
    (hprofileCompact : HasCompactSupport profile)
    (hprofileOne : ∫ residual : ComplementResidual hpath presentations selection d,
      profile residual ∂volume = 1) :
    let C := ComplementResidual hpath presentations selection d
    let sliceTest := fun (bottom : B) (complement : C) =>
      definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs))
        (insertConsumedZero hpath presentations selection complement)
    let kernel := fun (scale : ℝ) (complement : C) =>
      scale ^ Module.finrank ℝ C * profile (scale • complement)
    let integrand := fun (scale : ℝ) (input : B × C) =>
      kernel scale input.2 * sliceTest input.1 input.2
    (∀ scale : ℝ, 0 < scale →
      Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) ∧
      (∀ bottom : B, Integrable (fun complement : C => integrand scale (bottom, complement))
        (volume : Measure C)) ∧
      Integrable (fun bottom : B => ∫ complement : C,
        integrand scale (bottom, complement) ∂volume) (volume : Measure B) ∧
      (∫ input : B × C, integrand scale input
        ∂((volume : Measure B).prod (volume : Measure C))) =
          ∫ bottom : B, ∫ complement : C, integrand scale (bottom, complement) ∂volume) ∧
    Tendsto (fun scale : ℝ =>
      ∫ bottom : B, ∫ complement : C, integrand scale (bottom, complement) ∂volume)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) ∧
    Tendsto (fun scale : ℝ => ∫ input : B × C, integrand scale input
      ∂((volume : Measure B).prod (volume : Measure C)))
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
  intro C sliceTest kernel integrand
  letI : BorelSpace (Definition73LocalPhaseTimeOutput d) := by
    change BorelSpace (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
    infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure B) := by infer_instance
  letI : SigmaFinite (volume : Measure C) := by infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure C) := by infer_instance
  have sliceMeasurable : Measurable (fun input : B × C => sliceTest input.1 input.2) :=
    ActualResidualSliceJointMeasurability.measurable_inverseTest_complement_joint
      schedule hpath presentations selection epsilon Q hQ.measurable
  have profileIntegrable : Integrable profile (volume : Measure C) :=
    integrable_of_integral_eq_one hprofileOne
  have kernelIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (kernel scale) (volume : Measure C) :=
    (profileIntegrable.comp_smul positive.ne').const_mul _
  have kernelNonnegative (scale : ℝ) (positive : 0 < scale) (complement : C) :
      0 ≤ kernel scale complement :=
    mul_nonneg (pow_nonneg positive.le _) (hprofile _)
  have jointMeasurable (scale : ℝ) (positive : 0 < scale) :
      AEStronglyMeasurable (integrand scale)
        ((volume : Measure B).prod (volume : Measure C)) := by
    let representative := profileIntegrable.aestronglyMeasurable.mk profile
    have representativeMeasurable : Measurable representative :=
      profileIntegrable.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have scaledAgreement :
        (fun complement : C => profile (scale • complement)) =ᵐ[volume]
          (fun complement => representative (scale • complement)) :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure C) positive.ne').ae_eq_comp
        profileIntegrable.aestronglyMeasurable.ae_eq_mk
    have liftedAgreement :
        (fun input : B × C => profile (scale • input.2))
          =ᵐ[(volume : Measure B).prod (volume : Measure C)]
        (fun input => representative (scale • input.2)) :=
      (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure B)) (ν := (volume : Measure C))).ae_eq_comp scaledAgreement
    let representativeIntegrand := fun input : B × C =>
      (scale ^ Module.finrank ℝ C * representative (scale • input.2)) *
        sliceTest input.1 input.2
    have scaledProjection : Measurable (fun input : B × C => scale • input.2) :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure C) positive.ne').measurable.comp
        measurable_snd
    have scaledRepresentative : Measurable
        (fun input : B × C => representative (scale • input.2)) :=
      representativeMeasurable.comp scaledProjection
    have representativeJoint : Measurable representativeIntegrand :=
      ((measurable_const : Measurable
        (fun _ : B × C => scale ^ Module.finrank ℝ C)).mul scaledRepresentative).mul
          sliceMeasurable
    apply representativeJoint.stronglyMeasurable.aestronglyMeasurable.congr
    filter_upwards [liftedAgreement] with input agreement
    change (scale ^ Module.finrank ℝ C * representative (scale • input.2)) *
        sliceTest input.1 input.2 =
      (scale ^ Module.finrank ℝ C * profile (scale • input.2)) * sliceTest input.1 input.2
    rw [agreement]
  obtain ⟨pointwiseBound, _pointwiseNonnegative, pointwiseControl, pointwiseIntegrable⟩ :=
    exists_integrable_compactBottomBound_definition73LiteralResidualCompactTest
      schedule hpath presentations hepsilon Q hQ hcompact
  have jointIntegrable (scale : ℝ) (positive : 0 < scale) :
      Integrable (integrand scale) ((volume : Measure B).prod (volume : Measure C)) := by
    have majorantIntegrable : Integrable (fun input : B × C =>
        (Prod.fst '' tsupport Q).indicator (fun _ => pointwiseBound) input.1 *
          kernel scale input.2) ((volume : Measure B).prod (volume : Measure C)) :=
      pointwiseIntegrable.mul_prod (kernelIntegrable scale positive)
    refine Integrable.mono' (f := integrand scale) majorantIntegrable
      (jointMeasurable scale positive) ?_
    apply Filter.Eventually.of_forall
    intro input
    change ‖kernel scale input.2 * sliceTest input.1 input.2‖ ≤
      (Prod.fst '' tsupport Q).indicator (fun _ => pointwiseBound) input.1 * kernel scale input.2
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (kernelNonnegative scale positive input.2)]
    have bound : ‖sliceTest input.1 input.2‖ ≤
        (Prod.fst '' tsupport Q).indicator (fun _ => pointwiseBound) input.1 :=
      pointwiseControl input.1 (insertConsumedZero hpath presentations selection input.2)
    exact (mul_le_mul_of_nonneg_left bound
      (kernelNonnegative scale positive input.2)).trans_eq (mul_comm _ _)
  obtain ⟨bound, _nonnegative, integrableBound, fiberFacts, convergence⟩ :=
    ActualResidualSliceApproximation.exists_bound_and_ae_tendsto_complementResidual
      schedule hpath presentations selection hd hepsilon Q hQ hcompact
        profile hprofile hprofileCompact hprofileOne
  have iteratedConverges : Tendsto (fun scale : ℝ =>
      ∫ bottom : B, ∫ complement : C, integrand scale (bottom, complement) ∂volume)
      atTop (𝓝 (∫ bottom : B, ∫ outputs : R, Q (bottom, outputs)
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
      exact (jointIntegrable scale positive).integral_prod_left.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
      exact Filter.Eventually.of_forall fun bottom : B => (fiberFacts bottom scale positive).2
    · exact integrableBound
    · exact convergence
  refine ⟨?_, iteratedConverges, ?_⟩
  · intro scale positive
    exact ⟨jointIntegrable scale positive,
      fun bottom => (fiberFacts bottom scale positive).1,
      (jointIntegrable scale positive).integral_prod_left,
      integral_prod (integrand scale) (jointIntegrable scale positive)⟩
  · have eventuallyFubini :
        (fun scale : ℝ => ∫ input : B × C, integrand scale input
          ∂((volume : Measure B).prod (volume : Measure C))) =ᶠ[atTop]
        (fun scale : ℝ => ∫ bottom : B, ∫ complement : C,
          integrand scale (bottom, complement) ∂volume) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with scale positive
      exact integral_prod (integrand scale) (jointIntegrable scale positive)
    exact (tendsto_congr' eventuallyFubini).mpr iteratedConverges

end

end Boltzmann.Molecule.ActualResidualSliceJointLimit
