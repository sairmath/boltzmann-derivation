module

public import Boltzmann.Molecule.Definition73LiteralResidualInverseCoordinates
public import Boltzmann.Molecule.Definition73FixedBottomGlobalChangeVariables
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Joint ordinary-volume null preimages on the actual strict stratum

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The original bottom phases, all ordered atom outputs and
real atom times remain the coordinates. The literal radius-minus-epsilon
residual and the actual strict incoming stratum are unchanged.

For each measurable null set in the ORIGINAL atom-output product volume,
its actual residual preimage INSIDE the strict stratum has zero joint
bottom/output product volume. At each bottom, the genuine nonnegative
Jacobian formula makes the integral of the actual radial product on this
preimage zero, because its image lies in that null set. The actual radial
product is strictly positive there, giving fiber nullity. The joint event
is measurable by the existing joint history and strict-stratum readers;
the product-measure section theorem then gives joint nullity.

This is a statement about ordinary product volume on the strict stratum,
not nullity for a singular contact measure or a critical fiber. No claim is
made about preimages outside the strict stratum. No profile, inverse
measurability, contact solution, new Jacobian premise, dimension bound,
positive diameter or nonempty carrier is assumed. In particular, there is
no nonlinear pullback of an arbitrary AE identity without this null-set
argument and its explicit measurable envelope.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem strictResidualNullPreimage_fixedBottom
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (nullSet : Set (M.Atom → Definition73LocalPhaseTimeOutput d))
    (hnull : (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) nullSet = 0)
    (eventMeasurable : MeasurableSet
      {outputs : M.Atom → Definition73LocalPhaseTimeOutput d |
        outputs ∈ definition73FixedBottomPrintedStrictStratum hpath presentations bottom ∧
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom outputs ∈ nullSet}) :
    (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))
      {outputs : M.Atom → Definition73LocalPhaseTimeOutput d |
        outputs ∈ definition73FixedBottomPrintedStrictStratum
          hpath presentations bottom ∧
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom outputs ∈ nullSet} = 0 := by
  let originalVolume := Measure.pi fun _ : M.Atom =>
    (volume : Measure (Definition73LocalPhaseTimeOutput d))
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure ℝ))
    infer_instance
  letI : Measure.IsAddHaarMeasure originalVolume := by
    letI : MeasurableAdd (Definition73LocalPhaseTimeOutput d) := by
      change MeasurableAdd (((Position d × Velocity d) × (Position d × Velocity d)) × ℝ)
      infer_instance
    exact Measure.pi.isAddHaarMeasure _
  let residual := definition73FixedBottomLiteralPrintedResidual
    hpath presentations epsilon bottom
  let stratum := definition73FixedBottomPrintedStrictStratum hpath presentations bottom
  let event := {outputs : M.Atom → Definition73LocalPhaseTimeOutput d |
    outputs ∈ stratum ∧ residual outputs ∈ nullSet}
  let jacobian := definition73FixedBottomRadialJacobianProduct hpath presentations bottom
  change originalVolume event = 0
  change MeasurableSet event at eventMeasurable
  have derivativeAt (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
      (member : outputs ∈ event) : DifferentiableAt ℝ residual outputs := by
    have expression : residual = fun current =>
        definition73FixedBottomPrintedResidual hpath presentations epsilon bottom current -
          (fun _ : M.Atom => ((0 : PhasePoint d × PhasePoint d), epsilon)) := by
      funext current atom
      exact Prod.ext (sub_zero _).symm rfl
    rw [expression]
    exact (differentiableAt_definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs member.1).sub_const _
  have imageNull : originalVolume (residual '' event) = 0 :=
    measure_mono_null (by
      rintro _ ⟨outputs, member, rfl⟩
      exact member.2) hnull
  have injective : Set.InjOn residual event := by
    intro first firstMember second secondMember equal
    apply (injOn_definition73FixedBottomPrintedResidual
      schedule hpath presentations epsilon bottom) firstMember.1 secondMember.1
    exact (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := M) (d := d) epsilon).injective equal
  have integralJacobianZero : ∫⁻ outputs in event, jacobian outputs ∂originalVolume = 0 := by
    calc
      _ = ∫⁻ outputs in event,
          ENNReal.ofReal |(fderiv ℝ residual outputs).det| ∂originalVolume := by
        apply setLIntegral_congr_fun eventMeasurable
        intro outputs member
        exact (ofReal_abs_det_fderiv_definition73FixedBottomLiteralPrintedResidual
          schedule hpath presentations epsilon bottom outputs member.1).symm
      _ = originalVolume (residual '' event) :=
        lintegral_abs_det_fderiv_eq_addHaar_image originalVolume eventMeasurable
          (fun outputs member => (derivativeAt outputs member).hasFDerivAt.hasFDerivWithinAt)
          injective
      _ = 0 := imageNull
  have sectionMeasurable : Measurable
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (bottom, outputs)) :=
    measurable_const.prodMk measurable_id
  have jacobianSection :=
    (measurable_definition73FixedBottomRadialJacobianProduct
      (M := M) (d := d) hpath presentations).comp sectionMeasurable
  have jacobianMeasurable : Measurable jacobian := by
    simpa only [Function.comp_def] using jacobianSection
  have almostZero : ∀ᵐ outputs ∂originalVolume, outputs ∈ event → jacobian outputs = 0 :=
    (setLIntegral_eq_zero_iff (μ := originalVolume) (s := event) (f := jacobian)
      eventMeasurable jacobianMeasurable).mp integralJacobianZero
  have positiveOnEvent : ∀ outputs ∈ event, 0 < jacobian outputs := by
    intro outputs member
    exact (definition73FixedBottomRadialJacobianProduct_pos_ne_top
      (M := M) (d := d) hpath presentations bottom outputs member.1).1
  apply (measure_eq_zero_iff_ae_notMem (μ := originalVolume) (s := event)).mpr
  filter_upwards [almostZero] with outputs zeroOnEvent
  intro member
  exact (positiveOnEvent outputs member).ne' (zeroOnEvent member)


/-- The exact joint strict preimage of any measurable null residual set is
null for original bottom volume times original atom-output product volume.
All real diameters and empty carriers are retained. -/
theorem measure_jointStrictPreimage_definition73LiteralResidual_eq_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (nullSet : Set (M.Atom → Definition73LocalPhaseTimeOutput d))
    (hmeas : MeasurableSet nullSet)
    (hnull : (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) nullSet = 0) :
    ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
      (Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d))))
      {history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) |
        history.2 ∈ definition73FixedBottomPrintedStrictStratum
          hpath presentations history.1 ∧
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon history.1 history.2 ∈ nullSet} = 0 := by
  have jointResidualMeasurable : Measurable
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) =>
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon history.1 history.2) := by
    simpa only [definition73FixedBottomLiteralPrintedResidual,
      definition73FixedBottomPrintedResidual, Function.comp_def, Prod.mk.eta] using
      (definition73PrintedHistoryRadiusResidualMeasurableEquiv
      (M := M) (d := d) epsilon).measurable.comp
        (measurable_definition73PrintedHistoryResidual hpath presentations epsilon).snd
  have jointStrictMeasurable : MeasurableSet
      {history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) |
        history.2 ∈ definition73FixedBottomPrintedStrictStratum
          hpath presentations history.1} := by
    simpa only [definition73FixedBottomPrintedStrictStratum,
      Set.mem_preimage, Prod.mk.eta, Set.ofPred_mem_eq] using
      measurableSet_definition73PrintedHistoryStrictStratum (d := d) hpath presentations
  have jointEventMeasurable : MeasurableSet
      {history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) |
        history.2 ∈ definition73FixedBottomPrintedStrictStratum
          hpath presentations history.1 ∧
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon history.1 history.2 ∈ nullSet} :=
    jointStrictMeasurable.inter (hmeas.preimage jointResidualMeasurable)
  let jointEvent : Set (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :=
    {history | history.2 ∈ definition73FixedBottomPrintedStrictStratum
        hpath presentations history.1 ∧
      definition73FixedBottomLiteralPrintedResidual
        hpath presentations epsilon history.1 history.2 ∈ nullSet}
  change ((volume : Measure (Definition73BottomEndPhaseConfiguration d M)).prod
    (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))) jointEvent = 0
  change MeasurableSet jointEvent at jointEventMeasurable
  have fibersNull (bottom : Definition73BottomEndPhaseConfiguration d M) :
      (Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d)))
        (Prod.mk bottom ⁻¹' jointEvent) = 0 := by
    have sectionMeasurable : Measurable
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (bottom, outputs)) :=
      measurable_const.prodMk measurable_id
    have fiberMeasurable : MeasurableSet
        {outputs : M.Atom → Definition73LocalPhaseTimeOutput d |
          outputs ∈ definition73FixedBottomPrintedStrictStratum hpath presentations bottom ∧
          definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon bottom outputs ∈ nullSet} := by
      simpa only [jointEvent, Set.preimage_ofPred_eq] using
        jointEventMeasurable.preimage sectionMeasurable
    have fiberSetEq : Prod.mk bottom ⁻¹' jointEvent =
        {outputs : M.Atom → Definition73LocalPhaseTimeOutput d |
          outputs ∈ definition73FixedBottomPrintedStrictStratum hpath presentations bottom ∧
          definition73FixedBottomLiteralPrintedResidual
            hpath presentations epsilon bottom outputs ∈ nullSet} := rfl
    rw [fiberSetEq]
    exact strictResidualNullPreimage_fixedBottom
      (M := M) (d := d) schedule hpath presentations epsilon bottom nullSet hnull fiberMeasurable
  exact Measure.measure_prod_null_of_ae_null
    (μ := (volume : Measure (Definition73BottomEndPhaseConfiguration d M)))
    (ν := Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d)))
    (s := jointEvent) jointEventMeasurable (Filter.Eventually.of_forall fibersNull)

end

end Boltzmann.Molecule
