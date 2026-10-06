module

public import Boltzmann.Molecule.Definition73LiteralResidualCompactTest
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Integrability without a strict-support cutoff

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The actual fixed-bottom inverse-coordinate test uses the
original literal residual, the original strict incoming stratum and the
printed flux exactly once. A continuous compactly supported original test
need not have its support contained in that stratum.

The literal residual is globally continuous: its vector blocks are the
existing continuous printed expressions, and each scalar block is an actual
separation norm minus epsilon. The SAME shared incoming readers are used
throughout, including at zero separation. Its forward image of a compact
support is therefore compact, without any global properness assumption.

For positive epsilon, the actual real density on the strict stratum equals
the product of actual radius/epsilon factors. That product is globally
continuous, so multiplying it by the original compact test gives a bounded
continuous compactly supported function. Composing on the genuine open
inverse domain and extending by zero gives a measurable bounded function
supported in a compact forward image. Ordinary product volume is finite
there, proving integrability, including empty atom carriers.

There is no assertion of continuity across the strict-image boundary, no
critical-fiber nullity, no off-contact equality of printed and radial flux,
and no unrestricted Delta or physical-indicator identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem integrable_inverseZeroExtension
    {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (measure : Measure E) [IsFiniteMeasureOnCompacts measure]
    (coordinates : OpenPartialHomeomorph E E)
    (forwardContinuous : Continuous (coordinates : E → E))
    (weighted : E → ℝ) (weightedContinuous : Continuous weighted)
    (weightedCompact : HasCompactSupport weighted) :
    Integrable (fun residual : E =>
      if residual ∈ coordinates.target then weighted (coordinates.symm residual) else 0)
      measure := by
  let test := fun residual : E =>
    if residual ∈ coordinates.target then weighted (coordinates.symm residual) else 0
  change Integrable test measure
  have composed : ContinuousOn
      (fun residual : E => weighted (coordinates.symm residual)) coordinates.target :=
    weightedContinuous.continuousOn.comp coordinates.continuousOn_invFun coordinates.mapsTo_symm
  have testMeasurable : Measurable test :=
    composed.measurable_piecewise continuous_const.continuousOn
      coordinates.open_target.measurableSet
  have compactImage : IsCompact (coordinates '' tsupport weighted) :=
    weightedCompact.isCompact.image forwardContinuous
  have supportImage : Function.support test ⊆ coordinates '' tsupport weighted := by
    intro residual hresidual
    have nonzero : test residual ≠ 0 := hresidual
    by_cases member : residual ∈ coordinates.target
    · refine ⟨coordinates.symm residual, subset_tsupport weighted ?_,
        coordinates.right_inv member⟩
      change weighted (coordinates.symm residual) ≠ 0
      simpa only [test, ite_eq_left member] using nonzero
    · exact False.elim (nonzero (by simp only [test, ite_eq_right member]))
  obtain ⟨bound, bounded⟩ := weightedCompact.exists_bound_of_continuous weightedContinuous
  have testBounded : ∀ residual : E, ‖test residual‖ ≤ max bound 0 := by
    intro residual
    by_cases member : residual ∈ coordinates.target
    · simpa only [test, ite_eq_left member] using
        (bounded (coordinates.symm residual)).trans (le_max_left bound 0)
    · simpa only [test, ite_eq_right member, norm_zero] using le_max_right bound 0
  have integrableOnImage : IntegrableOn test (coordinates '' tsupport weighted) measure :=
    IntegrableOn.of_bound compactImage.measure_lt_top testMeasurable.aestronglyMeasurable
      (max bound 0) (Filter.Eventually.of_forall testBounded)
  exact (integrableOn_iff_integrable_of_support_subset supportImage).mp integrableOnImage

variable {M : RawIncidence} {d : ℕ}

/-- The actual literal residual is globally continuous, even at zero
separation. No strictness, positive diameter or residual solution is needed. -/
theorem continuous_definition73FixedBottomLiteralPrintedResidual
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Continuous (definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom) := by
  apply continuous_pi
  intro atom
  have sectionContinuous : Continuous
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (bottom, outputs)) :=
    continuous_const.prodMk continuous_id
  have incomingContinuous := (continuous_definition73HistoryIncoming
    (d := d) hpath presentations atom).comp sectionContinuous
  have outputContinuous : Continuous
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => outputs atom) :=
    continuous_apply atom
  have vectorContinuous :=
    (continuous_definition73PrintedVectorResidual (M.atomKind atom) epsilon).comp
      ((outputContinuous.snd.prodMk incomingContinuous).prodMk outputContinuous.fst)
  have separationContinuous :=
    (incomingContinuous.fst.fst.sub incomingContinuous.snd.fst).add
      (outputContinuous.snd.smul
        (incomingContinuous.fst.snd.sub incomingContinuous.snd.snd))
  exact vectorContinuous.prodMk (separationContinuous.norm.sub continuous_const)

/-- The existing inverse-weighted test is genuinely integrable for every
continuous compact original test, without requiring its support to lie in
the strict stratum. The measure is the unchanged ordinary atom-output volume. -/
theorem integrable_definition73FixedBottomLiteralResidualCompactTest
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (q : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ)
    (hq : Continuous q) (hcompact : HasCompactSupport q) :
    Integrable (definition73FixedBottomLiteralResidualCompactTest
      schedule hpath presentations epsilon bottom q)
      (Measure.pi fun _ : M.Atom => (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (PhasePoint d × PhasePoint d)) := by infer_instance
  letI : SigmaFinite (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
    change SigmaFinite ((volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure ℝ))
    infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (PhasePoint d × PhasePoint d)) := by
    infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (Definition73LocalPhaseTimeOutput d)) := by
    change IsFiniteMeasureOnCompacts ((volume : Measure (PhasePoint d × PhasePoint d)).prod
      (volume : Measure ℝ))
    infer_instance
  letI : IsFiniteMeasureOnCompacts
      (Measure.pi fun _ : M.Atom =>
        (volume : Measure (Definition73LocalPhaseTimeOutput d))) := by infer_instance
  let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
    schedule hpath presentations epsilon bottom
  let radiusProduct := fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d =>
    ∏ atom : M.Atom,
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)).1
      ‖incoming.1.1 - incoming.2.1 +
        (outputs atom).2 • (incoming.1.2 - incoming.2.2)‖ / epsilon
  have radiusContinuous : Continuous radiusProduct := by
    apply continuous_finsetProd
    intro atom _
    have sectionContinuous : Continuous
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (bottom, outputs)) :=
      continuous_const.prodMk continuous_id
    have incomingContinuous := (continuous_definition73HistoryIncoming
      (d := d) hpath presentations atom).comp sectionContinuous
    have timeContinuous : Continuous
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d => (outputs atom).2) :=
      (continuous_apply atom).snd
    exact ((incomingContinuous.fst.fst.sub incomingContinuous.snd.fst).add
      (timeContinuous.smul
        (incomingContinuous.fst.snd.sub incomingContinuous.snd.snd))).norm.div_const epsilon
  have weightedCompact : HasCompactSupport (fun outputs => radiusProduct outputs * q outputs) :=
    hcompact.mul_left
  have integrableExtension := integrable_inverseZeroExtension
    (Measure.pi fun _ : M.Atom =>
      (volume : Measure (Definition73LocalPhaseTimeOutput d))) coordinates
    (continuous_definition73FixedBottomLiteralPrintedResidual
      hpath presentations epsilon bottom)
    (fun outputs => radiusProduct outputs * q outputs) (radiusContinuous.mul hq) weightedCompact
  have sameTest : definition73FixedBottomLiteralResidualCompactTest
      schedule hpath presentations epsilon bottom q =
      fun residual => if residual ∈ coordinates.target then
        radiusProduct (coordinates.symm residual) * q (coordinates.symm residual) else 0 := by
    funext residual
    change (if residual ∈ coordinates.target then
        ((definition73FixedBottomRadialJacobianProduct
            hpath presentations bottom (coordinates.symm residual))⁻¹ *
          definition73FixedBottomPrintedFluxProduct
            hpath presentations epsilon bottom (coordinates.symm residual)).toReal *
          q (coordinates.symm residual) else 0) = _
    by_cases member : residual ∈ coordinates.target
    · simp only [ite_eq_left member]
      rw [definition73FixedBottomFluxRatio_toReal_eq_prod_radius
        hpath presentations hepsilon bottom (coordinates.symm residual)
        (coordinates.map_target member)]
    · simp only [ite_eq_right member]
  rw [sameTest]
  exact integrableExtension

end

end Boltzmann.Molecule
