module

public import Boltzmann.Molecule.Definition73OriginalSharpDomainAmbientNorm
public import Boltzmann.Estimates.Definition93ActualThirtyThreeASignedNativeGain

/-!
# Actual whole33A gain with the original sharp input's ambient norm



Locked Definition7.3/Remark7.4 printed64--65 and Proposition9.3(1)
printed78--79. The original strict-D indicator of a continuous compact
joint test is bounded POINTWISE by its OWN ambient essential norm.
That proved pointwise bound, not an ambient almost-everywhere statement,
is supplied to the existing actual-geometry native signed RN estimate.
The exact scalar-one chart returns the original all-edge/time ambient norm.

The two original fixed ports still precede all analytic parameters and
original presentation choices. The actual time support is derived from
the literal indicator. Original velocity support and the layer-difference
OR spatial/velocity/time-separation condition remain explicit for the SAME
sharp input. The original output measure and epsilon factor are retained.
This proves the continuous-compact sharp-input subclass, not arbitrary
measurable representatives, other physical indicators, noncompact inputs,
physical Delta, every fixed fiber, or full P9.3/P9.7/Section6 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualThirtyThreeASharpAmbientGain

open Classical MeasureTheory NonfullFixedCoordinateTransfer
open scoped ENNReal

noncomputable section

/-- The SAME compact sharp input's ordinary all-edge/time essential norm
controls its native ALL-fixed output, with no supplied pointwise bound. -/
theorem exists_original_fixed_ports_sharp_ambient_norm_gain
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (shape : data.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ)
    (seven : data.incidence.edgeCount = 7) :
    ∃ (F G : data.incidence.Atom) (firstPort secondPort : data.incidence.Port),
      F ≠ G ∧ (∀ atom : data.incidence.Atom, atom = F ∨ atom = G) ∧
      data.incidence.portAtom firstPort = F ∧ data.incidence.portAtom secondPort = G ∧
      data.incidence.edgeForm (data.incidence.portEdge firstPort) = .nonemptyEnd .fixed ∧
      data.incidence.edgeForm (data.incidence.portEdge secondPort) = .nonemptyEnd .fixed ∧
      data.incidence.portEdge firstPort ≠ data.incidence.portEdge secondPort ∧
      (∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges ↔
        edge = data.incidence.portEdge firstPort ∨ edge = data.incidence.portEdge secondPort) ∧
      ∀ (d : ℕ)
        (originalPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hd2 : 2 ≤ d) (epsilon : ℝ) (_he : 0 < epsilon) (tau : PositiveLayerWidth)
        (_hsmall : epsilon ≤ OriginalThirtyThreeCommonThreshold.commonThreshold
          d data.layers.bounds.ellHi (tau.1 : ℝ))
        (upsilon : ℝ) (_hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
        (Cstar : ℝ)
        (Q : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence → ℝ)
        (_continuousQ : Continuous Q) (_compactQ : HasCompactSupport Q),
      let event := {input : Definition73RealAssociatedVariables d data.incidence ×
          Definition73FixedPhaseConfiguration d data.incidence |
        input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
      let q := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        event.indicator Q (nonfullFixedCoordinateMeasurableEquiv state)
      (∀ state, q state ≠ 0 →
        ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) →
      (data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
        ∀ state, q state ≠ 0 →
          (epsilon ^ (1 - upsilon) ≤
            max ‖(state.1 (data.incidence.portEdge firstPort)).1 -
                (state.1 (data.incidence.portEdge secondPort)).1‖
              ‖(state.1 (data.incidence.portEdge firstPort)).2 -
                (state.1 (data.incidence.portEdge secondPort)).2‖ ∨
            epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) →
      let source := schedule.definition73ScheduledRegularJointMeasure originalPresentations epsilon
      let boundaryVolume : Measure (Definition73FixedPhaseConfiguration d data.incidence) := volume
      let rawVolume := (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
        (volume : Measure (Definition73RealAtomTimes data.incidence))
      let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        definition73RestrictFixedPhase d data.incidence state.1
      let positive := (source.withDensity (fun state => ENNReal.ofReal (q state))).map reader
      let negative := (source.withDensity (fun state => ENNReal.ofReal (-q state))).map reader
      let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
      let RQ := fun fixed => factor *
        ((positive.rnDeriv boundaryVolume fixed).toReal -
          (negative.rnDeriv boundaryVolume fixed).toReal)
      Measurable RQ ∧ eLpNorm RQ ∞ boundaryVolume ≤
        ENNReal.ofReal (lpNorm q ∞ rawVolume * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3)) := by
  obtain ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom,
      secondAtom, firstFixed, secondFixed, fixedDifferent, fixedShape, estimate⟩ :=
    ActualThirtyThreeASignedNativeGain.exists_original_fixed_ports_signed_native_gain
      data wellFormed regular shape seven
  refine ⟨F, G, firstPort, secondPort, different, exhaustive, firstAtom,
    secondAtom, firstFixed, secondFixed, fixedDifferent, fixedShape, ?_⟩
  intro d originalPresentations schedule hd2 epsilon he tau hsmall
    upsilon hupsilon Cstar Q continuousQ compactQ
  let X := Definition73RealAssociatedVariables d data.incidence ×
    Definition73FixedPhaseConfiguration d data.incidence
  let event : Set X := {input |
    input.1.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let q := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    event.indicator Q (nonfullFixedCoordinateMeasurableEquiv state)
  dsimp only
  intro velocitySupport paperCases
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      (measurable_snd.comp measurable_fst)
  have measurableQ : Measurable q :=
    (continuousQ.measurable.indicator eventMeasurable).comp
      nonfullFixedCoordinateMeasurableEquiv.measurable
  have bridge := OriginalSharpDomainAmbientNorm.memLp_pointwise_bound_and_raw_norm_eq
    d data.incidence data.layers tau Q continuousQ compactQ
  dsimp only at bridge
  have support : ∀ state, q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    intro state nonzero
    refine ⟨velocitySupport state nonzero, ?_⟩
    have member := Set.mem_of_indicator_ne_zero nonzero
    exact member
  have result := estimate d originalPresentations schedule hd2 epsilon he tau hsmall
    upsilon hupsilon Cstar q measurableQ _ lpNorm_nonneg bridge.2.1 support paperCases
  rw [← bridge.2.2] at result
  exact result

end

end Boltzmann.Molecule.ActualThirtyThreeASharpAmbientGain
