module

public import Boltzmann.Estimates.Section14ThreeClockGaussian
public import Boltzmann.Estimates.Prop1217ActualCThreeMeasurableGain
public import Boltzmann.Estimates.Prop1217ActualOThreeMeasurableGain

/-!
# One actual Three source for the clock bound and near-event gain

The Section 14 mixed terminal word needs its normal clock estimate and
its measurable near-event estimate for one concrete kernel. Each actual
component produces that kernel before the clock test or near-event test.
The original joint law, every-fixed readback, event, threshold, exponent,
and supported amplitude remain those of the actual C/O Three factories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The actual C Three component retains both estimates on its SAME source. -/
theorem section14_actual_C_three_clock_and_event_gain
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (hC : (componentRestrictionData sourceData wellFormed {component}).incidence.IsCMolecule) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                    ∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                      state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ target.incidence.portEdge port ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
                  let selected := event.indicator Q
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                      (((d : ℝ) + 1) * max 0 Cv +
                        if target.incidence.portSide port = .top then 3 else 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  ∀ fixed, Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨one, port, presentations, atAtom, _fixedForm, uniqueFixed,
      sides, bottom_shape, top_shape⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      sourceData wellFormed component schedule shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, atAtom, uniqueFixed, sides,
    bottom_shape, top_shape, ?_⟩
  intro d hd epsilon he
  rcases sides with ⟨side, portRead, fixed_shape⟩ | ⟨side, portRead, fixed_shape⟩
  · letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
    have edgeRead : (presentations atom).topEdgeAtSlot 0 = target.incidence.portEdge port :=
      congrArg target.incidence.portEdge portRead
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau beta G measurableG fixed
      simpa only [Kernel.comap_apply] using
        Section14ThreeClockGaussian.canonical_three_supported_clock_test
          target hpath schedule presentations one bottom_shape top_shape .top
          fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG fixed
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q hQ B hB bound support
      dsimp only
      intro fixed
      have facts := ActualFixedTopCCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_C_composite_event_log
        hd schedule hpath presentations one top_shape fixed_shape (hC atom) target.layers tau
        he hsmall upsilon hupsilon (chart fixed) tstar center Cx Cv centers Q hQ B hB bound support
      dsimp only [atom] at edgeRead
      simpa only [edgeRead, side, ite_true, Kernel.comap_apply, mul_assoc, mul_comm, mul_left_comm] using facts
  · letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
    have edgeRead : (presentations atom).bottomEdgeAtSlot 0 = target.incidence.portEdge port :=
      congrArg target.incidence.portEdge portRead
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau beta G measurableG fixed
      simpa only [Kernel.comap_apply] using
        Section14ThreeClockGaussian.canonical_three_supported_clock_test
          target hpath schedule presentations one bottom_shape top_shape .bottom
          fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG fixed
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q hQ B hB bound support
      dsimp only
      intro fixed
      have facts := ActualCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_composite_event_log
        hd schedule hpath presentations one bottom_shape fixed_shape (hC atom) target.layers tau
        he hsmall upsilon hupsilon (chart fixed) tstar center Cx Cv centers Q hQ B hB bound support
      dsimp only [atom] at edgeRead
      simpa only [ActualCompositeWeakEvent.event, edgeRead, side, reduceCtorEq, ite_false, Kernel.comap_apply, mul_assoc, mul_comm, mul_left_comm] using facts

/-- The actual O Three component retains both estimates on its SAME source. -/
theorem section14_actual_O_three_clock_and_event_gain
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (hO : ∀ atom : (componentRestrictionData sourceData wellFormed {component}).incidence.Atom,
      (componentRestrictionData sourceData wellFormed {component}).incidence.atomKind atom = .O) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ one : target.incidence.atomCount = 1,
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      ∃ (port : target.incidence.Port)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        target.incidence.portAtom port = atom ∧
        (∀ other : target.incidence.Port,
          target.incidence.edgeForm (target.incidence.portEdge other) = .nonemptyEnd .fixed ↔
            other = port) ∧
        ((target.incidence.portSide port = .top ∧
          (presentations atom).topPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).topEdgeAtSlot 0)) ∨
         (target.incidence.portSide port = .bottom ∧
          (presentations atom).bottomPortAtSlot 0 = port ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations atom).bottomEdgeAtSlot 0))) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1) ∧
        (∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1) ∧
        ∀ (d : ℕ), 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
          ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
            (Definition73AllEdgeRealAssociatedVariables d target.incidence),
            IsSFiniteKernel source ∧
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            (∀ (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
              Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
                  (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
                    |Section14SupportedTerminalAmplitude.factor target presentations tau epsilon
                      (beta / 8) state| ∂source fixed) ≤
                  (∫⁻ time : ℝ, G time ∂volume) *
                    Boltzmann.Estimates.collisionLocalizationMass (beta / 8) d) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Measurable Q → ∀ (B : ℝ), 0 ≤ B → (∀ state, |Q state| ≤ B) →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
                    ∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                  let legalPair := fun edge edge' : target.incidence.Edge =>
                    edge ≠ edge' ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} ∧
                      ({edge, edge'} : Finset target.incidence.Edge) ≠
                        {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1}
                  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                        edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
                  let selected := event.indicator Q
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  ∀ fixed, Integrable selected (source fixed) ∧ |output fixed| ≤ gain * B := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath : target.incidence.LinePathWellFormed :=
    (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
  obtain ⟨one, port, presentations, atAtom, _fixedForm, uniqueFixed,
      sides, bottom_shape, top_shape⟩ :=
    ActualSingleFixedComponentPresentation.exists_original_single_fixed_family_and_carriers
      sourceData wellFormed component schedule shape
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  refine ⟨one, port, presentations, atAtom, uniqueFixed, sides,
    bottom_shape, top_shape, ?_⟩
  intro d hd epsilon he
  rcases sides with ⟨_side, _portRead, fixed_shape⟩ | ⟨_side, _portRead, fixed_shape⟩
  · letI := isSFiniteKernel_retainedFixedTopKernel (d := d) schedule hpath presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedTopChart atom presentations fixed_shape d
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau beta G measurableG fixed
      simpa only [Kernel.comap_apply] using
        Section14ThreeClockGaussian.canonical_three_supported_clock_test
          target hpath schedule presentations one bottom_shape top_shape .top
          fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG fixed
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q hQ B hB bound support
      dsimp only
      intro fixed
      have facts := ActualFixedTopOCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_O_composite_event_log
        (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape (hO atom) target.layers tau
        he hsmall upsilon hupsilon (chart fixed) tstar center Cx Cv centers Q hQ B hB bound support
      simpa only [ActualOCompositeWeakEvent.legalPair, Kernel.comap_apply, mul_assoc, mul_comm, mul_left_comm] using facts
  · letI := isSFiniteKernel_retainedFixedBottomKernel (d := d) schedule presentations epsilon
    let chart := ActualSingleFixedNativeChart.fixedBottomChart atom presentations fixed_shape d
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau beta G measurableG fixed
      simpa only [Kernel.comap_apply] using
        Section14ThreeClockGaussian.canonical_three_supported_clock_test
          target hpath schedule presentations one bottom_shape top_shape .bottom
          fixed_shape d (by omega : 0 < d) epsilon he tau beta G measurableG fixed
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q hQ B hB bound support
      dsimp only
      intro fixed
      have facts := ActualOCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_O_composite_event_log
        hd schedule hpath presentations one bottom_shape fixed_shape (hO atom) target.layers tau
        he hsmall upsilon hupsilon (chart fixed) tstar center Cx Cv centers Q hQ B hB bound support
      have externalOrder (edge : target.incidence.Edge) (tail : Prop) :
          (edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
            edge ≠ (presentations atom).topEdgeAtSlot 0 ∧ tail) ↔
          (edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
            edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧ tail) := by tauto
      dsimp only [atom] at externalOrder
      simpa only [ActualOCompositeWeakEvent.event, ActualOCompositeWeakEvent.legalPair,
        externalOrder, Kernel.comap_apply, mul_assoc, mul_comm, mul_left_comm] using facts

end
end Boltzmann.HardSphere
