module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Estimates.ActualFixedTopOCompositeFiberParameterNormGain
public import Boltzmann.Estimates.ActualOCompositeWeakEventGain
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback

/-!
# Actual whole-{3} O components with native fixed-dependent parameters


Locked Proposition9.2(1), (9.14)--(9.15), complete printed75--78,
permits external parameters to depend on the original fixed coordinates.
The actual whole-{3} component derives its atom, fixed port, genuine
presentation family and original side before the analytic parameters.
Its explicit retained-side kernel is pulled back to ALL original fixed
coordinates before tau, the parameter functions or Q are chosen. The
arbitrary measurable joint ENN law and EVERY-fixed source readback are
conclusions, not additional source hypotheses.

Both time and position centers are ARBITRARY functions of ALL fixed
coordinates; neither is assumed measurable. The original support inside
strict D satisfies the literal four-alternative O event at that reader.
Both unordered serial pairs are excluded for velocity and position, and
the external-position alternative excludes TOP0 AND BOTTOM0.

The final integrand is the SAME unselected sharpQ = D.indicator Q.
The top branch uses the existing sharp fiber-parameter theorem. In the
bottom branch each source fiber freezes both parameters, and the
measurable constant-parameter cutoff equals sharpQ SOURCE-almost
everywhere. The measurable-test composite bound applies to sharpQ using
its own proved every-point ambient norm bound. No continuity of sharpQ,
global support of the base Q in D, source finiteness or supplied L1 is
assumed. In particular, the globally-supported continuous-bottom theorem
is not applied to the discontinuous sharp test.

Both actual sources retain max10, the full real exponent maximum with
near +2 and the existing final +1, all phase boxes, signed clocks, free
upsilon and original epsilon normalization. Every-fixed L1, measurable
output and the native essential bound use the SAME unweighted sharp
ambient norm, including zero. No ambient-AE restriction to a singular
source, physical Delta, arbitrary Borel trace, profile convergence or
full Proposition9.2/Section6 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedOParameterCompositeNativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- The actual whole-{3} O component has an explicit native joint kernel
and the supported sharp gain for arbitrary original fixed-dependent centers. -/
theorem exists_actual_joint_kernel_and_parameter_composite_sharp_gain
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
            (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
                Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
              Measurable T →
                (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                  ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                  ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                    ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
            (∀ fixed, ∀ᵐ state ∂source fixed,
              definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : Definition73FixedPhaseConfiguration d target.incidence → ℝ)
                  (center : Definition73FixedPhaseConfiguration d target.incidence → Position d)
                  (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Continuous Q → HasCompactSupport Q →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                    (∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
                    (let legalPair := fun edge edge' : target.incidence.Edge =>
                       edge ≠ edge' ∧
                         ({edge, edge'} : Finset target.incidence.Edge) ≠
                           {(presentations atom).bottomEdgeAtSlot 0,
                             (presentations atom).topEdgeAtSlot 0} ∧
                         ({edge, edge'} : Finset target.incidence.Edge) ≠
                           {(presentations atom).bottomEdgeAtSlot 1,
                             (presentations atom).topEdgeAtSlot 1}
                     |state.2 atom - tstar (definition73RestrictFixedPhase d target.incidence state.1)| ≤
                         epsilon ^ upsilon ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).2 - (state.1 edge').2‖ ≤ epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
                        edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
                        ‖(state.1 edge).1 -
                          center (definition73RestrictFixedPhase d target.incidence state.1)‖ ≤
                            epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ legalPair edge edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)))) →
                  let rawAmbient :=
                    (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                      (volume : Measure (Definition73RealAtomTimes target.incidence))
                  let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, sharpQ state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
                    (∀ fixed, Integrable sharpQ (source fixed) ∧
                      |output fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
                    eLpNorm output ∞
                        (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
                      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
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
  · let chart := ActualSingleFixedNativeChart.fixedTopChart
      atom presentations fixed_shape d
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · intro fixed
      exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers
        Q continuousQ compactQ support
      have reader (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          chart.symm (fixedTopReader state) =
            definition73RestrictFixedPhase d target.incidence state.1 :=
        ActualSingleFixedNativeReadback.topChart_symm_reader atom presentations fixed_shape state
      have facts := ActualFixedTopOCompositeFiberParameterNormGain.measurable_output_and_ambient_norm_gain
        (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape (hO atom)
        target.layers tau he hsmall upsilon hupsilon (tstar ∘ chart.symm) (center ∘ chart.symm)
        Cx Cv centers Q continuousQ compactQ (by
          intro state nonzero timeMember
          simpa only [Function.comp_def, reader, ActualOCompositeWeakEvent.legalPair] using
            support state nonzero timeMember)
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [Function.comp_def, Kernel.comap_apply] using
          facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [Kernel.comap_apply] using facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, Kernel.comap_apply] using
            (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [Function.comp_def, Kernel.comap_apply] using
            facts.2.1.comp chart.measurable)
  · let chart := ActualSingleFixedNativeChart.fixedBottomChart
      atom presentations fixed_shape d
    let source := (retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable
    refine ⟨source, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro fixed
      exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers
        Q continuousQ compactQ support
      let rawAmbient :=
        (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
          (volume : Measure (Definition73RealAtomTimes target.incidence))
      let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
      let sharpQ := timeEvent.indicator Q
      let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
        ∫ state, sharpQ state ∂source fixed
      let P := max (((d : ℝ) + 1) * Cv + 1)
        (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
      let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
      let B := lpNorm sharpQ ∞ rawAmbient
      have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
        d target.incidence target.layers tau Q continuousQ compactQ
      have measurableTime : MeasurableSet timeEvent :=
        (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
      have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator measurableTime
      have measurableOutput : Measurable output :=
        measurable_const.mul measurableSharp.stronglyMeasurable.integral_kernel.measurable
      have sharpSupport (state) (nonzero : sharpQ state ≠ 0) :
          state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
          (∀ edge : target.incidence.Edge,
            ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
            ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) := by
        have member : state ∈ timeEvent := by
          by_contra outside
          exact nonzero (Set.indicator_of_notMem outside Q)
        have original : Q state ≠ 0 := by
          simpa only [sharpQ, Set.indicator_of_mem member] using nonzero
        exact ⟨member, (support state original member).1⟩
      have externalOrder (edge : target.incidence.Edge) (tail : Prop) :
          (edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
            edge ≠ (presentations atom).topEdgeAtSlot 0 ∧ tail) ↔
          (edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
            edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧ tail) := by
        tauto
      have pointwise (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
          Integrable sharpQ (source fixed) ∧ |output fixed| ≤ gain * B := by
        let event := ActualOCompositeWeakEvent.event (d := d) (presentations atom)
          (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) (tstar fixed) (center fixed)
        have equalOnSource : event.indicator sharpQ =ᵐ[source fixed] sharpQ := by
          filter_upwards [ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
            atom presentations fixed_shape schedule hpath epsilon fixed] with state readback
          by_cases nonzero : sharpQ state ≠ 0
          · have timeMember : state ∈ timeEvent := (sharpSupport state nonzero).1
            have original : Q state ≠ 0 := by
              simpa only [sharpQ, Set.indicator_of_mem timeMember] using nonzero
            have allowed := (support state original timeMember).2
            rw [readback] at allowed
            have member : state ∈ event := by
              simpa only [event, ActualOCompositeWeakEvent.event, Set.mem_ofPred_eq,
                ActualOCompositeWeakEvent.legalPair, externalOrder] using allowed
            exact Set.indicator_of_mem member sharpQ
          · have zero : sharpQ state = 0 := not_ne_iff.mp nonzero
            by_cases member : state ∈ event
            · exact Set.indicator_of_mem member sharpQ
            · rw [Set.indicator_of_notMem member sharpQ, zero]
        have estimate :=
          ActualOCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_O_composite_event_log
            hd schedule hpath presentations one bottom_shape fixed_shape (hO atom)
            target.layers tau he hsmall upsilon hupsilon (chart fixed)
            (tstar fixed) (center fixed) Cx Cv centers sharpQ measurableSharp
            B lpNorm_nonneg ambientFacts.2 sharpSupport
        change Integrable (event.indicator sharpQ) (source fixed) ∧
          |definition73AssociatedEpsilonFactor d target.incidence epsilon *
            ∫ state, event.indicator sharpQ state ∂source fixed| ≤
            epsilon ^ upsilon * B * |Real.log epsilon| ^ (P + 1) at estimate
        refine ⟨estimate.1.congr equalOnSource, ?_⟩
        have integralBound := estimate.2
        rw [integral_congr_ae equalOnSource] at integralBound
        exact integralBound.trans_eq (by dsimp only [gain]; ring)
      refine ⟨ambientFacts.1, measurableOutput, pointwise, ?_⟩
      have bounded : eLpNorm output ∞
          (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
            ENNReal.ofReal (gain * B) := by
        rw [eLpNorm_exponent_top measurableOutput.aestronglyMeasurable]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs] using (pointwise fixed).2
      have scalar : ENNReal.ofReal (gain * B) =
          ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
        rw [mul_comm gain B, ENNReal.ofReal_mul lpNorm_nonneg]
        rw [ofReal_lpNorm ambientFacts.1, mul_comm]
      exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualSingleFixedOParameterCompositeNativeGain
