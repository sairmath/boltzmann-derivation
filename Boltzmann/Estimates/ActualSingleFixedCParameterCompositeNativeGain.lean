module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.ActualSingleFixedNativeChart
public import Boltzmann.Estimates.ActualCompositeWeakEventGain
public import Boltzmann.Estimates.ActualFixedTopCCompositeFiberParameterNormGain
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback

/-!
# Actual whole-{3} C gain with arbitrary native fixed parameters


Locked Definition8.11(2), printed71, and Proposition9.2(1), equations
(9.14)--(9.15), complete printed75--78. Genuine canonical component data
derives the sole atom, unique original fixed port, presentation family,
actual fixed side and both exhaustive end carriers BEFORE all analytic
parameters. The original retained-side kernel is pulled back through its
scalar-one ALL-fixed chart before tau, external parameters or Q. Both its
arbitrary measurable joint test law and EVERY-fixed source readback are
proved, not supplied.

The two external parameters are ARBITRARY functions of the literal
ALL-fixed tuple. No measurability is required: the final output integrates
only the SAME globally measurable sharpQ, not a parameterized event.
Support inside strict D satisfies the literal original four-alternative
event, with the external-position branch excluding the derived fixed
port edge. Original labels, signed clocks and inherited layers remain.

The top branch uses its established source-AE parameter-freezing theorem.
For the bottom branch, the measurable-test composite estimate is applied
directly to sharpQ with its OWN every-point ambient norm bound. Native
source readback freezes both parameters on each fiber; the constant-event
cutoff equals sharpQ SOURCE-almost everywhere. L1 and the integral bound
then transfer. The uncut continuous compact Q need not vanish outside D.

Both branches retain max11 and the full REAL exponent maximum, with the
top +3 and bottom +2 position losses distinguished by the derived side.
Every-fixed L1 and pointwise bounds imply the native essential bound,
including norm zero. No numerical B, source law, L1, finite source mass,
ambient-AE trace, supplied family/side/carrier or global-D premise is
added. Isolated empty components outside the selected component remain.
This is not an O assertion, arbitrary Borel trace, physical Delta identity
or full Proposition9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedCParameterCompositeNativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Actual whole-{3} C data yields the native joint kernel and the SAME
sharp-test gain for arbitrary original fixed-reader time/position parameters. -/
theorem exists_actual_joint_kernel_and_parameter_composite_sharp_gain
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
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : Definition73FixedPhaseConfiguration d target.incidence → ℝ)
                  (center : Definition73FixedPhaseConfiguration d target.incidence → Position d)
                  (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Continuous Q → HasCompactSupport Q →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                    (∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) ∧
                    (|state.2 atom -
                        tstar (definition73RestrictFixedPhase d target.incidence state.1)| ≤
                          epsilon ^ upsilon ∨
                      state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ target.incidence.portEdge port ∧
                        ‖(state.1 edge).1 -
                          center (definition73RestrictFixedPhase d target.incidence state.1)‖ ≤
                            epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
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
                    (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                      (((d : ℝ) + 1) * max 0 Cv +
                        if target.incidence.portSide port = .top then 3 else 2))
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
  rcases sides with ⟨side, portRead, fixed_shape⟩ | ⟨side, portRead, fixed_shape⟩
  · let chart := ActualSingleFixedNativeChart.fixedTopChart
      atom presentations fixed_shape d
    have edgeRead : (presentations atom).topEdgeAtSlot 0 = target.incidence.portEdge port :=
      congrArg target.incidence.portEdge portRead
    have reader (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
        chart.symm (fixedTopReader state) =
          definition73RestrictFixedPhase d target.incidence state.1 :=
      ActualSingleFixedNativeReadback.topChart_symm_reader atom presentations fixed_shape state
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      dsimp only [atom] at edgeRead
      have facts :=
        ActualFixedTopCCompositeFiberParameterNormGain.measurable_output_and_ambient_norm_gain
          hd schedule hpath presentations one top_shape fixed_shape (hC atom) target.layers tau
          he hsmall upsilon hupsilon (tstar ∘ chart.symm) (center ∘ chart.symm)
          Cx Cv centers Q continuousQ compactQ (by
            intro state nonzero member
            simpa only [Function.comp_def, reader, edgeRead] using support state nonzero member)
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [Function.comp_def, Kernel.comap_apply] using
          facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [side, ite_true, Kernel.comap_apply] using facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, side, ite_true, Kernel.comap_apply] using
            (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [Function.comp_def, Kernel.comap_apply] using
            facts.2.1.comp chart.measurable)
  · let chart := ActualSingleFixedNativeChart.fixedBottomChart
      atom presentations fixed_shape d
    have edgeRead : (presentations atom).bottomEdgeAtSlot 0 = target.incidence.portEdge port :=
      congrArg target.incidence.portEdge portRead
    let source := (retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable
    have nativeReadback (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
        ∀ᵐ state ∂source fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed :=
      ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    refine ⟨source, ?_, nativeReadback, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      simp only [side, reduceCtorEq, ite_false]
      let rawAmbient :=
        (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
          (volume : Measure (Definition73RealAtomTimes target.incidence))
      let timeEvent := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
      let sharpQ := timeEvent.indicator Q
      let output := fun fixed => definition73AssociatedEpsilonFactor d target.incidence epsilon *
        ∫ state, sharpQ state ∂source fixed
      let P := max (((d : ℝ) + 1) * Cv + 1)
        (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
          (((d : ℝ) + 1) * max 0 Cv + 2))
      let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
      let B := lpNorm sharpQ ∞ rawAmbient
      change MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
        (∀ fixed, Integrable sharpQ (source fixed) ∧ |output fixed| ≤ gain * B) ∧
        eLpNorm output ∞
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
          ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient
      have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
        d target.incidence target.layers tau Q continuousQ compactQ
      have nonnegativeB : 0 ≤ B := lpNorm_nonneg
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
      dsimp only [atom] at edgeRead
      have pointwise (fixed : Definition73FixedPhaseConfiguration d target.incidence) :
          Integrable sharpQ (source fixed) ∧ |output fixed| ≤ gain * B := by
        let event := ActualCompositeWeakEvent.event (presentations atom)
          (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) (tstar fixed) (center fixed)
        have equalOnSource : event.indicator sharpQ =ᵐ[source fixed] sharpQ := by
          filter_upwards [nativeReadback fixed] with state readback
          by_cases nonzero : sharpQ state ≠ 0
          · have timeMember : state ∈ timeEvent := (sharpSupport state nonzero).1
            have original : Q state ≠ 0 := by
              simpa only [sharpQ, Set.indicator_of_mem timeMember] using nonzero
            have allowed := (support state original timeMember).2
            rw [readback] at allowed
            have member : state ∈ event := by
              simpa only [event, ActualCompositeWeakEvent.event, Set.mem_ofPred_eq,
                atom, edgeRead] using allowed
            exact Set.indicator_of_mem member sharpQ
          · have zero : sharpQ state = 0 := not_ne_iff.mp nonzero
            by_cases member : state ∈ event
            · exact Set.indicator_of_mem member sharpQ
            · rw [Set.indicator_of_notMem member sharpQ, zero]
        have estimate :=
          ActualCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_composite_event_log
            hd schedule hpath presentations one bottom_shape fixed_shape (hC atom) target.layers tau
            he hsmall upsilon hupsilon (chart fixed) (tstar fixed) (center fixed)
            Cx Cv centers sharpQ measurableSharp B nonnegativeB ambientFacts.2 sharpSupport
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
        rw [mul_comm gain B, ENNReal.ofReal_mul nonnegativeB]
        change ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) * ENNReal.ofReal gain = _
        rw [ofReal_lpNorm ambientFacts.1, mul_comm]
      exact bounded.trans_eq scalar

end

end Boltzmann.Molecule.ActualSingleFixedCParameterCompositeNativeGain
