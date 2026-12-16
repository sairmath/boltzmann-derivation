module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.ActualSingleFixedNativeChart
public import Boltzmann.Estimates.ActualOCompositeSharpAmbientNormGain
public import Boltzmann.Estimates.ActualFixedTopOCompositeSharpAmbientNormGain

/-!
# Actual whole-{3} O components: legal composite-event gain


Locked Definition8.11(2), printed71, and Proposition9.2(1), equations
(9.14)--(9.15), complete printed75--78. The canonical complete component
derives its sole atom, unique original fixed port, genuine family, actual
side and exhaustive end carriers before analytic parameters. The O-kind
hypothesis is stated literally on every original target atom; no new
classification predicate or supplied family/carrier premise is introduced.

The actual retained-side kernel is pulled back by the scalar-one
ALL-fixed chart before tau, event parameters and Q. The result retains
its arbitrary measurable ALL-fixed/raw-state ENN joint identity. No
top/bottom source symmetry is assumed. The common endpoint uses d >= 2,
as required by the existing bottom producer; no stronger dimension bound
is imposed. Epsilon remains positive as in the top joint law.

The visible original event keeps both unordered O serial-pair exclusions
for velocity AND position, and excludes TOP0 AND BOTTOM0 externally.
One of those original slot0 edges is the derived fixed port, as witnessed
explicitly. The two source providers use opposite orders of the external
conjuncts; their event equality follows only from conjunction commutation,
not collision identities or an ambient-almost-everywhere argument.

Both branches retain the SAME O max10 threshold and complete real
exponent, including negative Cv. The inherited strict-D cut of the SAME
continuous compact original Q supplies its own UNSELECTED ambient norm.
Every-fixed selected-source L1, measurable output and native ALL-fixed
essential control are derived, including norm zero. Phase boxes are
required only where Q is nonzero inside D. No B, L1, source-law, no-empty,
fullness or fixed-port premise is assumed. Other source components,
including isolated empty edges, are untouched. This is not a C/O closure,
arbitrary Borel trace, physical Delta or fixed-fiber profile theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedOComponentCompositeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{3} O data supplies an actual ALL-fixed joint kernel and
the legal four-event gain, retaining both original serial exclusions. -/
theorem exists_actual_joint_kernel_and_composite_sharp_gain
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
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualOCompositeWeakEventGain.thresholdCoefficient d tau) →
              ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                ∀ (tstar : ℝ) (center : Position d) (Cx Cv : ℝ)
                  (centers : target.incidence.Edge → Position d)
                  (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                  Continuous Q → HasCompactSupport Q →
                  (∀ state, Q state ≠ 0 →
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                    ∀ edge : target.incidence.Edge,
                      ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
                      ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) →
                  let rawAmbient :=
                    (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                      (volume : Measure (Definition73RealAtomTimes target.incidence))
                  let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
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
                  let selected := event.indicator sharpQ
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max 1 (((d : ℝ) + 1) * max 0 Cv + 2))
                  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)
                  MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
                    (∀ fixed, Integrable selected (source fixed) ∧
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
      chart chart.measurable, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      have facts := ActualFixedTopOCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
        (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape (hO atom) target.layers tau
        he hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [ActualOCompositeWeakEvent.legalPair, Function.comp_def, Kernel.comap_apply]
          using facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [ActualOCompositeWeakEvent.legalPair, Kernel.comap_apply] using
          facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, ActualOCompositeWeakEvent.legalPair, Kernel.comap_apply]
            using (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [ActualOCompositeWeakEvent.legalPair, Function.comp_def, Kernel.comap_apply]
            using facts.2.1.comp chart.measurable)
  · let chart := ActualSingleFixedNativeChart.fixedBottomChart
      atom presentations fixed_shape d
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      have facts := ActualOCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one bottom_shape fixed_shape (hO atom) target.layers tau
        he hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      have externalOrder (edge : target.incidence.Edge) (tail : Prop) :
          (edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧
            edge ≠ (presentations atom).topEdgeAtSlot 0 ∧ tail) ↔
          (edge ≠ (presentations atom).topEdgeAtSlot 0 ∧
            edge ≠ (presentations atom).bottomEdgeAtSlot 0 ∧ tail) := by
        tauto
      dsimp only [atom] at externalOrder
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [ActualOCompositeWeakEvent.event, ActualOCompositeWeakEvent.legalPair,
          externalOrder, Function.comp_def, Kernel.comap_apply] using facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [ActualOCompositeWeakEvent.event, ActualOCompositeWeakEvent.legalPair,
          externalOrder, Kernel.comap_apply] using facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, ActualOCompositeWeakEvent.event,
            ActualOCompositeWeakEvent.legalPair, externalOrder, Kernel.comap_apply] using
              (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [ActualOCompositeWeakEvent.event, ActualOCompositeWeakEvent.legalPair,
            externalOrder, Function.comp_def, Kernel.comap_apply] using facts.2.1.comp chart.measurable)

end

end Boltzmann.Molecule.ActualSingleFixedOComponentCompositeGain
