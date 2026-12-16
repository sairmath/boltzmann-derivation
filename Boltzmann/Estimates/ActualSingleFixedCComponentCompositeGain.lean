module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.ActualSingleFixedNativeChart
public import Boltzmann.Estimates.ActualCompositeSharpAmbientNormGain
public import Boltzmann.Estimates.ActualFixedTopCCompositeSharpAmbientNormGain

/-!
# Actual whole-{3} C components: original composite-event gain


Locked Definition8.11(2), printed71, and Proposition9.2(1), equations
(9.14)--(9.15), complete printed75--78. The SAME canonical complete
component derives its sole atom, unique original fixed port, genuine
presentation family, actual fixed side and both exhaustive end carriers.
These choices precede every analytic parameter. Only the genuine C-kind
condition is retained from this paper case; no port or side is supplied.

The actual retained-side kernel is pulled back through the scalar-one
ALL-fixed chart before tau, the event parameters or Q are chosen. Its
arbitrary measurable ALL-fixed/raw-state ENN joint identity is part of
the result, with all original labels and signed clocks unchanged.

The four-event formula is literal on the original carrier. Its external
position alternative excludes the derived original fixed port's edge,
not a relabelled bottom edge. The full real exponent keeps the existing
top +3 and bottom +2 position losses separately through the actual port
side; there is no silent identification or exponent domination. Both
branches use the SAME existing dimension/tau max11 threshold.

The continuous compact original Q is cut by inherited strict D. The
UNSELECTED sharp test's own ambient norm controls the selected output,
including norm zero. Source L1 at every native ALL-fixed tuple and output
measurability follow from the existing actual-side estimate. The every-fixed
pointwise estimate gives the native essential bound. Original phase boxes
are required only where Q is nonzero inside D. No numerical B, source L1,
source identity, no-empty, fullness, supplied family or carrier premise
is used. Unselected components, including isolated empty edges, remain.
This is not an O-case, arbitrary Borel trace, physical Delta identity,
fixed-fiber profile convergence or full Proposition9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedCComponentCompositeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{3} C data derives the fixed side and an actual native
joint kernel, then the literal four-event gain with that side's exact exponent. -/
theorem exists_actual_joint_kernel_and_composite_sharp_gain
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
            ∀ (tau : PositiveLayerWidth),
              epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau) →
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
                  let event : Set (Definition73AllEdgeRealAssociatedVariables d target.incidence) :=
                    {state | |state.2 atom - tstar| ≤ epsilon ^ upsilon ∨
                      state ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
                      (∃ edge : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge ≠ target.incidence.portEdge port ∧
                        ‖(state.1 edge).1 - center‖ ≤ epsilon ^ (1 - upsilon)) ∨
                      (∃ edge edge' : target.incidence.Edge, edge ∈ target.incidence.edgesAtAtom atom ∧
                        edge' ∈ target.incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
                        ‖(state.1 edge).1 - (state.1 edge').1‖ ≤ epsilon ^ (1 - upsilon))}
                  let selected := event.indicator sharpQ
                  let output := fun fixed =>
                    definition73AssociatedEpsilonFactor d target.incidence epsilon *
                      ∫ state, selected state ∂source fixed
                  let P := max (((d : ℝ) + 1) * Cv + 1)
                    (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
                      (((d : ℝ) + 1) * max 0 Cv +
                        if target.incidence.portSide port = .top then 3 else 2))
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
  rcases sides with ⟨side, portRead, fixed_shape⟩ | ⟨side, portRead, fixed_shape⟩
  · let chart := ActualSingleFixedNativeChart.fixedTopChart
      atom presentations fixed_shape d
    have edgeRead : (presentations atom).topEdgeAtSlot 0 = target.incidence.portEdge port :=
      congrArg target.incidence.portEdge portRead
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      have facts := ActualFixedTopCCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one top_shape fixed_shape (hC atom) target.layers tau
        he hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      dsimp only [atom] at edgeRead
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [edgeRead, Function.comp_def, Kernel.comap_apply] using
          facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [edgeRead, side, ite_true, Kernel.comap_apply] using
          facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, edgeRead, side, ite_true, Kernel.comap_apply] using
            (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [edgeRead, Function.comp_def, Kernel.comap_apply] using
            facts.2.1.comp chart.measurable)
  · let chart := ActualSingleFixedNativeChart.fixedBottomChart
      atom presentations fixed_shape d
    have edgeRead : (presentations atom).bottomEdgeAtSlot 0 = target.incidence.portEdge port :=
      congrArg target.incidence.portEdge portRead
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro tau hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      have facts := ActualCompositeSharpAmbientNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one bottom_shape fixed_shape (hC atom) target.layers tau
        he hsmall upsilon hupsilon tstar center Cx Cv centers Q continuousQ compactQ support
      dsimp only [atom] at edgeRead
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [ActualCompositeWeakEvent.event, edgeRead, Function.comp_def,
          Kernel.comap_apply] using facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [ActualCompositeWeakEvent.event, edgeRead, side, reduceCtorEq, ite_false,
          Kernel.comap_apply] using facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, ActualCompositeWeakEvent.event, edgeRead, side,
            reduceCtorEq, ite_false, Kernel.comap_apply] using (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [ActualCompositeWeakEvent.event, edgeRead, Function.comp_def,
            Kernel.comap_apply] using facts.2.1.comp chart.measurable)

end

end Boltzmann.Molecule.ActualSingleFixedCComponentCompositeGain
