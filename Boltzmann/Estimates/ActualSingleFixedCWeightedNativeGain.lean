module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Boltzmann.Estimates.ActualWeightedExternalAmbientNormGain
public import Boltzmann.Estimates.ActualFixedTopCWeightedParameterCenterNormGain
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback

/-!
# Actual whole-{3} C components: native weighted external-position gain


Locked Definition8.11(2), printed71, and Proposition9.2(4), equation
(9.20), with the external-parameter convention of (9.14), printed75--78.
The SAME canonical complete component supplies its sole atom, unique
original fixed port, genuine presentation family and actual fixed side.
Those choices precede dimension, epsilon and every analytic parameter.
The actual retained-side kernel is pulled back to ALL original fixed
coordinates before the edge, layer width, center or test is chosen.
Its arbitrary measurable joint ENN identity and EVERY-fiber original
fixed-coordinate readback are proved, not assumed.

The center is any measurable function of the native ALL-fixed tuple.
The global weight reads that tuple from the SAME raw state; it is one
on CLOSED near and epsilon^upsilon elsewhere. Composing this center with
the inverse literal chart gives exactly the retained-side parameter
center. The existing estimates freeze it using actual source-AE readback,
not by restricting ambient AE information to a singular source.

The original incident edge differs from the derived fixed port's edge.
The bottom branch chooses its literal Fin4 index without changing any
edge, kind or side. Its max2 threshold and near +2 exponent are retained;
the top branch retains its max3 threshold and near +3 exponent. The
full real far exponent is unchanged, including negative Cv. There is no
symmetry assertion, common-exponent substitution or new analytic estimate.

The SAME continuous compact Q is cut by inherited strict D. Its OWN
UNWEIGHTED sharp ambient norm, including zero, controls the weighted
output. Source L1 holds at EVERY native tuple, output is measurable, and
the native essential bound follows from that pointwise bound. No B,
source L1, source law, family, fixed carrier, fullness or no-empty premise
is supplied. Unselected components, including isolated empty edges, remain.
No O-case, pair weight, physical Delta identity, arbitrary Borel trace or
full Proposition9.2 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedCWeightedNativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{3} C geometry yields a native joint kernel and the
weighted external gain for arbitrary measurable ALL-fixed parameter centers. -/
theorem exists_actual_joint_kernel_and_weighted_sharp_gain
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
            ∀ (edge : target.incidence.Edge), edge ∈ target.incidence.edgesAtAtom atom →
              edge ≠ target.incidence.portEdge port →
              ∀ (tau : PositiveLayerWidth),
                (let sigma := (HardSphere.collisionSphereMeasure d Set.univ).toReal
                 let c := (Estimates.euclideanBallVolumeConstant d).toReal
                 let normalCoefficient := sigma *
                   (4 * c + (2 : ℝ) ^ (d + 1) *
                     (4 * (1 + 1 / Real.log 2) + (tau.1 : ℝ)))
                 let perpendicularCoefficient := sigma *
                   (4 * c + (2 : ℝ) ^ (2 * d - 1) *
                     (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
                 let fullCoefficient := sigma * c *
                   (4 + (2 : ℝ) ^ d * (8 * (1 + 1 / Real.log 2) + 2 * (tau.1 : ℝ)))
                 let baseCoefficient := 2 * (tau.1 : ℝ) * sigma * c
                 let coefficient := if target.incidence.portSide port = .top then
                     max 3 (max (max normalCoefficient
                       (max perpendicularCoefficient fullCoefficient)) baseCoefficient)
                   else max 2 (max (max fullCoefficient
                     (max normalCoefficient perpendicularCoefficient)) baseCoefficient)
                 epsilon ≤ Real.exp (-coefficient)) →
                ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                  ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                    (center : Definition73FixedPhaseConfiguration d target.incidence → Position d),
                    Measurable center →
                    ∀ (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
                      Continuous Q → HasCompactSupport Q →
                      (∀ state, Q state ≠ 0 →
                        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau →
                        ∀ original : target.incidence.Edge,
                          ‖(state.1 original).1 - centers original‖ ≤ |Real.log epsilon| ^ Cx ∧
                          ‖(state.1 original).2‖ ≤ |Real.log epsilon| ^ Cv) →
                      let rawAmbient :=
                        (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                          (volume : Measure (Definition73RealAtomTimes target.incidence))
                      let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                        state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
                      let W : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ :=
                        fun state => if ‖(state.1 edge).1 -
                            center (definition73RestrictFixedPhase d target.incidence state.1)‖ ≤
                            epsilon ^ (1 - upsilon) then 1 else epsilon ^ upsilon
                      let selected := fun state => W state * sharpQ state
                      let output := fun fixed =>
                        definition73AssociatedEpsilonFactor d target.incidence epsilon *
                          ∫ state, selected state ∂source fixed
                      let P := max
                        (((d : ℝ) + 1) * max 0 Cv +
                          if target.incidence.portSide port = .top then 3 else 2)
                        (((d : ℝ) + 1) * Cv + 1)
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
      chart chart.measurable, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedTop_test
        atom presentations fixed_shape schedule hpath (by omega : 0 < d) he hT
    · intro fixed
      exact ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    · intro edge incident notPort tau hsmall upsilon hupsilon Cx Cv centers
        center measurableCenter Q continuousQ compactQ support
      have notTop : edge ≠ (presentations atom).topEdgeAtSlot 0 := by
        simpa only [edgeRead] using notPort
      have reader (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          chart.symm (fixedTopReader state) =
            definition73RestrictFixedPhase d target.incidence state.1 :=
        ActualSingleFixedNativeReadback.topChart_symm_reader atom presentations fixed_shape state
      have facts := ActualFixedTopCWeightedParameterCenterNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one top_shape fixed_shape (hC atom) edge incident notTop
        target.layers tau he (by simpa only [side, ite_true] using hsmall)
        upsilon hupsilon Cx Cv centers (center ∘ chart.symm)
        (measurableCenter.comp chart.symm.measurable) Q continuousQ compactQ support
      simp only [Function.comp_def, reader] at facts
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
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro fixed
      exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    · intro edge incident notPort tau hsmall upsilon hupsilon Cx Cv centers
        center measurableCenter Q continuousQ compactQ support
      obtain ⟨i, indexRead⟩ : ∃ i : Fin 4,
          Fin.append (presentations atom).bottomEdgeAtSlot
            (presentations atom).topEdgeAtSlot i = edge := by
        rcases OriginalWeakVelocityEvent.incident_eq_one_of_four
          (presentations atom) edge incident with first | second | third | fourth
        · exact ⟨0, first.symm⟩
        · exact ⟨1, second.symm⟩
        · exact ⟨2, third.symm⟩
        · exact ⟨3, fourth.symm⟩
      have notZero : i ≠ 0 := by
        intro equal
        subst i
        exact notPort (indexRead.symm.trans edgeRead)
      have legal : target.incidence.atomKind atom = .O → i ≠ 2 := by
        intro kind
        have impossible := (hC atom).symm.trans kind
        cases impossible
      have reader (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          chart.symm (fixedBottomReader state) =
            definition73RestrictFixedPhase d target.incidence state.1 :=
        ActualSingleFixedNativeReadback.bottomChart_symm_reader atom presentations fixed_shape state
      have facts := ActualWeightedExternalAmbientNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one bottom_shape fixed_shape i notZero legal
        target.layers tau he (by simpa only [side, reduceCtorEq, ite_false] using hsmall)
        upsilon hupsilon Cx Cv centers (center ∘ chart.symm)
        (measurableCenter.comp chart.symm.measurable) Q continuousQ compactQ support
      dsimp only [atom] at indexRead
      simp only [Function.comp_def, reader, indexRead] at facts
      refine ⟨facts.1, ?_, ?_, ?_⟩
      · simpa only [Function.comp_def, Kernel.comap_apply] using
          facts.2.1.comp chart.measurable
      · intro fixed
        simpa only [side, reduceCtorEq, ite_false, Kernel.comap_apply] using
          facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, side, reduceCtorEq, ite_false, Kernel.comap_apply] using
            (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [Function.comp_def, Kernel.comap_apply] using
            facts.2.1.comp chart.measurable)

end

end Boltzmann.Molecule.ActualSingleFixedCWeightedNativeGain
