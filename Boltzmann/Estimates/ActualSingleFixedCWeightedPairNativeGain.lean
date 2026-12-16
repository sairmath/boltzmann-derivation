module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Boltzmann.Estimates.ActualWeightedPositionPairAmbientNormGain
public import Boltzmann.Estimates.ActualFixedTopCWeightedPositionPairNormGain
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback

/-!
# Actual whole-{3} C components: native original position-pair weight


Locked Definition8.11(2), printed71, and Proposition9.2(4), equation
(9.20), with the distinct-pair condition in (9.14), printed75--78.
The SAME canonical complete component derives its sole atom, unique
original fixed port, genuine family and actual fixed side. These witnesses
precede all analytic parameters. The actual retained-side kernel is
pulled back to ALL original fixed coordinates, with its arbitrary
measurable joint ENN law and EVERY-fiber native fixed-reader equality,
before either edge, the layer width or the test is chosen.

The weight uses two DISTINCT original incident edges, not supplied
Fin4 indices. Its value is one on the CLOSED position-near set and
epsilon^upsilon outside. The top theorem uses the literal pair directly.
The bottom branch derives both slot indices from the genuine presentation
and proves them distinct from the original edge inequality. Only its
conditional O exclusions are vacuous by the genuine C-kind hypothesis.

Both actual sides keep their own exact estimates: top max6 and near +3,
bottom max2 and near +2, with the complete real far exponent unchanged.
No common-exponent loss, source symmetry, changed label or new analytic
estimate is introduced. The original test has no near-support premise.

The SAME continuous compact Q is cut by inherited strict D, and its OWN
UNWEIGHTED sharp ambient norm controls the weighted output, including norm
zero. Existing providers derive EVERY-fiber source L1 before their signed
integral split. Measurability transports through the native chart, and
the every-fixed bound gives the native essential bound directly.
Original phase boxes, real support exponents, signed clocks and epsilon
normalization remain unchanged. No B, L1, source law, family, carrier,
fullness or no-empty premise is supplied; other components, including
isolated empty edges, remain. This is not an O-case, external-center
weight, arbitrary Borel trace, physical Delta/profile identity or full
Proposition9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedCWeightedPairNativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{3} C geometry yields a native joint kernel and the
weighted gain for each DISTINCT original incident position pair. -/
theorem exists_actual_joint_kernel_and_weighted_pair_sharp_gain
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
            ∀ (edge edge' : target.incidence.Edge),
              edge ∈ target.incidence.edgesAtAtom atom →
              edge' ∈ target.incidence.edgesAtAtom atom → edge ≠ edge' →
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
                     max 6 (max (max normalCoefficient
                       (max perpendicularCoefficient fullCoefficient)) baseCoefficient)
                   else max 2 (max (max fullCoefficient
                     (max normalCoefficient perpendicularCoefficient)) baseCoefficient)
                 epsilon ≤ Real.exp (-coefficient)) →
                ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / 2 →
                  ∀ (Cx Cv : ℝ) (centers : target.incidence.Edge → Position d)
                    (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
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
                        fun state => if ‖(state.1 edge).1 - (state.1 edge').1‖ ≤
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
  rcases sides with ⟨side, _portRead, fixed_shape⟩ | ⟨side, _portRead, fixed_shape⟩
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
    · intro edge edge' firstIncident secondIncident different tau hsmall upsilon hupsilon
        Cx Cv centers Q continuousQ compactQ support
      have facts := ActualFixedTopCWeightedPositionPairNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one top_shape fixed_shape (hC atom)
        edge edge' firstIncident secondIncident different
        target.layers tau he (by simpa only [side, ite_true] using hsmall)
        upsilon hupsilon Cx Cv centers Q continuousQ compactQ support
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
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro fixed
      exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    · intro edge edge' firstIncident secondIncident different tau hsmall upsilon hupsilon
        Cx Cv centers Q continuousQ compactQ support
      have indexed (original : target.incidence.Edge)
          (member : original ∈ target.incidence.edgesAtAtom atom) :
          ∃ i : Fin 4, Fin.append (presentations atom).bottomEdgeAtSlot
            (presentations atom).topEdgeAtSlot i = original := by
        rcases OriginalWeakVelocityEvent.incident_eq_one_of_four
          (presentations atom) original member with first | second | third | fourth
        · exact ⟨0, first.symm⟩
        · exact ⟨1, second.symm⟩
        · exact ⟨2, third.symm⟩
        · exact ⟨3, fourth.symm⟩
      obtain ⟨i, firstRead⟩ := indexed edge firstIncident
      obtain ⟨j, secondRead⟩ := indexed edge' secondIncident
      have differentIndices : i ≠ j := by
        intro equal
        subst j
        exact different (firstRead.symm.trans secondRead)
      have legal : target.incidence.atomKind atom = .O →
          ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧
          ({i, j} : Finset (Fin 4)) ≠ {1, 3} := by
        intro kind
        have impossible := (hC atom).symm.trans kind
        cases impossible
      have facts := ActualWeightedPositionPairAmbientNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one bottom_shape fixed_shape i j differentIndices legal
        target.layers tau he (by simpa only [side, reduceCtorEq, ite_false] using hsmall)
        upsilon hupsilon Cx Cv centers Q continuousQ compactQ support
      dsimp only [atom] at firstRead secondRead
      simp only [firstRead, secondRead] at facts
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

end Boltzmann.Molecule.ActualSingleFixedCWeightedPairNativeGain
