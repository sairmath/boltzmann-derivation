module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Boltzmann.Estimates.ActualWeightedPositionPairAmbientNormGain
public import Boltzmann.Estimates.ActualFixedTopOWeightedPositionPairNormGain
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback

/-!
# Actual whole-{3} O components: native original legal pair weight


Locked Definition8.11(2), printed71, and Proposition9.2(4), equation
(9.20), with BOTH unordered O serial exclusions of (9.14), printed75--78.
The SAME canonical complete component derives its sole atom, unique
original fixed port, genuine family and actual side before all analytic
parameters. The actual retained-side kernel is pulled back to ALL
original fixed coordinates, with its arbitrary measurable joint ENN
identity and EVERY-fiber native fixed-reader equality, before the pair,
layer width or test is chosen.

The public pair consists of two DISTINCT original incident edges.
Both unordered serial pairs bottom0/top0 and bottom1/top1 are explicitly
excluded on those original labels. The top provider consumes this literal
legal pair. The bottom proof derives both Fin4 indices; original edge
distinctness gives index distinctness. Applying the literal slot map to
an alleged forbidden indexed pair equality contradicts the corresponding
original exclusion. No slot-map injectivity, supplied indices or
relabelled condition is needed.

The original weight is one on CLOSED near and epsilon^upsilon elsewhere.
The exact tighter top max2(full, base) threshold and the existing general
bottom max2(max(full, max(normal, perpendicular)), base) threshold remain.
Both sides keep their common near +2 and full real far exponents, including
negative Cv. The common d at least two range is that of the bottom provider.
No source symmetry, common-threshold replacement or new estimate is used.

The SAME continuous compact Q is cut by inherited strict D. Its OWN
UNWEIGHTED sharp ambient norm controls the weighted output, including norm
zero, without any near-support premise on Q. Actual every-fiber L1 and
output measurability are derived from the providers; the pointwise bound
gives the native essential bound directly. Original phase boxes, clocks
and epsilon normalization are unchanged. No family, carrier, fullness,
no-empty, B, L1 or source-law premise is supplied. Other components,
including isolated empty edges, remain. This is not a C-case,
external-center weight, arbitrary Borel trace, physical Delta/profile
identity or full Proposition9.2 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedOWeightedPairNativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{3} O geometry yields a native joint kernel and the
weighted gain for each original incident pair with both O serial exclusions. -/
theorem exists_actual_joint_kernel_and_weighted_pair_sharp_gain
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
            ∀ (edge edge' : target.incidence.Edge),
              edge ∈ target.incidence.edgesAtAtom atom →
              edge' ∈ target.incidence.edgesAtAtom atom → edge ≠ edge' →
              ({edge, edge'} : Finset target.incidence.Edge) ≠
                {(presentations atom).bottomEdgeAtSlot 0, (presentations atom).topEdgeAtSlot 0} →
              ({edge, edge'} : Finset target.incidence.Edge) ≠
                {(presentations atom).bottomEdgeAtSlot 1, (presentations atom).topEdgeAtSlot 1} →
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
                     max 2 (max fullCoefficient baseCoefficient)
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
                      let P := max (((d : ℝ) + 1) * max 0 Cv + 2)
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
    · intro edge edge' firstIncident secondIncident different nonserial0 nonserial1
        tau hsmall upsilon hupsilon Cx Cv centers Q continuousQ compactQ support
      have legal : ActualOCompositeWeakEvent.legalPair (presentations atom) edge edge' :=
        ⟨different, nonserial0, nonserial1⟩
      have facts := ActualFixedTopOWeightedPositionPairNormGain.measurable_output_and_ambient_norm_gain
        (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape (hO atom)
        edge edge' firstIncident secondIncident legal
        target.layers tau he (by simpa only [side, ite_true] using hsmall)
        upsilon hupsilon Cx Cv centers Q continuousQ compactQ support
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
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_, ?_, ?_⟩
    · intro T hT
      exact ActualSingleFixedNativeChart.lintegral_joint_allFixed_retainedBottom_test
        atom presentations fixed_shape schedule hpath epsilon hT
    · intro fixed
      exact ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback
        atom presentations fixed_shape schedule hpath epsilon fixed
    · intro edge edge' firstIncident secondIncident different nonserial0 nonserial1
        tau hsmall upsilon hupsilon Cx Cv centers Q continuousQ compactQ support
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
        intro _kind
        have read0 : Fin.append (presentations atom).bottomEdgeAtSlot
            (presentations atom).topEdgeAtSlot 0 = (presentations atom).bottomEdgeAtSlot 0 := rfl
        have read1 : Fin.append (presentations atom).bottomEdgeAtSlot
            (presentations atom).topEdgeAtSlot 1 = (presentations atom).bottomEdgeAtSlot 1 := rfl
        have read2 : Fin.append (presentations atom).bottomEdgeAtSlot
            (presentations atom).topEdgeAtSlot 2 = (presentations atom).topEdgeAtSlot 0 := rfl
        have read3 : Fin.append (presentations atom).bottomEdgeAtSlot
            (presentations atom).topEdgeAtSlot 3 = (presentations atom).topEdgeAtSlot 1 := rfl
        constructor
        · intro serial
          apply nonserial0
          have imageEquality := congrArg
            (Finset.image (Fin.append (presentations atom).bottomEdgeAtSlot
              (presentations atom).topEdgeAtSlot)) serial
          simpa only [Finset.image_insert, Finset.image_singleton, firstRead, secondRead,
            read0, read2]
            using imageEquality
        · intro serial
          apply nonserial1
          have imageEquality := congrArg
            (Finset.image (Fin.append (presentations atom).bottomEdgeAtSlot
              (presentations atom).topEdgeAtSlot)) serial
          simpa only [Finset.image_insert, Finset.image_singleton, firstRead, secondRead,
            read1, read3]
            using imageEquality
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
        simpa only [Kernel.comap_apply] using
          facts.2.2.1 (chart fixed)
      · rw [← ofReal_lpNorm facts.1, ← ENNReal.ofReal_mul (by positivity), eLpNorm_exponent_top]
        apply eLpNormEssSup_le_of_ae_bound
        exact Filter.Eventually.of_forall fun fixed => by
          simpa only [Real.norm_eq_abs, Kernel.comap_apply] using
            (facts.2.2.1 (chart fixed)).2
        exact Measurable.aestronglyMeasurable (by
          simpa only [Function.comp_def, Kernel.comap_apply] using
            facts.2.1.comp chart.measurable)

end

end Boltzmann.Molecule.ActualSingleFixedOWeightedPairNativeGain
