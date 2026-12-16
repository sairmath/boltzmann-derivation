module

public import Boltzmann.Molecule.ActualSingleFixedComponentPresentation
public import Boltzmann.Molecule.OriginalWeakVelocityEvent
public import Boltzmann.Estimates.ActualWeightedExternalAmbientNormGain
public import Boltzmann.Estimates.ActualFixedTopOWeightedParameterCenterNormGain
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback

/-!
# Actual whole-{3} O components: native weighted external-position gain


Locked Definition8.11(2), printed71, and Proposition9.2(4), equation
(9.20), with the external-parameter convention and O exclusions of
(9.14), complete printed75--78. The SAME canonical complete component
derives its sole atom, unique original fixed port, genuine family and
actual side before dimension, epsilon and all analytic parameters.
The actual retained-side kernel is transported to ALL original fixed
coordinates before the edge, layer width, center or Q is chosen. Its
arbitrary measurable joint ENN law and EVERY-fiber original fixed-reader
equality are conclusions, not source assumptions.

The selected original incident edge excludes BOTH serial slot0 ends,
TOP0 and BOTTOM0, on either actual fixed side. The bottom branch derives
a literal Fin4 index different from 0 and 2. The top O estimate keeps its
tighter max2(full, base) threshold; the existing general bottom estimate
keeps max2(max(full, max(normal, perpendicular)), base). Their shared
near +2 and complete real far exponent are preserved exactly. The common
dimension range is d at least two, as required by that bottom provider.
No symmetry, changed edge labels or new analytic estimate is asserted.

The center is any measurable function of the native ALL-fixed tuple.
The global closed-near weight reads it at the actual fixed restriction
of the SAME raw state. Inverse-chart composition and the literal reader
identity give the retained-side global weight exactly. The proved
source-AE freezing in the existing providers applies on EVERY native
fiber, without any singular restriction of ambient AE information.

The SAME continuous compact Q cut by inherited strict D has its OWN
UNWEIGHTED sharp ambient norm on the right, including norm zero.
Every-fiber source L1 and measurable weighted output are derived, and
their pointwise bound implies the native essential bound. Original phase
boxes, real Cx and Cv, signed clocks and epsilon normalization remain.
No supplied family, fixed shape, fullness, source law, B or L1 is used.
Other components, including isolated empty edges, are untouched.
No C-case, pair weight, arbitrary Borel trace, physical Delta/profile
identification or full Proposition9.2 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSingleFixedOWeightedNativeGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

attribute [local instance 900] Fintype.ofFinite

/-- Genuine whole-{3} O geometry yields a native joint kernel and the
weighted external gain for arbitrary measurable ALL-fixed parameter centers. -/
theorem exists_actual_joint_kernel_and_weighted_sharp_gain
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
            ∀ (edge : target.incidence.Edge), edge ∈ target.incidence.edgesAtAtom atom →
              edge ≠ (presentations atom).topEdgeAtSlot 0 →
              edge ≠ (presentations atom).bottomEdgeAtSlot 0 →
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
    · intro edge incident notTop notBottom tau hsmall upsilon hupsilon Cx Cv centers
        center measurableCenter Q continuousQ compactQ support
      have reader (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          chart.symm (fixedTopReader state) =
            definition73RestrictFixedPhase d target.incidence state.1 :=
        ActualSingleFixedNativeReadback.topChart_symm_reader atom presentations fixed_shape state
      have facts := ActualFixedTopOWeightedParameterCenterNormGain.measurable_output_and_ambient_norm_gain
        (by omega : 0 < d) schedule hpath presentations one top_shape fixed_shape (hO atom)
        edge incident notTop notBottom
        target.layers tau he (by simpa only [side, ite_true] using hsmall)
        upsilon hupsilon Cx Cv centers (center ∘ chart.symm)
        (measurableCenter.comp chart.symm.measurable) Q continuousQ compactQ support
      simp only [Function.comp_def, reader] at facts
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
    · intro edge incident notTop notBottom tau hsmall upsilon hupsilon Cx Cv centers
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
        exact notBottom indexRead.symm
      have notTwo : i ≠ 2 := by
        intro equal
        subst i
        exact notTop indexRead.symm
      have reader (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
          chart.symm (fixedBottomReader state) =
            definition73RestrictFixedPhase d target.incidence state.1 :=
        ActualSingleFixedNativeReadback.bottomChart_symm_reader atom presentations fixed_shape state
      have facts := ActualWeightedExternalAmbientNormGain.measurable_output_and_ambient_norm_gain
        hd schedule hpath presentations one bottom_shape fixed_shape i notZero (fun _ => notTwo)
        target.layers tau he (by simpa only [side, reduceCtorEq, ite_false] using hsmall)
        upsilon hupsilon Cx Cv centers (center ∘ chart.symm)
        (measurableCenter.comp chart.symm.measurable) Q continuousQ compactQ support
      dsimp only [atom] at indexRead
      simp only [Function.comp_def, reader, indexRead] at facts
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

end Boltzmann.Molecule.ActualSingleFixedOWeightedNativeGain
