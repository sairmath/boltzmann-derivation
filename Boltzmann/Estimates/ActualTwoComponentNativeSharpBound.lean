module

public import Boltzmann.Molecule.ActualElementaryFixedSideExhaustion
public import Boltzmann.Estimates.ActualSameSideComponentJointNorm
public import Boltzmann.Estimates.ActualMixedComponentSharpNorm

/-!
# Intrinsic original two-fixed component joint source and sharp bound


Locked Definition8.11(1), printed71, and Proposition9.1(1), (9.2)--(9.4),
printed75--77. The literal whole-{2} predicate supplies the single atom.
Its original fixed ports are intrinsically both top, both bottom, or
mixed O. Each branch uses its existing actual original source; the top
C branch retains its proved velocity/time reversal. No side or fixed
flag is changed. The mixed O branch is the exact extension allowed by
Definition8.11, not the depicted same-side calculation in Proposition9.1.

A genuine presentation family is chosen before all analytic parameters.
The resulting measurable kernel is constructed from the appropriate
proved original source, before the layer width or test is chosen. Its
joint ALL-fixed/state identity and coefficient-one native bound for the
SAME continuous-compact test cut by the original strict D are proved.
No family, fixed port, side classification, carrier, no-empty, source-law,
integrability or numerical bound is supplied as a hypothesis. All other
components, including isolated empty edges, remain in the original source.

Positive dimension/radius are retained at the common joint-law consumer.
No conditional uniqueness, arbitrary ambient-AE trace, physical Delta,
arbitrary Borel-test extension or whole Proposition9.1/Section6 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoComponentNativeSharpBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The original whole-{2} shape itself supplies a genuine ALL-fixed joint
kernel and its SAME sharp-input coefficient-one native norm bound. -/
theorem exists_actual_joint_kernel_and_native_sharp_bound
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsTwo
      Finset.univ Finset.univ) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
        ∃ source : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
          (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
              Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
            Measurable T →
              (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
                ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
                ∫⁻ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                  ∫⁻ state, T (fixed, state) ∂source fixed ∂volume) ∧
          ∀ (tau : PositiveLayerWidth)
            (Q : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ),
            Continuous Q → HasCompactSupport Q →
            let rawAmbient :=
              (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
                (volume : Measure (Definition73RealAtomTimes target.incidence))
            let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
              state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
            let output := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
              definition73AssociatedEpsilonFactor d target.incidence epsilon *
                ∫ state, sharpQ state ∂source fixed
            MemLp sharpQ ∞ rawAmbient ∧ Measurable output ∧
              (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
                Integrable sharpQ (source fixed) ∧
                  |output fixed| ≤ lpNorm sharpQ ∞ rawAmbient) ∧
              eLpNorm output ∞
                  (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) ≤
                eLpNorm sharpQ ∞ rawAmbient := by
  let target := componentRestrictionData sourceData wellFormed {component}
  let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    wellFormed {component}).linePathWellFormed
  obtain ⟨originalAtom, atoms, atOriginal⟩ := shape
  have onlyAtom (other : target.incidence.Atom) : other = originalAtom := by
    have member : other ∈ (Finset.univ : Finset target.incidence.Atom) := Finset.mem_univ other
    rw [atoms] at member
    exact Finset.mem_singleton.mp member
  have one : target.incidence.atomCount = 1 := by
    have cardinal : Fintype.card target.incidence.Atom = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨originalAtom, onlyAtom⟩
    simpa only [Identity.card] using cardinal
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have atAtom : target.incidence.PieceIsTwoAt Finset.univ Finset.univ atom := by
    rw [onlyAtom atom]
    exact atOriginal
  rcases ActualElementaryFixedSideExhaustion.canonical_singleton_fixed_sides_exhaustive
      sourceData wellFormed component schedule one atAtom with top | bottom | mixed
  · obtain ⟨presentations, fixed_shape, facts⟩ :=
      ActualSameSideComponentJointNorm.exists_top_family_joint_law_and_sharp_norm
        sourceData wellFormed component schedule one top
    refine ⟨presentations, ?_⟩
    intro d hd epsilon he
    let chart := OriginalTwoTopFixedPairVolume.fixedTopChart
      target atom atom presentations fixed_shape d
    refine ⟨(retainedFixedTopKernel (d := d) schedule hpath presentations epsilon).comap
      chart chart.measurable, ?_, ?_⟩
    · exact (facts d epsilon).2.1 hd he
    · exact (facts d epsilon).2.2
  · obtain ⟨presentations, fixed_shape, facts⟩ :=
      ActualSameSideComponentJointNorm.exists_bottom_family_joint_law_and_sharp_norm
        sourceData wellFormed component schedule one bottom
    refine ⟨presentations, ?_⟩
    intro d _hd epsilon _he
    let chart := OutgoingOriginalFixedBottomVolume.fixedBottomChart
      target atom atom presentations fixed_shape d
    refine ⟨(retainedFixedBottomKernel (d := d) schedule presentations epsilon).comap
      chart chart.measurable, ?_, ?_⟩
    · exact (facts d epsilon).2.1
    · exact (facts d epsilon).2.2
  · obtain ⟨upper, lower, _kind, upperAtom, lowerAtom, upperSide, lowerSide,
      upperFixed, lowerFixed⟩ := mixed
    obtain ⟨presentations, bottom_shape, fixed_shape, _kind, _upperRead, _lowerRead, facts⟩ :=
      ActualMixedComponentSharpNorm.exists_family_joint_law_and_sharp_norm
        sourceData wellFormed component schedule one atAtom upper lower upperAtom lowerAtom
        upperSide lowerSide upperFixed lowerFixed
    refine ⟨presentations, ?_⟩
    intro d _hd epsilon _he
    refine ⟨ActualOneAtomMixedOFixedEvaluation.mixedFixedKernel (d := d)
      schedule hpath presentations one bottom_shape fixed_shape epsilon, ?_, ?_⟩
    · convert (facts d epsilon).1 using 1; congr!
    · intro tau Q continuousQ compactQ
      have specialized := (facts d epsilon).2 tau Q continuousQ compactQ
      dsimp only at specialized ⊢
      convert specialized using 1 <;> congr!

end

end Boltzmann.Molecule.ActualTwoComponentNativeSharpBound
