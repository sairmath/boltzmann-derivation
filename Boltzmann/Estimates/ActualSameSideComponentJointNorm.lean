module

public import Boltzmann.Molecule.ActualSingleAtomComponentBottomShape
public import Boltzmann.Molecule.ActualSingleAtomComponentTopShape
public import Boltzmann.Estimates.ActualTwoFixedSharpOwnNorm
public import Boltzmann.Molecule.Definition93OutgoingOriginalFixedBottomVolume
public import Boltzmann.Molecule.Definition93OriginalTwoTopBoundaryDensity

/-!
# Same-side singleton components in original ALL-fixed coordinates


Locked Definition8.11(1), printed71, and Proposition9.1(1), equations
(9.2)--(9.4), printed75--77, with its use in Proposition9.3, printed78--79.
The target is the SAME canonical complete component of the original
well-formed source. Its singleton atom count and explicit fixed-iff-side
condition suffice; no additional whole-{2} premise is needed. A genuine
presentation family and its exact fixed-slot carrier are chosen BEFORE
dimension, epsilon, layer width and the continuous compact original Q.
The carrier classifications derive absence of empty spectators only in
the selected atom-bearing component. Other original components remain.

Existing scalar-one charts identify ALL-fixed phases with the same raw
retained-bottom/top labels. Their fixed-carrier sections allow the sole
atom in BOTH atom arguments; no distinct-atom pair chart is used. The
arbitrary measurable ENN boundary/state identity ties each charted source
to the actual scheduled joint measure. The top C evaluation keeps its
genuine velocity/time reversal, and the O evaluation its unchanged law.

C1582 supplies the SAME strict-D sharp test's own ambient norm, including
norm zero. Every-fixed source integrability and pointwise control transfer
through the literal chart, giving measurable output and the native
ALL-fixed essential bound. No B, L1, source identity, presentation family,
no-empty, acyclicity, or carrier-shape premise is supplied. Inherited
target layers are unchanged. The bottom joint law and both norm results
retain all natural dimensions and real epsilon; only the top joint-law
conjunct uses the existing positive-dimension/radius assembly hypotheses.
There is no physical Delta, conditional uniqueness, singular ambient-AE
trace, fixed-fiber profile limit, or whole Proposition9.1 assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSameSideComponentJointNorm

open Classical MeasureTheory
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-- The actual bottom-fixed singleton component admits a scalar-one
ALL-fixed joint disintegration and the SAME sharp test's own native norm. -/
theorem exists_bottom_family_joint_law_and_sharp_norm
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (one : (componentRestrictionData sourceData wellFormed {component}).incidence.atomCount = 1)
    (fixed_iff_bottom : ∀ edge :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Edge,
      edge ∈ (componentRestrictionData sourceData wellFormed {component}).incidence.fixedEndEdges ↔
        (componentRestrictionData sourceData wellFormed {component}).incidence.IsBottomEnd edge) :
    let target := componentRestrictionData sourceData wellFormed {component}
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∃ fixed_shape : ∀ edge : target.incidence.Edge,
        edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).bottomEdgeAtSlot 0 ∨
            edge = (presentations atom).bottomEdgeAtSlot 1,
      ∀ (d : ℕ) (epsilon : ℝ),
        let chart := OutgoingOriginalFixedBottomVolume.fixedBottomChart
          target atom atom presentations fixed_shape d
        let source := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
          retainedFixedBottomKernel (d := d) schedule presentations epsilon (chart fixed)
        MeasurePreserving chart
          (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          (volume : Measure (FixedBottomPhase d target.incidence)) ∧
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
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts other).some
  have fixed_shape (edge : target.incidence.Edge) :
      edge ∈ target.incidence.fixedEndEdges ↔
        edge = (presentations atom).bottomEdgeAtSlot 0 ∨
          edge = (presentations atom).bottomEdgeAtSlot 1 :=
    (fixed_iff_bottom edge).trans
      (ActualSingleAtomComponentBottomShape.canonical_singleton_bottom_shape
        sourceData wellFormed component one atom (presentations atom) edge)
  refine ⟨presentations, fixed_shape, ?_⟩
  intro d epsilon
  let chart := OutgoingOriginalFixedBottomVolume.fixedBottomChart
    target atom atom presentations fixed_shape d
  refine ⟨?_, ?_, ?_⟩
  · convert OutgoingOriginalFixedBottomVolume.measurePreserving_fixedBottomChart
      target atom atom presentations fixed_shape d using 1 <;> congr!
  · intro T hT
    convert OutgoingOriginalFixedBottomVolume.lintegral_joint_allFixed_retainedBottom_test
      target atom atom presentations fixed_shape schedule targetWellFormed.linePathWellFormed
      epsilon hT using 1; congr!
  · intro tau Q continuousQ compactQ
    let rawAmbient :=
      (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
        (volume : Measure (Definition73RealAtomTimes target.incidence))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
    have facts := ActualTwoFixedSharpOwnNorm.bottom_measurable_integrable_and_native_norm_le
      schedule targetWellFormed.linePathWellFormed presentations one fixed_iff_bottom
      target.layers tau epsilon Q continuousQ compactQ
    refine ⟨facts.1, facts.2.1.comp chart.measurable, ?_, ?_⟩
    · intro fixed
      exact facts.2.2.1 (chart fixed)
    · calc
        _ ≤ ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) := by
          rw [eLpNorm_exponent_top]
          · apply eLpNormEssSup_le_of_ae_bound
            exact Filter.Eventually.of_forall fun fixed => by
              simpa only [Real.norm_eq_abs] using (facts.2.2.1 (chart fixed)).2
          · exact (facts.2.1.comp chart.measurable).aestronglyMeasurable
        _ = eLpNorm sharpQ ∞ rawAmbient := ofReal_lpNorm facts.1

/-- The actual top-fixed singleton component has the same native bound.
Only its joint-disintegration conjunct needs positive dimension and radius. -/
theorem exists_top_family_joint_law_and_sharp_norm
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (schedule :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Definition73AtomLinearization)
    (one : (componentRestrictionData sourceData wellFormed {component}).incidence.atomCount = 1)
    (fixed_iff_top : ∀ edge :
      (componentRestrictionData sourceData wellFormed {component}).incidence.Edge,
      edge ∈ (componentRestrictionData sourceData wellFormed {component}).incidence.fixedEndEdges ↔
        (componentRestrictionData sourceData wellFormed {component}).incidence.IsTopEnd edge) :
    let target := componentRestrictionData sourceData wellFormed {component}
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let hpath := (ComponentRestrictionConstruction.canonicalRestrictionWellFormed
      wellFormed {component}).linePathWellFormed
    ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
      ∃ fixed_shape : ∀ edge : target.incidence.Edge,
        edge ∈ target.incidence.fixedEndEdges ↔
          edge = (presentations atom).topEdgeAtSlot 0 ∨
            edge = (presentations atom).topEdgeAtSlot 1,
      ∀ (d : ℕ) (epsilon : ℝ),
        let chart := OriginalTwoTopFixedPairVolume.fixedTopChart
          target atom atom presentations fixed_shape d
        let source := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
          retainedFixedTopKernel (d := d) schedule hpath presentations epsilon (chart fixed)
        MeasurePreserving chart
          (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          (volume : Measure (FixedTopPhase d target.incidence)) ∧
        (0 < d → 0 < epsilon →
          ∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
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
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  let presentations : target.incidence.Definition73AtomBranchPresentationFamily := fun other =>
    (RawIncidence.Definition73AtomBranchPresentation.nonempty target.incidence
      targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoBottomPorts other).some
  have fixed_shape (edge : target.incidence.Edge) :
      edge ∈ target.incidence.fixedEndEdges ↔
        edge = (presentations atom).topEdgeAtSlot 0 ∨
          edge = (presentations atom).topEdgeAtSlot 1 :=
    (fixed_iff_top edge).trans
      (ActualSingleAtomComponentTopShape.canonical_singleton_top_shape
        sourceData wellFormed component one atom (presentations atom) edge)
  refine ⟨presentations, fixed_shape, ?_⟩
  intro d epsilon
  let chart := OriginalTwoTopFixedPairVolume.fixedTopChart
    target atom atom presentations fixed_shape d
  refine ⟨?_, ?_, ?_⟩
  · exact OriginalTwoTopFixedPairVolume.measurePreserving_fixedTopChart
      target atom atom presentations fixed_shape d
  · intro hd he T hT
    exact OriginalTwoTopBoundaryDensity.lintegral_joint_allFixed_retainedTop_test
      target atom atom presentations fixed_shape schedule targetWellFormed.linePathWellFormed
      hd he hT
  · intro tau Q continuousQ compactQ
    let rawAmbient :=
      (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
        (volume : Measure (Definition73RealAtomTimes target.incidence))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator Q
    have facts := ActualTwoFixedSharpOwnNorm.top_measurable_integrable_and_native_norm_le
      schedule targetWellFormed.linePathWellFormed presentations one fixed_iff_top
      target.layers tau epsilon Q continuousQ compactQ
    refine ⟨facts.1, facts.2.1.comp chart.measurable, ?_, ?_⟩
    · intro fixed
      exact facts.2.2.1 (chart fixed)
    · calc
        _ ≤ ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) := by
          rw [eLpNorm_exponent_top]
          · apply eLpNormEssSup_le_of_ae_bound
            exact Filter.Eventually.of_forall fun fixed => by
              simpa only [Real.norm_eq_abs] using (facts.2.2.1 (chart fixed)).2
          · exact (facts.2.1.comp chart.measurable).aestronglyMeasurable
        _ = eLpNorm sharpQ ∞ rawAmbient := ofReal_lpNorm facts.1

end

end Boltzmann.Molecule.ActualSameSideComponentJointNorm
