module

public import Boltzmann.Molecule.Definition818ActualComponentCoordinates
public import Boltzmann.Molecule.Definition73FixedProfileFluxKernel
public import Boltzmann.Molecule.ComponentRestrictionTargetBranchPresentation

/-!
# Actual complete-component restriction of the fixed profile density

The original fixed tuple is restricted through the
literal singleton-component edge decoder.  The source glue restricts to
the component glue, with the same inherited fixed coordinates and actual
star/time coordinates of Definition818ActualComponentCoordinates.  The genuine target presentations retain
the original four-port order.  The local residual/flux factors therefore
reindex over Definition818ActualComponentCarrierPartition's actual atom partition.

There is no component-law hypothesis, no factorization of a test Q, and
no connectivity, fullness, or nonempty-atom restriction.  In particular,
isolated empty edges remain in the component index and in the phase chart;
their empty atom product is 1.  Only ordinary finite profile densities are
treated here, not native singular measures or unrestricted Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentProfileDensity

open Classical MeasureTheory ComponentRestrictionConstruction
open ActualComponentCarrierPartition ActualComponentCoordinates FixedProfileFluxKernel
open scoped BigOperators ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- A component fixed edge is the same original fixed edge, of either
orientation.  No new fixed coordinate is introduced by component restriction. -/
def fixedEdgeOriginal (component : data.incidence.MoleculeComponent)
    (edge : Definition73FixedEdge (Part component)) :
    Definition73FixedEdge data.incidence :=
  ⟨edgeSigmaEquiv data wellFormed ⟨component, edge.val⟩, by
    rw [RawIncidence.mem_fixedEndEdges, edgeSigmaEquiv_form]
    exact ((Part component).mem_fixedEndEdges edge.val).mp edge.property⟩

/-- Every fixed coordinate is inherited from the original supplied tuple,
not from an independent component parameter or integrated measure. -/
def fixedRestriction (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (component : data.incidence.MoleculeComponent) :
    Definition73FixedPhaseConfiguration d (Part component) :=
  fun edge => fixed (fixedEdgeOriginal data wellFormed component edge)

/-- Joint measurability in the complete original fixed tuple. -/
theorem measurable_fixedRestriction (d : ℕ)
    (component : data.incidence.MoleculeComponent) :
    Measurable (fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
      fixedRestriction data wellFormed d fixed component) := by
  apply measurable_pi_lambda
  intro edge
  exact measurable_pi_apply (fixedEdgeOriginal data wellFormed component edge)

/-- The exact component input is the Definition818ActualComponentCoordinates star/time readout. -/
def associatedRestriction (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent) :
    Definition73RealAssociatedVariables d (Part component) :=
  (phaseMeasurableEquiv data wellFormed d input.1 component,
    timeMeasurableEquiv data wellFormed input.2 component)

/-- The actual all-edge decoder commutes with fixed/star gluing.  The
non-star branch is proved from the literal fixed-edge complement, so
empty edges are kept in the star branch rather than discarded. -/
theorem pullback_glue (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent) :
    (canonicalComponentRestrictionRealization wellFormed {component}).pullbackAllEdgeRealAssociatedState
          (definition73GlueFixedPhase d data.incidence fixed input.1, input.2) =
      (definition73GlueFixedPhase d (Part component)
        (fixedRestriction data wellFormed d fixed component)
        (associatedRestriction data wellFormed d input component).1,
        (associatedRestriction data wellFormed d input component).2) := by
  apply Prod.ext
  · funext edge
    by_cases star : edge ∈ (Part component).starEdges
    · let targetStar : Definition73StarEdge (Part component) := ⟨edge, star⟩
      have originalRead := definition73GlueFixedPhase_apply_star d data.incidence
        fixed input.1 (starSigmaEquiv data wellFormed ⟨component, targetStar⟩)
      have componentRead := definition73GlueFixedPhase_apply_star d (Part component)
        (fixedRestriction data wellFormed d fixed component)
        (associatedRestriction data wellFormed d input component).1 targetStar
      exact originalRead.trans componentRead.symm
    · let targetFixed : Definition73FixedEdge (Part component) :=
        ⟨edge, ((Part component).not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩
      have originalRead := definition73GlueFixedPhase_apply_fixed d data.incidence
        fixed input.1 (fixedEdgeOriginal data wellFormed component targetFixed)
      have componentRead := definition73GlueFixedPhase_apply_fixed d (Part component)
        (fixedRestriction data wellFormed d fixed component)
        (associatedRestriction data wellFormed d input component).1 targetFixed
      exact originalRead.trans componentRead.symm
  · rfl

/-- Actual component presentations whose inverse four-port presentations
agree with the original presentations in the same order. -/
def componentPresentations
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (component : data.incidence.MoleculeComponent) :
    (Part component).Definition73AtomBranchPresentationFamily :=
  fun atom =>
    (canonicalComponentRestrictionRealization wellFormed {component}).targetAtomBranchPresentation
        (presentations (atomSigmaEquiv data wellFormed ⟨component, atom⟩))

/-- The very same local profile at the original decoded atom. -/
def componentProfiles {d : ℕ}
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (component : data.incidence.MoleculeComponent) :
    (Part component).Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞ :=
  fun atom => profiles (atomSigmaEquiv data wellFormed ⟨component, atom⟩)

/-- Literal residual equality, including both the printed vector residual
and radius-minus-epsilon, at every state rather than only on contact. -/
theorem componentResidual_eq {d : ℕ}
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent) (atom : (Part component).Atom) :
    definition73AllEdgeLiteralPrintedResidual
        (componentPresentations data wellFormed presentations component) epsilon
        ((canonicalComponentRestrictionRealization wellFormed {component}).pullbackAllEdgeRealAssociatedState
          state) atom =
      definition73AllEdgeLiteralPrintedResidual presentations epsilon state
        (atomSigmaEquiv data wellFormed ⟨component, atom⟩) := by
  let restriction := canonicalComponentRestrictionRealization wellFormed {component}
  let original := presentations (atomSigmaEquiv data wellFormed ⟨component, atom⟩)
  have pairs := restriction.targetAtomBranchPresentation_phasePairs original state
  apply Prod.ext
  · exact restriction.targetAtomBranchPresentation_printedVectorResidual
      original epsilon state
  · change
      ‖((restriction.targetAtomBranchPresentation original).incomingPhasePair
            (restriction.pullbackAllEdgeRealAssociatedState state).1).1.1 -
          ((restriction.targetAtomBranchPresentation original).incomingPhasePair
            (restriction.pullbackAllEdgeRealAssociatedState state).1).2.1 +
          (restriction.pullbackAllEdgeRealAssociatedState state).2 atom •
            (((restriction.targetAtomBranchPresentation original).incomingPhasePair
                (restriction.pullbackAllEdgeRealAssociatedState state).1).1.2 -
              ((restriction.targetAtomBranchPresentation original).incomingPhasePair
                (restriction.pullbackAllEdgeRealAssociatedState state).1).2.2)‖ - epsilon = _
    rw [pairs.1]
    rfl

/-- Each component local profile times flux is literally its original
factor.  No averaged identity or factorization assumption is used. -/
theorem componentFactor_eq {d : ℕ}
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent) (atom : (Part component).Atom) :
    componentProfiles data wellFormed profiles component atom
        (definition73AllEdgeLiteralPrintedResidual
          (componentPresentations data wellFormed presentations component) epsilon
          ((canonicalComponentRestrictionRealization wellFormed {component}).pullbackAllEdgeRealAssociatedState
            state) atom) *
      definition73IncomingFlux epsilon
        (((canonicalComponentRestrictionRealization wellFormed {component}).pullbackAllEdgeRealAssociatedState
            state).2 atom,
          (componentPresentations data wellFormed presentations component atom).incomingPhasePair
            ((canonicalComponentRestrictionRealization wellFormed {component}).pullbackAllEdgeRealAssociatedState
              state).1) =
      profiles (atomSigmaEquiv data wellFormed ⟨component, atom⟩)
          (definition73AllEdgeLiteralPrintedResidual presentations epsilon state
            (atomSigmaEquiv data wellFormed ⟨component, atom⟩)) *
        definition73IncomingFlux epsilon
          (state.2 (atomSigmaEquiv data wellFormed ⟨component, atom⟩),
            (presentations (atomSigmaEquiv data wellFormed ⟨component, atom⟩)).incomingPhasePair
              state.1) := by
  rw [componentResidual_eq]
  have pairs := (canonicalComponentRestrictionRealization wellFormed {component}).targetAtomBranchPresentation_phasePairs
      (presentations (atomSigmaEquiv data wellFormed ⟨component, atom⟩)) state
  dsimp only [componentProfiles, componentPresentations]
  rw [pairs.1]
  rfl

/-- The all-edge profile density factors over ALL actual complete
components by the literal atom equivalence.  Empty atom products remain. -/
theorem profileFluxProduct_eq_prod {d : ℕ}
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    definition73AllEdgeProfileFluxProduct presentations epsilon profiles state =
      ∏ component : data.incidence.MoleculeComponent,
        definition73AllEdgeProfileFluxProduct
          (componentPresentations data wellFormed presentations component) epsilon
          (componentProfiles data wellFormed profiles component)
          ((canonicalComponentRestrictionRealization wellFormed {component}).pullbackAllEdgeRealAssociatedState
            state) := by
  let factor : data.incidence.Atom → ℝ≥0∞ := fun atom =>
    profiles atom (definition73AllEdgeLiteralPrintedResidual presentations epsilon state atom) *
      definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1)
  calc
    _ = ∏ point : Σ component : data.incidence.MoleculeComponent, (Part component).Atom,
        factor (atomSigmaEquiv data wellFormed point) :=
      ((atomSigmaEquiv data wellFormed).prod_comp factor).symm
    _ = ∏ component : data.incidence.MoleculeComponent,
        ∏ atom : (Part component).Atom,
          factor (atomSigmaEquiv data wellFormed ⟨component, atom⟩) := by
      rw [Fintype.prod_sigma]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro component _
      apply Finset.prod_congr rfl
      intro atom _
      exact (componentFactor_eq data wellFormed presentations epsilon profiles state
        component atom).symm

/-- The original fixed profile density is the product of independently
defined actual component densities at the INHERITED fixed tuples and
the exact Definition818ActualComponentCoordinates integration coordinates.  No test function is split. -/
theorem fixedProfileFluxDensity_eq_prod (d : ℕ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    fixedProfileFluxDensity presentations epsilon profiles fixed input =
      ∏ component : data.incidence.MoleculeComponent,
        fixedProfileFluxDensity
          (componentPresentations data wellFormed presentations component) epsilon
          (componentProfiles data wellFormed profiles component)
          (fixedRestriction data wellFormed d fixed component)
          (associatedRestriction data wellFormed d input component) := by
  unfold fixedProfileFluxDensity
  rw [profileFluxProduct_eq_prod data wellFormed]
  apply Finset.prod_congr rfl
  intro component _
  rw [pullback_glue data wellFormed]

end

end Boltzmann.Molecule.ActualComponentProfileDensity
