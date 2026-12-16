module

public import Boltzmann.HardSphere.Section5ActualAECanonicalComponentRelabel
public import Boltzmann.HardSphere.Section5ActualAEInteractionRelabel
public import Boltzmann.HardSphere.Section5ActualAEInteractionSwap
public import Boltzmann.HardSphere.Definition537PossibleOverlapRelabelEquiv

/-!
# Physical relabeling of the original actual Penrose overlap factors

The existing possible-overlap equivalence can preserve or reverse the
canonical edge orientation. Actual canonical component and edge readers
identify the first case; the proved actual interaction slot symmetry
handles the second. Both branches consume the same genuine actual
interaction event, with no supplied factor equality or replacement family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

private theorem pair_eq_of_components {N ell : ℕ}
    {first second : Definition53DisjointMoleculePair N ell}
    (left : first.first = second.first) (right : first.second = second.second) : first = second := by
  cases first
  cases second
  cases left
  cases right
  rfl

private theorem interactionEvent_congr_pair
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (initial : Definition51FullConfiguration d N) (tau : ℝ≥0)
    {first second : Definition53DisjointMoleculePair N ell} (same : first = second)
    (firstEdge : first.first.data.incidence.Edge) (secondEdge : first.second.data.incidence.Edge) :
    (∃ context : EdgeContext hd positive Lambda Gamma tau first initial,
      EdgeInteraction context firstEdge secondEdge) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau second initial,
      EdgeInteraction context
        (cast (congrArg (fun pair => pair.first.data.incidence.Edge) same) firstEdge)
        (cast (congrArg (fun pair => pair.second.data.incidence.Edge) same) secondEdge)) := by
  cases same
  rfl

/-- The original actual possible-overlap event commutes with its existing
canonical overlap-index map, including the orientation-reversing case.
One full-initial conull set precedes all admissible ambient actions,
layers, full bases, original overlaps and closed-window widths. -/
theorem ae_possibleOverlapInteraction_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (s ell : ℕ) (sigma : Equiv.Perm ℕ)
        (admissible : Definition537AmbientNormalizationPermutation N s sigma)
        (base : Definition55FullOneLayerCMolecule N ell)
        (overlap : Definition510PossibleOverlap base) (tau : ℝ≥0),
        PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap
            (fun label => initial (admissible.toParticleLabelPerm label)) ↔
          PossibleOverlapInteraction (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau
            (definition510PossibleOverlapRelabelEquiv admissible base overlap) initial := by
  filter_upwards [ae_exists_edgeInteraction_relabel hd positive Lambda Gamma] with initial natural
  intro s ell sigma admissible base overlap tau
  have result := natural admissible.toParticleLabelPerm ell (possibleOverlapMolecules base overlap)
    tau (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
  by_cases increasing :
      sigma ((definition510BaseLabeledMolecule base).labels
        (base.1.data.incidence.lineOfEdge overlap.firstEdge)) <
      sigma ((definition510BaseLabeledMolecule base).labels
        (base.1.data.incidence.lineOfEdge overlap.secondEdge))
  · have overlapEq : definition510PossibleOverlapRelabelEquiv admissible base overlap =
        (⟨⟨overlap.1.1, increasing⟩, overlap.2⟩ :
          Definition510PossibleOverlap (definition537RelabelFullOneLayerCMolecule admissible base)) := by
      apply Subtype.ext
      apply Subtype.ext
      exact definition57CanonicalPairReorient_val_pos overlap.1 increasing
    rw [overlapEq]
    have pairEq : possibleOverlapMolecules
        (definition537RelabelFullOneLayerCMolecule admissible base)
        ⟨⟨overlap.1.1, increasing⟩, overlap.2⟩ =
      definition53RelabelDisjointMoleculePair admissible.toParticleLabelPerm
        (possibleOverlapMolecules base overlap) := by
      apply pair_eq_of_components
      · exact componentMolecule_relabel admissible base overlap.firstEdge
      · exact componentMolecule_relabel admissible base overlap.secondEdge
    have compared := interactionEvent_congr_pair hd positive Lambda Gamma initial tau pairEq
      (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
    exact result.trans compared.symm
  · have decreasing := (lt_or_gt_of_ne
      (Definition57CanonicalJoinableEdgePair.labels_ne_of_postcompose sigma overlap.1)).resolve_left increasing
    have overlapEq : definition510PossibleOverlapRelabelEquiv admissible base overlap =
        (⟨⟨overlap.1.1.swap, decreasing⟩, overlap.2.symm⟩ :
          Definition510PossibleOverlap (definition537RelabelFullOneLayerCMolecule admissible base)) := by
      apply Subtype.ext
      apply Subtype.ext
      exact definition57CanonicalPairReorient_val_neg overlap.1 increasing
    have swapped := exists_edgeInteraction_swap hd positive Lambda Gamma
      (definition53RelabelDisjointMoleculePair admissible.toParticleLabelPerm
        (possibleOverlapMolecules base overlap)) initial tau
      (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge)
    rw [overlapEq]
    have pairEq : possibleOverlapMolecules
        (definition537RelabelFullOneLayerCMolecule admissible base)
        ⟨⟨overlap.1.1.swap, decreasing⟩, overlap.2.symm⟩ =
      definition53SwapDisjointMoleculePair
        (definition53RelabelDisjointMoleculePair admissible.toParticleLabelPerm
          (possibleOverlapMolecules base overlap)) := by
      apply pair_eq_of_components
      · exact componentMolecule_relabel admissible base overlap.secondEdge
      · exact componentMolecule_relabel admissible base overlap.firstEdge
    have compared := interactionEvent_congr_pair hd positive Lambda Gamma initial tau pairEq
      (componentEdge base overlap.secondEdge) (componentEdge base overlap.firstEdge)
    exact (result.trans swapped).trans compared.symm

/-- The actual original zero-one noninteraction factor is physically
natural on the same uniform domain, including its neutral value outside
the two component events. No factor family is supplied as a premise. -/
theorem ae_possibleOverlapNoninteractionFactor_relabel
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (s ell : ℕ) (sigma : Equiv.Perm ℕ)
        (admissible : Definition537AmbientNormalizationPermutation N s sigma)
        (base : Definition55FullOneLayerCMolecule N ell)
        (overlap : Definition510PossibleOverlap base) (tau : ℝ≥0),
        possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau overlap
            (fun label => initial (admissible.toParticleLabelPerm label)) =
          possibleOverlapNoninteractionFactor
            (definition537RelabelFullOneLayerCMolecule admissible base)
            hd positive Lambda Gamma tau
            (definition510PossibleOverlapRelabelEquiv admissible base overlap) initial := by
  filter_upwards [ae_possibleOverlapInteraction_relabel hd positive Lambda Gamma] with initial same
  intro s ell sigma admissible base overlap tau
  unfold possibleOverlapNoninteractionFactor
  rw [propext (same s ell sigma admissible base overlap tau)]

end
end Boltzmann.HardSphere.Section5ActualAE
