module

public import Boltzmann.HardSphere.Section5ActualAEInteractionSwap
public import Boltzmann.HardSphere.Section5TopologicalPenroseSource
public import Boltzmann.HardSphere.Section5ExactComponentStateCoordinates

/-!
# Complete canonical component interactions and original possible overlaps

The existing complete edge-restriction equivalence accounts for every
component edge, including empty particle lines. The existing physically
oriented possible-overlap carrier accounts for each cross-component pair.
Actual existential interaction is invariant under the proved slot swap.
Consequently the original possible-overlap events detect exactly all
component-edge interactions, with no new edge carrier or completeness input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)

private abbrev CanonicalEdgeEntry :=
  Σ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
    ((definition55CanonicalIndexedComponentFamily base).component index).data.incidence.Edge

private def edgeEntry (edge : base.1.data.incidence.Edge) : CanonicalEdgeEntry base :=
  ⟨definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily base) edge,
    componentEdge base edge⟩

private theorem edgeEntry_surjective : Function.Surjective (edgeEntry base) := by
  let restriction := definition55Canonical_componentRestriction base
  let allEdges := exactComponentEdgeFamilyEquiv (definition55CanonicalIndexedComponentFamily base) restriction
  have inverse (edge : base.1.data.incidence.Edge) : allEdges.symm edge = edgeEntry base edge := by
    apply allEdges.injective
    rw [Equiv.apply_symm_apply]
    change edge = ((restriction (definition510Equation527ComponentIndexOfEdge
      (definition55CanonicalIndexedComponentFamily base) edge)).edgeEquiv.symm (componentEdge base edge)).1
    simp only [componentEdge, restriction, Equiv.symm_apply_apply]
  intro entry
  refine ⟨allEdges entry, ?_⟩
  rw [← inverse, Equiv.symm_apply_apply]

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

private def EntryInteraction (first second : CanonicalEdgeEntry base) : Prop :=
  ∃ different : first.1 ≠ second.1,
    ∃ context : EdgeContext hd positive Lambda Gamma tau
      ((definition55CanonicalIndexedComponentFamily base).pair first.1 second.1 different) initial,
      EdgeInteraction context first.2 second.2

private theorem entryInteraction_swap (first second : CanonicalEdgeEntry base) :
    EntryInteraction base hd positive Lambda Gamma tau initial first second →
      EntryInteraction base hd positive Lambda Gamma tau initial second first := by
  rintro ⟨different, context, interaction⟩
  refine ⟨different.symm, ?_⟩
  exact (exists_edgeInteraction_swap hd positive Lambda Gamma
    ((definition55CanonicalIndexedComponentFamily base).pair first.1 second.1 different)
    initial tau first.2 second.2).mp ⟨context, interaction⟩

private theorem entryInteraction_overlap (overlap : Definition510PossibleOverlap base) :
    EntryInteraction base hd positive Lambda Gamma tau initial
      (edgeEntry base overlap.firstEdge) (edgeEntry base overlap.secondEdge) ↔
      PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial := by
  constructor
  · rintro ⟨_different, context, interaction⟩
    exact ⟨context, interaction⟩
  · rintro ⟨context, interaction⟩
    exact ⟨definition55Canonical_componentIndicesOfOverlap_ne base overlap, context, interaction⟩

/-- The same complete original edge correspondence retains an arbitrary
selection of component labels on BOTH endpoints. -/
theorem exists_selectedComponentEdgeInteraction_iff_exists_selectedPossibleOverlap
    (selected : Definition55ComponentLabel (definition55AmbientComponentCount base) → Prop) :
    (∃ first second : Definition55ComponentLabel (definition55AmbientComponentCount base),
      selected first ∧ selected second ∧ ∃ different : first ≠ second,
      ∃ context : EdgeContext hd positive Lambda Gamma tau
          ((definition55CanonicalIndexedComponentFamily base).pair first second different) initial,
        ∃ (firstEdge : ((definition55CanonicalIndexedComponentFamily base).component first).data.incidence.Edge)
          (secondEdge : ((definition55CanonicalIndexedComponentFamily base).component second).data.incidence.Edge),
          EdgeInteraction context firstEdge secondEdge) ↔
      ∃ overlap : Definition510PossibleOverlap base,
        selected (definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily base) overlap.firstEdge) ∧
        selected (definition510Equation527ComponentIndexOfEdge (definition55CanonicalIndexedComponentFamily base) overlap.secondEdge) ∧
        PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial := by
  constructor
  · rintro ⟨first, second, firstSelected, secondSelected, different, context, firstEdge, secondEdge, interaction⟩
    obtain ⟨firstSource, firstEq⟩ := edgeEntry_surjective base ⟨first, firstEdge⟩
    obtain ⟨secondSource, secondEq⟩ := edgeEntry_surjective base ⟨second, secondEdge⟩
    have firstMember : selected (edgeEntry base firstSource).1 := by
      rw [firstEq]
      exact firstSelected
    have secondMember : selected (edgeEntry base secondSource).1 := by
      rw [secondEq]
      exact secondSelected
    have active : EntryInteraction base hd positive Lambda Gamma tau initial
        (edgeEntry base firstSource) (edgeEntry base secondSource) := by
      rw [firstEq, secondEq]
      exact ⟨different, context, interaction⟩
    have componentsDifferent : base.1.data.incidence.moleculeComponentOfEdge firstSource ≠
        base.1.data.incidence.moleculeComponentOfEdge secondSource := by
      intro equal
      apply active.choose
      exact congrArg (definition55CanonicalIndexedComponentFamily base).componentEquiv.symm equal
    obtain ⟨overlap, samePair, _unique⟩ :=
      existsUnique_definition510PossibleOverlap_of_differentComponents base firstSource secondSource componentsDifferent
    rcases Sym2.eq_iff.mp samePair with aligned | swapped
    · refine ⟨overlap, ?_, ?_, (entryInteraction_overlap base hd positive Lambda Gamma tau initial overlap).mp ?_⟩
      · simpa only [edgeEntry, aligned.1] using firstMember
      · simpa only [edgeEntry, aligned.2] using secondMember
      · simpa only [aligned.1, aligned.2] using active
    · have reverse := entryInteraction_swap base hd positive Lambda Gamma tau initial
        (edgeEntry base firstSource) (edgeEntry base secondSource) active
      refine ⟨overlap, ?_, ?_, (entryInteraction_overlap base hd positive Lambda Gamma tau initial overlap).mp ?_⟩
      · simpa only [edgeEntry, swapped.1] using secondMember
      · simpa only [edgeEntry, swapped.2] using firstMember
      · simpa only [swapped.1, swapped.2] using reverse
  · rintro ⟨overlap, firstSelected, secondSelected, interaction⟩
    obtain ⟨different, context, active⟩ :=
      (entryInteraction_overlap base hd positive Lambda Gamma tau initial overlap).mpr interaction
    exact ⟨_, _, firstSelected, secondSelected, different, context, _, _, active⟩

/-- Every genuine component-edge interaction is detected by an ORIGINAL
physically oriented possible overlap, and every original possible-overlap
event is such an interaction. Both directions hold for EVERY initial input,
including the neutral extension off component support. -/
theorem exists_componentEdgeInteraction_iff_exists_possibleOverlap :
    (∃ (first second : Definition55ComponentLabel (definition55AmbientComponentCount base))
        (different : first ≠ second),
      ∃ context : EdgeContext hd positive Lambda Gamma tau
          ((definition55CanonicalIndexedComponentFamily base).pair first second different) initial,
        ∃ (firstEdge : ((definition55CanonicalIndexedComponentFamily base).component first).data.incidence.Edge)
          (secondEdge : ((definition55CanonicalIndexedComponentFamily base).component second).data.incidence.Edge),
          EdgeInteraction context firstEdge secondEdge) ↔
      ∃ overlap : Definition510PossibleOverlap base,
        PossibleOverlapInteraction base hd positive Lambda Gamma tau overlap initial := by
  simpa only [true_and] using
    exists_selectedComponentEdgeInteraction_iff_exists_selectedPossibleOverlap
      base hd positive Lambda Gamma tau initial (fun _ => True)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
