module

public import Boltzmann.Molecule.OriginalUnionStarSource
public import Boltzmann.Molecule.ActualComplementVectorTransport

/-!
# The literal retained root basis for two original consumed masks


The consumed edges are the TOP edges of the union of the two ORIGINAL
actual masks, not the mask of the union of atom selections. Every original
class affected by either selection retains precisely its last high-to-low
bond. Overlapping affected classes contribute one root, on the duplicate-free
UnionClass carrier already used by the genuine original chain measure.

Together with every untouched original star and every original fixed edge,
these last bonds form an explicit bijective basis of the retained original
edges. Its inverse comes from the actual original-star partition, not a
cardinality comparison or an assumed support/measure identity. Original
free and isolated empty edges are retained. Empty unions are allowed.

This file proves geometry and literal coordinate readback only. Native
phase-volume transport, the union causal decoder and profile convergence
remain separate consumers; no new normalization is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.UnionRetainedRootBasis

open Classical
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.OriginalChainBranchResidual
open ActualMaskedBranchRemainder OriginalUnionClassMeasure OriginalUnionStarSource

noncomputable section

variable {M : RawIncidence}

/-- Literal TOP edges of the union of the two original masks. -/
def consumedTopEdges (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) : Finset M.Edge :=
  (actualConsumedMask hpath presentations first ∪
    actualConsumedMask hpath presentations second).image (branchTopEdge presentations)

theorem consumedTopEdges_eq_union (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) :
    consumedTopEdges hpath presentations first second =
      ActualComplementVectorTransport.consumedTopEdges hpath presentations first ∪
        ActualComplementVectorTransport.consumedTopEdges hpath presentations second := by
  exact Finset.image_union _ _

/-- The retained carrier consists of the same original edge identities. -/
abbrev RetainedVectorEdge (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) :=
  {edge : M.Edge // edge ∉ consumedTopEdges hpath presentations first second}

private theorem canonicalBond_class (hpath : M.LinePathWellFormed)
    (edgeClass : M.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment hpath edgeClass)) :
    M.maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges hpath edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment hpath edgeClass) bond.val).mp bond.property)
  exact (M.existsUnique_maximalOvSegment bond.val.val).unique
    (M.mem_maximalOvSegmentOf bond.val.val) member

private theorem consumed_original_bond (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (selection : Finset M.Atom) (edge : M.Edge)
    (member : edge ∈ ActualComplementVectorTransport.consumedTopEdges
      hpath presentations selection) :
    M.edgeForm edge = .bond ∧
      OriginalClassAffected hpath selection (M.maximalOvSegmentOf edge) := by
  obtain ⟨coordinate, marked, same⟩ := Finset.mem_image.mp member
  obtain ⟨⟨edgeClass, neighbor⟩, _, rfl⟩ := Finset.mem_image.mp marked
  have top := (neighborCoordinate_spec hpath presentations
    (canonicalOriginalSegment hpath edgeClass.val) neighbor).2.2
  change branchTopEdge presentations (neighborCoordinate hpath presentations
    (canonicalOriginalSegment hpath edgeClass.val) neighbor) = edge at same
  rw [top] at same
  have classEq := canonicalBond_class hpath edgeClass.val
    (upperBond (canonicalOriginalSegment hpath edgeClass.val) neighbor)
  rw [same] at classEq
  refine ⟨?_, ?_⟩
  · rw [← same]
    exact (upperBond (canonicalOriginalSegment hpath edgeClass.val) neighbor).val.property
  · rw [classEq]
    exact edgeClass.property

/-- No inherited nonbond edge, in particular no original fixed or empty
edge, is removed by the union mask. -/
theorem nonbond_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (edge : M.Edge)
    (nonbond : M.edgeForm edge ≠ .bond) :
    edge ∉ consumedTopEdges hpath presentations first second := by
  rw [consumedTopEdges_eq_union]
  intro member
  rcases Finset.mem_union.mp member with left | right
  · exact nonbond (consumed_original_bond hpath presentations first edge left).1
  · exact nonbond (consumed_original_bond hpath presentations second edge right).1

/-- Each class in the actual union retains exactly its last original bond.
An overlap is not a second root, and no class-alignment premise is supplied. -/
theorem affected_bond_retained_iff_last (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (edgeClass : UnionClass hpath first second)
    (index : Fin (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length) :
    (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) index).val.val ∉
        consumedTopEdges hpath presentations first second ↔
      index.val + 1 = (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length := by
  rw [consumedTopEdges_eq_union]
  constructor
  · intro retained
    rcases edgeClass.property with left | right
    · apply (ActualComplementVectorTransport.affected_bond_retained_iff_last
        hpath presentations first ⟨edgeClass.val, left⟩ index).mp
      exact fun member => retained (Finset.mem_union_left _ member)
    · apply (ActualComplementVectorTransport.affected_bond_retained_iff_last
        hpath presentations second ⟨edgeClass.val, right⟩ index).mp
      exact fun member => retained (Finset.mem_union_right _ member)
  · intro last member
    have avoid (selection : Finset M.Atom)
        (marked : (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) index).val.val ∈
          ActualComplementVectorTransport.consumedTopEdges hpath presentations selection) : False := by
      have affected := (consumed_original_bond hpath presentations selection _ marked).2
      rw [canonicalBond_class hpath edgeClass.val
        (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val) index)] at affected
      exact ((ActualComplementVectorTransport.affected_bond_retained_iff_last
        hpath presentations selection ⟨edgeClass.val, affected⟩ index).mpr last) marked
    rcases Finset.mem_union.mp member with left | right
    · exact avoid first left
    · exact avoid second right

/-- One last original bond for each duplicate-free union class. -/
def lastBond (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (first second : Finset M.Atom) (edgeClass : UnionClass hpath first second) :
    OriginalBond (canonicalOriginalSegment hpath edgeClass.val) :=
  bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)
    ⟨(bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1, by
      have positive := bondCount_positive hpath first second hacyclic edgeClass
      omega⟩

/-- Untouched original stars, one root per union class, and ALL fixed ends. -/
abbrev RootCoordinate (hpath : M.LinePathWellFormed) (first second : Finset M.Atom) :=
  (UnionUntouchedStar hpath first second ⊕ UnionClass hpath first second) ⊕
    Definition73FixedEdge M

private def fullBlockEquiv (hpath : M.LinePathWellFormed) (first second : Finset M.Atom) :
    UnionStarBlocks hpath first second ⊕ Definition73FixedEdge M ≃ M.Edge :=
  (Equiv.sumCongr (starBlockEquiv hpath first second)
    (Equiv.refl (Definition73FixedEdge M))).trans (definition73EdgeEquivStarSumFixed M).symm

private def rootIntoFull (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (first second : Finset M.Atom) : RootCoordinate hpath first second →
      UnionStarBlocks hpath first second ⊕ Definition73FixedEdge M
  | .inl (.inl untouched) => .inl (.inl untouched)
  | .inl (.inr edgeClass) => .inl (.inr ⟨edgeClass,
      lastBond hpath hacyclic first second edgeClass⟩)
  | .inr fixed => .inr fixed

private def fullToRoot (hpath : M.LinePathWellFormed) (first second : Finset M.Atom) :
    UnionStarBlocks hpath first second ⊕ Definition73FixedEdge M →
      RootCoordinate hpath first second
  | .inl (.inl untouched) => .inl (.inl untouched)
  | .inl (.inr bond) => .inl (.inr bond.1)
  | .inr fixed => .inr fixed

private theorem rootIntoFull_injective (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (first second : Finset M.Atom) :
    Function.Injective (rootIntoFull hpath hacyclic first second) := by
  have inverse : Function.LeftInverse (fullToRoot hpath first second)
      (rootIntoFull hpath hacyclic first second) := by
    rintro ((untouched | edgeClass) | fixed) <;> rfl
  exact inverse.injective

private theorem untouched_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (untouched : UnionUntouchedStar hpath first second) :
    untouched.val.val ∉ consumedTopEdges hpath presentations first second := by
  rw [consumedTopEdges_eq_union]
  intro member
  apply untouched.property
  rcases Finset.mem_union.mp member with left | right
  · have facts := consumed_original_bond hpath presentations first untouched.val.val left
    exact ⟨facts.1, Or.inl facts.2⟩
  · have facts := consumed_original_bond hpath presentations second untouched.val.val right
    exact ⟨facts.1, Or.inr facts.2⟩

private theorem lastBond_not_consumed (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (edgeClass : UnionClass hpath first second) :
    (lastBond hpath hacyclic first second edgeClass).val.val ∉
      consumedTopEdges hpath presentations first second := by
  unfold lastBond
  apply (affected_bond_retained_iff_last hpath presentations first second edgeClass _).mpr
  change (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1 + 1 = _
  have positive := bondCount_positive hpath first second hacyclic edgeClass
  omega

private theorem fixed_not_consumed (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (fixed : Definition73FixedEdge M) :
    fixed.val ∉ consumedTopEdges hpath presentations first second := by
  apply nonbond_not_consumed hpath presentations first second fixed.val
  have form := (M.mem_fixedEndEdges fixed.val).mp fixed.property
  rw [form]
  decide

private def rootBasisEdge (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    RootCoordinate hpath first second → RetainedVectorEdge hpath presentations first second
  | .inl (.inl untouched) => ⟨untouched.val.val,
      untouched_not_consumed hpath presentations first second untouched⟩
  | .inl (.inr edgeClass) => ⟨(lastBond hpath hacyclic first second edgeClass).val.val,
      lastBond_not_consumed hpath hacyclic presentations first second edgeClass⟩
  | .inr fixed => ⟨fixed.val, fixed_not_consumed hpath presentations first second fixed⟩

private theorem rootBasisEdge_value (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (coordinate : RootCoordinate hpath first second) :
    (rootBasisEdge hpath hacyclic presentations first second coordinate).val =
      fullBlockEquiv hpath first second (rootIntoFull hpath hacyclic first second coordinate) := by
  rcases coordinate with (untouched | edgeClass) | fixed <;> rfl

private theorem rootBasisEdge_bijective (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    Function.Bijective (rootBasisEdge hpath hacyclic presentations first second) := by
  constructor
  · intro left right same
    apply rootIntoFull_injective hpath hacyclic first second
    apply (fullBlockEquiv hpath first second).injective
    simpa only [rootBasisEdge_value] using congrArg Subtype.val same
  · intro retained
    obtain ⟨entry, same⟩ := (fullBlockEquiv hpath first second).surjective retained.val
    rcases entry with (untouched | ⟨edgeClass, bond⟩) | fixed
    · exact ⟨.inl (.inl untouched), Subtype.ext same⟩
    · have bondValue : bond.val.val = retained.val := same
      have bondRetained : bond.val.val ∉ consumedTopEdges hpath presentations first second := by
        rw [bondValue]
        exact retained.property
      have bondLast : bond = lastBond hpath hacyclic first second edgeClass := by
        obtain ⟨index, rfl⟩ :=
          (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val)).surjective bond
        have last := (affected_bond_retained_iff_last hpath presentations first second
          edgeClass index).mp bondRetained
        apply congrArg (bondIndexEquiv (canonicalOriginalSegment hpath edgeClass.val))
        apply Fin.ext
        change index.val =
          (bondEdgesHighToLow (canonicalOriginalSegment hpath edgeClass.val)).length - 1
        omega
      refine ⟨.inl (.inr edgeClass), Subtype.ext ?_⟩
      change (lastBond hpath hacyclic first second edgeClass).val.val = retained.val
      rw [← bondLast]
      exact bondValue
    · exact ⟨.inr fixed, Subtype.ext same⟩

/-- Exact original retained basis, including untouched/fixed/empty edges
and one actual last bond for each class affected by either selection. -/
def rootCoordinateEquiv (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily) (first second : Finset M.Atom) :
    RootCoordinate hpath first second ≃ RetainedVectorEdge hpath presentations first second :=
  Equiv.ofBijective (rootBasisEdge hpath hacyclic presentations first second)
    (rootBasisEdge_bijective hpath hacyclic presentations first second)

theorem rootCoordinateEquiv_untouched (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (untouched : UnionUntouchedStar hpath first second) :
    (rootCoordinateEquiv hpath hacyclic presentations first second
      (.inl (.inl untouched))).val = untouched.val.val := rfl

theorem rootCoordinateEquiv_class (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (edgeClass : UnionClass hpath first second) :
    (rootCoordinateEquiv hpath hacyclic presentations first second
      (.inl (.inr edgeClass))).val = (lastBond hpath hacyclic first second edgeClass).val.val := rfl

theorem rootCoordinateEquiv_fixed (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (first second : Finset M.Atom) (fixed : Definition73FixedEdge M) :
    (rootCoordinateEquiv hpath hacyclic presentations first second (.inr fixed)).val = fixed.val := rfl

end

end Boltzmann.Molecule.UnionRetainedRootBasis
