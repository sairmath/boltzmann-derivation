module

public import Boltzmann.Molecule.Cutting.Prop1215OneBoundaryLineOwner
public import Boltzmann.Molecule.Cutting.ForestUnion

/-!
# Original lower components attached to one middle component

This auxiliary union keeps the original lower component decomposition.
It is used only to exclude the case where every neighbour of a selected
middle component has at most one boundary bond. It is not a replacement
for either the original lower layer or the final lower part.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- The union of original D components with a boundary bond to J. -/
noncomputable def q1215AttachedLowerPart (hbond : M.BondOrientationWellFormed)
    (D J : Finset M.Atom) : Finset M.Atom :=
  ((Finset.univ : Finset (M.BondComponent D)).filter
    (fun c => (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty)).biUnion
      (M.componentOfClass D)

/-- Membership records the original component and its actual boundary. -/
theorem q1215_mem_attached_lower_part (hbond : M.BondOrientationWellFormed)
    (D J : Finset M.Atom) (a : M.Atom) :
    a ∈ q1215AttachedLowerPart hbond D J ↔
      ∃ c : M.BondComponent D, (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty ∧
        a ∈ M.componentOfClass D c := by
  simp [q1215AttachedLowerPart]

/-- The auxiliary union contains only original lower atoms. -/
theorem q1215_attached_lower_part_subset (hbond : M.BondOrientationWellFormed)
    (D J : Finset M.Atom) : q1215AttachedLowerPart hbond D J ⊆ D := by
  intro a member
  obtain ⟨c, _, inside⟩ := (q1215_mem_attached_lower_part hbond D J a).mp member
  exact M.componentOfClass_subset D c inside

/-- The auxiliary union retains each selected original lower component whole. -/
theorem q1215_attached_lower_part_closed (hbond : M.BondOrientationWellFormed)
    (D J : Finset M.Atom) : ∀ a ∈ q1215AttachedLowerPart hbond D J,
      ∀ b ∈ D, M.BondAdjacent a b → b ∈ q1215AttachedLowerPart hbond D J := by
  intro a member b bD adjacent
  obtain ⟨c, boundary, inside⟩ := (q1215_mem_attached_lower_part hbond D J a).mp member
  obtain ⟨aD, aClass⟩ := (M.mem_componentOfClass D c a).mp inside
  exact (q1215_mem_attached_lower_part hbond D J b).mpr ⟨c, boundary,
    (M.mem_componentOfClass D c b).mpr ⟨bD,
      ((M.bondComponentMk_eq_iff D ⟨b, bD⟩ ⟨a, aD⟩).mpr
        (Relation.EqvGen.rel _ _ (M.bondAdjacent_symm adjacent))).trans aClass⟩⟩

private theorem boundary_mono (hbond : M.BondOrientationWellFormed)
    {H J W : Finset M.Atom} (inside : J ⊆ W) :
    M.udBondsBetween hbond H J ⊆ M.udBondsBetween hbond H W := by
  intro e member
  rcases (M.ud_mem_udBondsBetween hbond H J e).mp member with ⟨parent, child⟩ | ⟨parent, child⟩
  · exact (M.ud_mem_udBondsBetween hbond H W e).mpr (Or.inl ⟨parent, inside child⟩)
  · exact (M.ud_mem_udBondsBetween hbond H W e).mpr (Or.inr ⟨inside parent, child⟩)

/-- Under a one-boundary hypothesis for its original lower neighbours,
every bond from the auxiliary union to W ends in J. -/
theorem q1215_attached_lower_boundary_returns
    (hbond : M.BondOrientationWellFormed) (D J W : Finset M.Atom)
    (disjoint : Disjoint D W) (inside : J ⊆ W)
    (one : ∀ c : M.BondComponent D,
      (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty →
      (M.udBondsBetween hbond (M.componentOfClass D c) W).card ≤ 1)
    (e : M.BondEdge) (child : hbond.childAtom e ∈ q1215AttachedLowerPart hbond D J)
    (parent : hbond.parentAtom e ∈ W) : hbond.parentAtom e ∈ J := by
  obtain ⟨c, attached, childComp⟩ := (q1215_mem_attached_lower_part hbond D J _).mp child
  obtain ⟨f, fBoundary⟩ := attached
  have eBoundary := (M.ud_mem_udBondsBetween hbond _ W e).mpr (Or.inr ⟨parent, childComp⟩)
  have equal := Finset.card_le_one.mp (one c ⟨f, fBoundary⟩) e eBoundary f
    (boundary_mono hbond inside fBoundary)
  rw [← equal] at fBoundary
  rcases (M.ud_mem_udBondsBetween hbond _ J e).mp fBoundary with ⟨parentComp, _⟩ | ⟨parentJ, _⟩
  · exact False.elim (Finset.disjoint_left.mp disjoint (M.componentOfClass_subset D c parentComp) parent)
  · exact parentJ

/-- The same return property for the opposite orientation. -/
theorem q1215_attached_lower_boundary_returns_child
    (hbond : M.BondOrientationWellFormed) (D J W : Finset M.Atom)
    (disjoint : Disjoint D W) (inside : J ⊆ W)
    (one : ∀ c : M.BondComponent D,
      (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty →
      (M.udBondsBetween hbond (M.componentOfClass D c) W).card ≤ 1)
    (e : M.BondEdge) (parent : hbond.parentAtom e ∈ q1215AttachedLowerPart hbond D J)
    (child : hbond.childAtom e ∈ W) : hbond.childAtom e ∈ J := by
  obtain ⟨c, attached, parentComp⟩ := (q1215_mem_attached_lower_part hbond D J _).mp parent
  obtain ⟨f, fBoundary⟩ := attached
  have eBoundary := (M.ud_mem_udBondsBetween hbond _ W e).mpr (Or.inl ⟨parentComp, child⟩)
  have equal := Finset.card_le_one.mp (one c ⟨f, fBoundary⟩) e eBoundary f
    (boundary_mono hbond inside fBoundary)
  rw [← equal] at fBoundary
  rcases (M.ud_mem_udBondsBetween hbond _ J e).mp fBoundary with ⟨_, childJ⟩ | ⟨_, childComp⟩
  · exact childJ
  · exact False.elim (Finset.disjoint_left.mp disjoint (M.componentOfClass_subset D c childComp) child)

/-- Attaching only original lower components with at most one boundary
bond to the middle forest preserves the forest. -/
theorem q1215_attached_lower_union_forest
    (hbond : M.BondOrientationWellFormed) (D J W : Finset M.Atom)
    (disjoint : Disjoint D W) (inside : J ⊆ W)
    (forestD : M.IsForestIn hbond D) (forestJ : M.IsForestIn hbond J)
    (one : ∀ c : M.BondComponent D,
      (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty →
      (M.udBondsBetween hbond (M.componentOfClass D c) W).card ≤ 1) :
    M.IsForestIn hbond (q1215AttachedLowerPart hbond D J ∪ J) := by
  let A := q1215AttachedLowerPart hbond D J
  have subset : A ⊆ D := q1215_attached_lower_part_subset hbond D J
  have apart : Disjoint A J := disjoint.mono subset inside
  apply M.forestUnion_isForestIn hbond apart (M.opt1_isForestIn_of_subset hbond subset forestD) forestJ
  intro e eBoundary f fBoundary eSide fSide joined
  obtain ⟨c, attached, eComp⟩ := (q1215_mem_attached_lower_part hbond D J _).mp eSide
  have inD := M.forestUnion_sameBondComponentWithin_mono subset joined
  obtain ⟨eD, eClass⟩ := (M.mem_componentOfClass D c _).mp eComp
  have fComp := (M.mem_componentOfClass D c _).mpr ⟨subset fSide,
    ((M.bondComponentMk_eq_iff D _ _).mpr (Relation.EqvGen.symm _ _ inD)).trans eClass⟩
  have boundary (b : M.BondEdge) (member : b ∈ M.forestUnionCrossing hbond A J)
      (side : M.forestUnionSideAtom hbond A b ∈ M.componentOfClass D c) :
      b ∈ M.udBondsBetween hbond (M.componentOfClass D c) W := by
    rcases (M.forestUnion_mem_crossing_iff hbond apart b).mp member with ⟨parent, child⟩ | ⟨parent, child⟩
    · rw [M.forestUnion_sideAtom_of_mem hbond A parent] at side
      exact (M.ud_mem_udBondsBetween hbond _ W b).mpr (Or.inl ⟨side, inside child⟩)
    · rw [M.forestUnion_sideAtom_of_not_mem hbond A (Finset.disjoint_right.mp apart parent)] at side
      exact (M.ud_mem_udBondsBetween hbond _ W b).mpr (Or.inr ⟨inside parent, side⟩)
  exact Finset.card_le_one.mp (one c attached) e (boundary e eBoundary eComp) f (boundary f fBoundary fComp)

end Boltzmann.Molecule.RawIncidence
