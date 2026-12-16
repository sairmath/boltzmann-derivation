module

public import Boltzmann.Molecule.Cutting.Prop1215AttachedLowerForest

/-!
# Closure and particle-line return for one-boundary lower neighbours

When every original lower component attached to J has at most one boundary
bond to W, adding those components cannot lead from J to another middle
component. Every particle line that meets the added part and W also meets
J, because its original exit bond must return there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- A lower atom adjacent to J lies in an original component attached to J. -/
theorem q1215_attached_lower_neighbor (hbond : M.BondOrientationWellFormed)
    (D J : Finset M.Atom) {a b : M.Atom} (aJ : a ∈ J) (bD : b ∈ D)
    (adjacent : M.BondAdjacent a b) : b ∈ q1215AttachedLowerPart hbond D J := by
  let c := M.atomBondComponent D ⟨b, bD⟩
  have bComp : b ∈ M.componentOfClass D c := (M.mem_componentOfClass D c b).mpr ⟨bD, rfl⟩
  apply (q1215_mem_attached_lower_part hbond D J b).mpr
  refine ⟨c, ?_, bComp⟩
  rcases adjacent with ⟨edge, via⟩ | ⟨edge, via⟩
  · let e : M.BondEdge := ⟨edge, via.1⟩
    exact ⟨e, (M.ud_mem_udBondsBetween hbond _ J e).mpr (Or.inr
      ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ aJ, (hbond.eq_childAtom_of_parentVia via) ▸ bComp⟩)⟩
  · let e : M.BondEdge := ⟨edge, via.1⟩
    exact ⟨e, (M.ud_mem_udBondsBetween hbond _ J e).mpr (Or.inl
      ⟨(hbond.eq_parentAtom_of_parentVia via) ▸ bComp, (hbond.eq_childAtom_of_parentVia via) ▸ aJ⟩)⟩

/-- The original middle component plus its one-boundary lower neighbours
is closed under bonds within the lower-or-middle carrier. -/
theorem q1215_attached_lower_union_closed
    (hbond : M.BondOrientationWellFormed) (D I J W : Finset M.Atom)
    (disjoint : Disjoint D W) (middle : I ⊆ W) (inside : J ⊆ I)
    (closedJ : ∀ a ∈ J, ∀ b ∈ I, M.BondAdjacent a b → b ∈ J)
    (one : ∀ c : M.BondComponent D,
      (M.udBondsBetween hbond (M.componentOfClass D c) J).Nonempty →
      (M.udBondsBetween hbond (M.componentOfClass D c) W).card ≤ 1) :
    ∀ a ∈ q1215AttachedLowerPart hbond D J ∪ J,
      ∀ b ∈ D ∪ I, M.BondAdjacent a b → b ∈ q1215AttachedLowerPart hbond D J ∪ J := by
  intro a member b inCarrier adjacent
  rcases Finset.mem_union.mp member with added | aJ
  · rcases Finset.mem_union.mp inCarrier with bD | bI
    · exact Finset.mem_union_left _ (q1215_attached_lower_part_closed hbond D J a added b bD adjacent)
    · apply Finset.mem_union_right
      rcases adjacent with ⟨edge, via⟩ | ⟨edge, via⟩
      · let e : M.BondEdge := ⟨edge, via.1⟩
        have result := q1215_attached_lower_boundary_returns_child hbond D J W disjoint
          (Finset.Subset.trans inside middle) one e
          ((hbond.eq_parentAtom_of_parentVia via) ▸ added)
          ((hbond.eq_childAtom_of_parentVia via) ▸ middle bI)
        exact (hbond.eq_childAtom_of_parentVia via) ▸ result
      · let e : M.BondEdge := ⟨edge, via.1⟩
        have result := q1215_attached_lower_boundary_returns hbond D J W disjoint
          (Finset.Subset.trans inside middle) one e
          ((hbond.eq_childAtom_of_parentVia via) ▸ added)
          ((hbond.eq_parentAtom_of_parentVia via) ▸ middle bI)
        exact (hbond.eq_parentAtom_of_parentVia via) ▸ result
  · rcases Finset.mem_union.mp inCarrier with bD | bI
    · exact Finset.mem_union_left _ (q1215_attached_lower_neighbor hbond D J aJ bD adjacent)
    · exact Finset.mem_union_right _ (closedJ a aJ b bI adjacent)

/-- A line meeting one-boundary original lower neighbours and the target
must itself meet the middle component to which those neighbours attach. -/
theorem q1215_actual_attached_lower_line_returns
    {data : LayerData M} (R : data.Refinement)
    (path : M.LinePathWellFormed) (hbond : M.BondOrientationWellFormed) (empty : R.deleted = ∅)
    (ordered : ∀ a b : M.Atom, M.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.bounds) (loHi : lower.Lt upper)
    (J : Finset M.Atom) (inside : J ⊆ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)
    (one : ∀ c : M.BondComponent (R.atomsAtThin lower),
      (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c) J).Nonempty →
      (M.udBondsBetween hbond (M.componentOfClass (R.atomsAtThin lower) c)
        (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)).card ≤ 1)
    (p : M.Line) (meetsAdded : M.LineIntersectsAtomSet
      (q1215AttachedLowerPart hbond (R.atomsAtThin lower) J) p)
    (meetsTarget : M.LineIntersectsAtomSet (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) p) :
    M.LineIntersectsAtomSet J p := by
  have disjoint : Disjoint (R.atomsAtThin lower) (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) := by
    apply Finset.disjoint_left.mpr
    intro a atLower target
    have thin := ((R.mem_atomsAtThin lower a).mp atLower).2
    have strict : lower.Lt (R.thinLayer a) := by
      rcases Finset.mem_union.mp target with atUpper | middle
      · rw [((R.mem_atomsAtThin upper a).mp atUpper).2]
        exact loHi
      · exact ((R.mem_atomsThinIoo lower upper a).mp middle).2.1
    rw [thin] at strict
    exact ThinLayer.lt_irrefl lower strict
  obtain ⟨a, added, onLine⟩ := meetsAdded
  obtain ⟨c, attached, aComp⟩ := (q1215_mem_attached_lower_part hbond (R.atomsAtThin lower) J a).mp added
  obtain ⟨e, owner, child, parent⟩ := q1215_actual_lower_component_line_exit R path hbond empty ordered
    lower upper loHi c p ⟨a, aComp, onLine⟩ meetsTarget
  have childAdded := (q1215_mem_attached_lower_part hbond (R.atomsAtThin lower) J _).mpr ⟨c, attached, child⟩
  have parentJ := q1215_attached_lower_boundary_returns hbond (R.atomsAtThin lower) J
    (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) disjoint inside one e childAdded parent
  refine ⟨hbond.parentAtom e, parentJ, ?_⟩
  rw [← owner]
  exact (M.parentVia_atomsOnLine (hbond.parentVia_endpoints e)).1

end Boltzmann.Molecule.RawIncidence
