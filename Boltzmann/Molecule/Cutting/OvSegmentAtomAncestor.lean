module

public import Boltzmann.Molecule.Cutting.OvSegmentIndexedEndpoints

/-!
# Genuine original parent chains along the ordered segment atoms

The high-to-low atom order follows parent to child. Each adjacent step is
witnessed by the same original bond at the matching index, using the proved
joint-list endpoint identities. Longer strict index intervals concatenate
these actual original parent steps into a nonempty chain.

Counts justify only the index bounds. They never supply adjacency. Original
acyclicity rules out reverse chains, including paths which might leave and
reenter this segment. The result does not assume any cut-output acyclicity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.AtomAncestor

noncomputable section

variable {M : RawIncidence}

private theorem transGen_of_adjacent_fin {α : Type*} {count : ℕ}
    (relation : α → α → Prop) (values : Fin (count + 1) → α)
    (adjacent : ∀ index : Fin count, relation (values index.castSucc) (values index.succ))
    (first last : Fin (count + 1)) (ordered : first.val < last.val) :
    Relation.TransGen relation (values first) (values last) := by
  have reach : ∀ endpoint : ℕ, ∀ bounded : endpoint < count + 1,
      first.val < endpoint →
      Relation.TransGen relation (values first) (values ⟨endpoint, bounded⟩) := by
    intro endpoint
    induction endpoint with
    | zero =>
        intro _ impossible
        omega
    | succ previous ih =>
        intro bounded ordered
        have previousBound : previous < count := by omega
        let bond : Fin count := ⟨previous, previousBound⟩
        change Relation.TransGen relation (values first) (values bond.succ)
        by_cases equal : first.val = previous
        · have firstEq : first = bond.castSucc := Fin.ext equal
          simpa only [firstEq] using Relation.TransGen.single (adjacent bond)
        · have earlier : first.val < previous := by omega
          exact (ih (by omega) earlier).tail (adjacent bond)
  exact reach last.val last.isLt ordered

/-- Exact adjacency retains the original bond witness and original atoms. -/
theorem parentVia_atomBondCountIndex_adjacent
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (index : Fin (bondEdgesHighToLow segment).length) :
    M.ParentVia (bondIndexEquiv segment index).val.val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index.castSucc).val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index.succ).val := by
  have original := hpath.bondOrientation.parentVia_endpoints
    (bondIndexEquiv segment index).val
  rw [parentAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
    hpath hacyclic segment hmax nonemptyAtoms index,
    childAtom_bondIndexEquiv_eq_atomBondCountIndexEquiv
      hpath hacyclic segment hmax nonemptyAtoms index] at original
  exact original

/-- The actual indexed adjacency is an original parent-to-child step. -/
theorem parent_atomBondCountIndex_adjacent
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (index : Fin (bondEdgesHighToLow segment).length) :
    M.Parent
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index.castSucc).val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index.succ).val :=
  ⟨(bondIndexEquiv segment index).val.val,
    parentVia_atomBondCountIndex_adjacent hpath hacyclic segment hmax nonemptyAtoms index⟩

/-- Skipping intermediate atoms preserves a genuine nonempty original
parent chain, rather than merely the numerical order of the endpoints. -/
theorem transGen_parent_atomBondCountIndex_of_lt
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (first last : Fin ((bondEdgesHighToLow segment).length + 1))
    (ordered : first.val < last.val) :
    Relation.TransGen M.Parent
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms first).val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms last).val :=
  transGen_of_adjacent_fin M.Parent
    (fun index => (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms index).val)
    (parent_atomBondCountIndex_adjacent hpath hacyclic segment hmax nonemptyAtoms)
    first last ordered

/-- Among these original atoms the numerical order characterizes every
strict original parent path, even if that path leaves the segment. -/
theorem transGen_parent_atomBondCountIndex_iff_lt
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (first last : Fin ((bondEdgesHighToLow segment).length + 1)) :
    Relation.TransGen M.Parent
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms first).val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms last).val ↔
      first.val < last.val := by
  constructor
  · intro path
    by_contra notOrdered
    by_cases equal : first.val = last.val
    · have same : first = last := Fin.ext equal
      subst last
      exact hacyclic _ path
    · have reverseOrder : last.val < first.val := by omega
      have reversePath := transGen_parent_atomBondCountIndex_of_lt
        hpath hacyclic segment hmax nonemptyAtoms last first reverseOrder
      exact hacyclic _ (path.trans reversePath)
  · exact transGen_parent_atomBondCountIndex_of_lt
      hpath hacyclic segment hmax nonemptyAtoms first last

/-- The source-facing strict order reverses the index arguments:
the lower/later atom precedes its upper/earlier ancestor. -/
theorem precedes_atomBondCountIndex_iff
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (lower upper : Fin ((bondEdgesHighToLow segment).length + 1)) :
    M.Precedes
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms lower).val
      (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms upper).val ↔
      upper.val < lower.val :=
  transGen_parent_atomBondCountIndex_iff_lt
    hpath hacyclic segment hmax nonemptyAtoms upper lower

end

end Boltzmann.Molecule.RawIncidence.OvSegment.AtomAncestor
