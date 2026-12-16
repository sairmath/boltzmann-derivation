module

public import Boltzmann.Molecule.Section14OriginalBinarySplit
public import Boltzmann.Molecule.AllLineAtomPrefixOriginalBoundsMolecule

/-!
# Proposition 14.4: actual descendants in the existing prefix molecule

The two child selections are closed under the ORIGINAL descendant relation.
Original bonds between selected atoms survive in the existing all-line
prefix, and its descendant paths are exactly the original paths. In
particular a nonempty child prefix has every atom below its actual child.
The original empty spectator lines are still present at this step.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

namespace LabeledMolecule

/-- Membership retains the actual child, with an empty set for an absent branch. -/
theorem section14OriginalChildDescendants_mem (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) (atom : M.data.incidence.Atom) :
    atom ∈ M.section14OriginalChildDescendants root presentation slot ↔
      ∃ child, M.section14OriginalChildAtSlot root presentation slot = some child ∧
        M.data.incidence.IsDescendant atom child := by
  unfold section14OriginalChildDescendants
  cases equation : M.section14OriginalChildAtSlot root presentation slot with
  | none => simp
  | some child => simp

/-- The actual child branch is closed under original descendants. -/
theorem section14OriginalChildDescendants_closed (M : LabeledMolecule)
    (root : M.data.incidence.Atom)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation root)
    (slot : Fin 2) {ancestor descendant : M.data.incidence.Atom}
    (member : ancestor ∈ M.section14OriginalChildDescendants root presentation slot)
    (below : M.data.incidence.IsDescendant descendant ancestor) :
    descendant ∈ M.section14OriginalChildDescendants root presentation slot := by
  obtain ⟨child, occupied, path⟩ :=
    (M.section14OriginalChildDescendants_mem root presentation slot ancestor).mp member
  exact (M.section14OriginalChildDescendants_mem root presentation slot descendant).mpr
    ⟨child, occupied, RawIncidence.IsDescendant.trans M.data.incidence below path⟩

end LabeledMolecule

namespace MoleculeData

/-- Every original parent bond between retained atoms survives with its
original orientation; conversely every target parent is original. -/
theorem section14_prefix_parent_iff (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (parent child : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).Parent
      (data.allLineAtomPrefixAtomEquivIdentity selected parent)
      (data.allLineAtomPrefixAtomEquivIdentity selected child) ↔
        data.incidence.Parent parent.1 child.1 := by
  constructor
  · intro relation
    simpa only [Equiv.symm_apply_apply] using
      data.allLineAtomPrefixRawIncidence_parent_decode selected _ _ relation
  · rintro ⟨edge, via⟩
    obtain ⟨bottom, top, bottomAtom, bottomSide, bottomEdge, topAtom, topSide, topEdge⟩ :=
      data.incidence.exists_ports_of_parentVia via
    let retained : RetainedSubmoleculeEdge data selected :=
      ⟨edge, bottom, bottomEdge, bottomAtom ▸ parent.2⟩
    have internal : BondInternalToAtomSubmolecule data selected edge := by
      refine ⟨via.1, ?_⟩
      intro port member
      have atEdge : data.incidence.portEdge port = edge :=
        (data.incidence.mem_portsOfEdge edge port).mp member
      cases side : data.incidence.portSide port with
      | bottom =>
          have equal := hWF.linePathWellFormed.eq_port_of_same_edge_on_side
            (atEdge.trans bottomEdge.symm) side bottomSide
          simpa only [equal, bottomAtom] using parent.2
      | top =>
          have equal := hWF.linePathWellFormed.eq_port_of_same_edge_on_side
            (atEdge.trans topEdge.symm) side topSide
          simpa only [equal, topAtom] using child.2
    refine ⟨data.allLineAtomPrefixEdgeEquivIdentity selected (.inl retained), ?_, ?_, ?_⟩
    · rw [data.allLineAtomPrefixRawIncidence_edgeForm_naming]
      exact (data.allLineAtomPrefixEdgeForm_retained selected retained).unique
        (.internalBond internal)
    · exact (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff
        selected parent .bottom retained).mpr via.2.1
    · exact (data.allLineAtomPrefixRawIncidence_edgeAtAtomOnSide_iff
        selected child .top retained).mpr via.2.2

/-- Descendant paths inside the actual closed prefix are precisely the
original paths, without assuming a target path or a target certificate. -/
theorem section14_prefix_descendant_iff (data : MoleculeData) (hWF : data.WellFormed)
    (selected : AtomSubmolecule data)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected)
    (descendant ancestor : RetainedSubmoleculeAtom data selected) :
    (data.allLineAtomPrefixRawIncidence selected).IsDescendant
      (data.allLineAtomPrefixAtomEquivIdentity selected descendant)
      (data.allLineAtomPrefixAtomEquivIdentity selected ancestor) ↔
        data.incidence.IsDescendant descendant.1 ancestor.1 := by
  constructor
  · intro path
    have lifted := path.lift
      (fun atom => ((data.allLineAtomPrefixAtomEquivIdentity selected).symm atom).1)
      (fun parent child relation =>
        data.allLineAtomPrefixRawIncidence_parent_decode selected parent child relation)
    simpa only [Function.onFun, RawIncidence.IsDescendant, Equiv.symm_apply_apply] using lifted
  · intro path
    have liftPath : ∀ (atom : data.incidence.Atom)
        (path : data.incidence.IsDescendant atom ancestor.1),
        (data.allLineAtomPrefixRawIncidence selected).IsDescendant
          (data.allLineAtomPrefixAtomEquivIdentity selected ⟨atom, closed ancestor.2 path⟩)
          (data.allLineAtomPrefixAtomEquivIdentity selected ancestor) := by
      intro atom path
      induction path with
      | refl => exact Relation.ReflTransGen.refl
      | @tail previous atom previousPath step ih =>
          exact Relation.ReflTransGen.tail ih
            ((data.section14_prefix_parent_iff hWF selected
              ⟨previous, closed ancestor.2 previousPath⟩
              ⟨atom, closed ancestor.2 (Relation.ReflTransGen.tail previousPath step)⟩).mpr step)
    exact liftPath descendant.1 path

/-- In the existing prefix selected by an actual child's descendants,
the named child is an actual root of ALL target atoms. Empty spectator
lines are retained and are not counted as descendant atoms. -/
theorem section14_descendant_prefix_allDescendants (data : MoleculeData)
    (hWF : data.WellFormed) (child : data.incidence.Atom) :
    (data.allLineAtomPrefixRawIncidence (data.incidence.descendantsOf child)).descendantsOf
      (data.allLineAtomPrefixAtomEquivIdentity (data.incidence.descendantsOf child)
        ⟨child, data.incidence.self_mem_descendantsOf child⟩) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro atom
  obtain ⟨retained, rfl⟩ :=
    (data.allLineAtomPrefixAtomEquivIdentity (data.incidence.descendantsOf child)).surjective atom
  apply ((data.allLineAtomPrefixRawIncidence (data.incidence.descendantsOf child)).mem_descendantsOf _ _).mpr
  apply (data.section14_prefix_descendant_iff hWF (data.incidence.descendantsOf child) ?_
    retained ⟨child, data.incidence.self_mem_descendantsOf child⟩).mpr
  · exact (data.incidence.mem_descendantsOf child retained.1).mp retained.2
  · intro ancestor descendant member below
    exact (data.incidence.mem_descendantsOf child descendant).mpr
      (RawIncidence.IsDescendant.trans data.incidence below ((data.incidence.mem_descendantsOf child ancestor).mp member))

end MoleculeData
end
end Boltzmann.Molecule
