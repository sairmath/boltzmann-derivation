module

public import Boltzmann.Molecule.Section14DescendantSubmoleculeTree
public import Boltzmann.HardSphere.SingleLayerRerooting

/-!
# Proposition 14.4: the original child bond determines the child root

The actual parent bond becomes a free top end in the standalone descendant
branch. Its original line is assigned root label one and the root sentinel
using the existing rerooting operation. The intrinsic root atom of this
labeled molecule is proved to be the original child. Incidence, original
atom layers, start layers and initial links are kept by that operation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantRootedMolecule
open Classical
open Section14DescendantSubmolecule
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed)
    (parent child : source.incidence.Atom) (edge : source.incidence.Edge)
    (via : source.incidence.ParentVia edge parent child)

private def retained : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child) := by
  refine ⟨edge, ?_⟩
  obtain ⟨port, atAtom, _, atEdge⟩ := (source.incidence.edgeAtAtomOnSide_iff _ _ _).mp via.2.2
  exact ⟨port, atEdge, atAtom ▸ source.incidence.self_mem_descendantsOf child⟩

/-- The actual original parent bond as an edge of the standalone child. -/
def rootEdge : (molecule source hWF child).incidence.Edge :=
  edgeEquiv source hWF child (retained source parent child edge via)

/-- The incoming parent is outside the child's descendant set, so its
original bond becomes exactly a free end in the child molecule. -/
theorem rootEdge_form : (molecule source hWF child).incidence.edgeForm
    (rootEdge source hWF parent child edge via) = .nonemptyEnd .free := by
  have outside : parent ∉ source.incidence.descendantsOf child := by
    intro member
    have below := (source.incidence.mem_descendantsOf child parent).mp member
    exact hWF.parentAcyclic parent (Relation.TransGen.head' ⟨edge, via⟩ below)
  obtain ⟨bottom, top, bottomAtom, _, bottomEdge, topAtom, _, topEdge⟩ :=
    source.incidence.exists_ports_of_parentVia via
  have crossing : BondCrossesAtomSubmolecule source (source.incidence.descendantsOf child) edge :=
    ⟨via.1,
      ⟨top, (source.incidence.mem_portsOfEdge edge top).mpr topEdge,
        topAtom ▸ source.incidence.self_mem_descendantsOf child⟩,
      ⟨bottom, (source.incidence.mem_portsOfEdge edge bottom).mpr bottomEdge, bottomAtom ▸ outside⟩⟩
  exact (edgeForm source hWF child (retained source parent child edge via)).unique
    (.crossingBond crossing)

private theorem rootEdge_incidence : (molecule source hWF child).incidence.EdgeAtAtomOnSide
    (root source hWF child) .top (rootEdge source hWF parent child edge via) :=
  (edgeAt_iff source hWF child ⟨child, source.incidence.self_mem_descendantsOf child⟩ .top
    (retained source parent child edge via)).mpr via.2.2

/-- The new root edge is an actual top end of the actual child branch. -/
theorem rootEdge_isTopEnd : (molecule source hWF child).incidence.IsTopEnd
    (rootEdge source hWF parent child edge via) := by
  let N := (molecule source hWF child).incidence
  obtain ⟨port, _, side, atEdge⟩ := (N.edgeAtAtomOnSide_iff _ _ _).mp
    (rootEdge_incidence source hWF parent child edge via)
  apply (N.isTopEnd_iff _).mpr
  exact ⟨(N.mem_endEdges _).mpr (Or.inl (rootEdge_form source hWF parent child edge via)),
    Or.inr ⟨port, (N.mem_portsOfEdge _ _).mpr atEdge, side⟩⟩

/-- The child root is the literal particle line of the original crossing bond. -/
def rootLine : (molecule source hWF child).incidence.Line :=
  (molecule source hWF child).incidence.lineOfEdge (rootEdge source hWF parent child edge via)

private def labels : LineLabeling (molecule source hWF child).incidence ℕ where
  toEmbedding :=
    { toFun := fun line => if line = rootLine source hWF parent child edge via then 1 else line.val.val + 2
      inj' := by
        intro first second equal
        by_cases firstRoot : first = rootLine source hWF parent child edge via
        · by_cases secondRoot : second = rootLine source hWF parent child edge via
          · exact firstRoot.trans secondRoot.symm
          · simp only [firstRoot, secondRoot, ite_true, ite_false] at equal
            omega
        · by_cases secondRoot : second = rootLine source hWF parent child edge via
          · simp only [firstRoot, secondRoot, ite_true, ite_false] at equal
            omega
          · simp only [firstRoot, secondRoot, ite_false] at equal
            apply Identity.equivFin.injective
            apply Fin.ext
            exact Nat.add_right_cancel equal }

private theorem label_one (line : (molecule source hWF child).incidence.Line) :
    labels source hWF parent child edge via line = 1 ↔
      line = rootLine source hWF parent child edge via := by
  change (if line = rootLine source hWF parent child edge via then 1 else line.val.val + 2) = 1 ↔ _
  by_cases equal : line = rootLine source hWF parent child edge via
  · simp only [equal, ite_true, iff_self]
  · rw [ite_eq_right equal]
    constructor
    · intro impossible
      omega
    · exact fun impossible => False.elim (equal impossible)

private def labeled : LabeledMolecule where
  data := molecule source hWF child
  wellFormed := wellFormed source hWF child
  labels := labels source hWF parent child edge via

/-- The actual child with its original bond line as unique root labeled one. -/
def rooted : LabeledMolecule :=
  HardSphere.definition57RerootLabeledMolecule (labeled source hWF parent child edge via) {1}

/-- No other child line receives the root sentinel. -/
theorem isRoot_iff (line : (rooted source hWF parent child edge via).data.incidence.Line) :
    (rooted source hWF parent child edge via).data.layers.IsRootLine line ↔
      line = rootLine source hWF parent child edge via := by
  change (HardSphere.definition57RerootLayerData (labeled source hWF parent child edge via) {1}).IsRootLine line ↔ _
  rw [HardSphere.definition57RerootLayerData_isRootLine_iff, Finset.mem_singleton]
  exact label_one source hWF parent child edge via line

/-- The paper's unique-root/label-one premise is produced for the child. -/
theorem uniqueRoot : MoleculeData.HasUniqueRootLabeledOne (rooted source hWF parent child edge via) := by
  refine ⟨⟨rootLine source hWF parent child edge via, ?_, ?_⟩, ?_⟩
  · exact (isRoot_iff source hWF parent child edge via _).mpr rfl
  · intro line isRoot
    exact (isRoot_iff source hWF parent child edge via line).mp isRoot
  · intro line isRoot
    exact (label_one source hWF parent child edge via line).mpr
      ((isRoot_iff source hWF parent child edge via line).mp isRoot)

/-- The intrinsic root line is the actual original crossing-bond line. -/
theorem intrinsicRootLine : (rooted source hWF parent child edge via).section14RootLine
    (uniqueRoot source hWF parent child edge via) = rootLine source hWF parent child edge via :=
  (isRoot_iff source hWF parent child edge via _).mp
    ((rooted source hWF parent child edge via).section14RootLine_isRoot
      (uniqueRoot source hWF parent child edge via))

/-- Complete child connectivity is unchanged by the existing rerooting. -/
theorem connectedRoot : ∀ line : (rooted source hWF parent child edge via).data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine (rooted source hWF parent child edge via)
      ((rooted source hWF parent child edge via).section14RootLine
        (uniqueRoot source hWF parent child edge via)) =
    HardSphere.definition57ExactComponentOfLine (rooted source hWF parent child edge via) line :=
  fun line => connected source hWF child _ line

/-- The intrinsic root atom is exactly the retained original child. -/
theorem intrinsicRootAtom : (rooted source hWF parent child edge via).section14RootAtom
    (uniqueRoot source hWF parent child edge via) (connectedRoot source hWF parent child edge via)
    ⟨root source hWF child⟩ = root source hWF child := by
  let M := rooted source hWF parent child edge via
  have atRoot := (M.section14RootAtom_spec (uniqueRoot source hWF parent child edge via)
    (connectedRoot source hWF parent child edge via) ⟨root source hWF child⟩).1
  rw [intrinsicRootLine source hWF parent child edge via] at atRoot
  have top := congrArg Subtype.val (M.wellFormed.lineEndWellFormed.topEndOf_lineOfEdge
    ⟨rootEdge source hWF parent child edge via, rootEdge_isTopEnd source hWF parent child edge via⟩)
  change (M.wellFormed.lineEndWellFormed.topEndOf (rootLine source hWF parent child edge via)).1 =
    rootEdge source hWF parent child edge via at top
  rw [top] at atRoot
  exact M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide atRoot
    (rootEdge_incidence source hWF parent child edge via)

/-- The intrinsic labeled root has every child atom as an actual descendant. -/
theorem intrinsicAllDescendants : (rooted source hWF parent child edge via).data.incidence.descendantsOf
    ((rooted source hWF parent child edge via).section14RootAtom
      (uniqueRoot source hWF parent child edge via) (connectedRoot source hWF parent child edge via)
      ⟨root source hWF child⟩) = Finset.univ := by
  rw [intrinsicRootAtom source hWF parent child edge via]
  exact allDescendants source hWF child

end
end Boltzmann.Molecule.Section14DescendantRootedMolecule
