module

public import Boltzmann.Molecule.Section14EmptyClusterSegments

/-!
# Earlier cluster segments have an actual removed atom

Before a later Choice 2 piece is cut, every segment of an earlier cluster
contains a removed C-atom or its removed joining O-atom, unless it is the
original root segment. C-empty clusters are included literally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence HardSphere
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

local notation "rootCluster" => definition57ExactClusterOfLine M
  (M.section14RootLine (And.left (And.right (And.right (And.right member)))))
local notation "rootEdge" => Subtype.val (M.wellFormed.lineEndWellFormed.topEndOf
  (M.section14RootLine (And.left (And.right (And.right (And.right member))))))

/-- An earlier-cluster segment is either the original root segment or
contains a literal atom already absent from the current cluster state. -/
theorem earlier_segment_removed_or_root (current : M.data.incidence.DeletedCluster)
    (edge : M.data.incidence.Edge)
    (earlier : rank M member (M.data.incidence.deletedClusterOfEdge edge) < rank M member current) :
    M.data.incidence.SameMaximalOvSegment rootEdge edge ∨
      ∃ atom ∈ M.data.incidence.segmentAtoms edge, atom ∉ remainingAt M member current := by
  let raw := M.data.incidence
  have removed (atom : raw.Atom)
      (owner : atomOwner M member atom = raw.deletedClusterOfEdge edge) :
      atom ∉ remainingAt M member current := by
    intro alive
    have order := (Finset.mem_filter.mp alive).2
    rw [owner] at order
    exact (Nat.not_le_of_gt earlier) order
  by_cases hasC : ∃ atom ∈ raw.segmentAtoms edge, raw.atomKind atom = .C
  · obtain ⟨atom, onSegment, kind⟩ := hasC
    refine Or.inr ⟨atom, onSegment, removed atom ?_⟩
    obtain ⟨port, owner, same⟩ := (raw.mem_segmentAtoms edge atom).mp onSegment
    have cluster := raw.deletedClusterOfEdge_eq_of_lineOfEdge_eq M.wellFormed.linePathWellFormed
      (raw.lineOfEdge_eq_of_sameMaximalOvSegment same)
    have atC := raw.deletedClusterOfCAtom_eq M.wellFormed.atomsHaveTwoBottomPorts ⟨atom, kind⟩
      ((raw.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, rfl, rfl⟩)
    change M.data.incidence.atomKind atom = .C at kind
    simp only [atomOwner, dite_eq_left kind]
    exact atC.symm.trans cluster.symm
  · have noC : ∀ atom ∈ raw.segmentAtoms edge, raw.atomKind atom ≠ .C := by
      intro atom inside kind
      exact hasC ⟨atom, inside, kind⟩
    by_cases atRoot : raw.deletedClusterOfEdge edge = rootCluster
    · apply Or.inl
      apply raw.sameMaximalOvSegment_symm
      apply same_segment_of_no_c noC
      exact atRoot.trans (definition57ExactClusterOfEdge_eq_clusterOfLine_of_owner M _ _
        (M.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf _)).symm
    · obtain ⟨atom, owner, _⟩ := (oOwner_fibers M member).2 _ atRoot
      obtain ⟨earlierCluster, joined, _⟩ := joining_earlier M member atom
      have endpoint : raw.deletedClusterOfEdge edge ∈
          raw.deletedClusterEndpoints M.wellFormed.atomsHaveTwoBottomPorts atom := by
        change raw.deletedClusterEndpoints M.wellFormed.atomsHaveTwoBottomPorts atom =
          Sym2.mk (oOwner M member atom) earlierCluster at joined
        rw [joined, owner]
        exact Sym2.mem_mk_left _ _
      obtain ⟨lower, upper, serial, cluster⟩ := (raw.mem_deletedClusterEndpoints_iff
        M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoBottomPorts atom _).mp endpoint
      obtain ⟨port, atAtom, _, atEdge⟩ := (raw.edgeAtAtomOnSide_iff _ _ _).mp serial.1
      have same := same_segment_of_no_c noC cluster.symm
      have inside : atom.val ∈ raw.segmentAtoms edge :=
        (raw.mem_segmentAtoms _ _).mpr ⟨port, atAtom, by rw [atEdge]; exact same⟩
      refine Or.inr ⟨atom.val, inside, removed atom.val ?_⟩
      have notC : M.data.incidence.atomKind atom.val ≠ .C := by rw [atom.property]; decide
      simpa only [atomOwner, dite_eq_right notC] using owner

end
end Boltzmann.Molecule.Section14ClusterPieces
