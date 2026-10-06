module

public import Boltzmann.Molecule.Section14ClusterPieces

/-!
# The actual two serial branches of the joining O-atom

Orient the literal bottom-port pair using the proved cluster order. One
branch belongs to the assigned cluster and the other to a strictly earlier
cluster. Every port at the joining atom lies on one of these two segments.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ClusterPieces
open Classical RawIncidence
noncomputable section

variable {p : MoleculeData.Definition320TParameters} (M : LabeledMolecule)
  (member : MoleculeData.ExactIsTRepresentative p M)

private theorem bottom_pair_covers (atom : M.data.incidence.OAtom)
    (pair : M.data.incidence.BottomPortPair atom.val)
    (port : M.data.incidence.Port) (owner : M.data.incidence.portAtom port = atom.val) :
    M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge pair.first)
      (M.data.incidence.portEdge port) ∨
    M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge pair.second)
      (M.data.incidence.portEdge port) := by
  let raw := M.data.incidence
  cases side : raw.portSide port with
  | bottom =>
      have inPair := pair.eq_first_or_eq_second ((raw.mem_bottomPortsAt _ _).mpr ⟨owner, side⟩)
      rcases inPair with rfl | rfl
      · exact Or.inl (raw.sameMaximalOvSegment_refl _)
      · exact Or.inr (raw.sameMaximalOvSegment_refl _)
  | top =>
      obtain ⟨lower, serial⟩ := M.wellFormed.linePathWellFormed.exists_serialAt_of_top_incidence
        ((raw.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, owner, side, rfl⟩)
      obtain ⟨q, qa, qs, qe⟩ := (raw.edgeAtAtomOnSide_iff _ _ _).mp serial.1
      have step := raw.sameMaximalOvSegment_of_oSerialNext ⟨atom.val, atom.property, serial⟩
      rcases pair.eq_first_or_eq_second ((raw.mem_bottomPortsAt _ _).mpr ⟨qa, qs⟩) with rfl | rfl
      · exact Or.inl (by rw [qe]; exact step)
      · exact Or.inr (by rw [qe]; exact step)

/-- The joining atom has one current-cluster serial branch and one earlier
branch, with actual bottom-port representatives and exhaustive port coverage. -/
theorem joining_branch_ports (atom : M.data.incidence.OAtom) :
    ∃ child prior : M.data.incidence.Port,
      M.data.incidence.portAtom child = atom.val ∧ M.data.incidence.portAtom prior = atom.val ∧
      M.data.incidence.portSide child = .bottom ∧ M.data.incidence.portSide prior = .bottom ∧
      M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge child) = oOwner M member atom ∧
      rank M member (M.data.incidence.deletedClusterOfEdge (M.data.incidence.portEdge prior)) <
        rank M member (oOwner M member atom) ∧
      ∀ port : M.data.incidence.Port, M.data.incidence.portAtom port = atom.val →
        M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge child)
          (M.data.incidence.portEdge port) ∨
        M.data.incidence.SameMaximalOvSegment (M.data.incidence.portEdge prior)
          (M.data.incidence.portEdge port) := by
  let raw := M.data.incidence
  let pair := raw.bottomPortPair M.wellFormed.atomsHaveTwoBottomPorts atom.val
  obtain ⟨earlier, joined, order⟩ := joining_earlier M member atom
  have first := (raw.mem_bottomPortsAt _ _).mp pair.first_mem
  have second := (raw.mem_bottomPortsAt _ _).mp pair.second_mem
  change Sym2.mk (raw.deletedClusterOfEdge (raw.portEdge pair.first))
    (raw.deletedClusterOfEdge (raw.portEdge pair.second)) = Sym2.mk (oOwner M member atom) earlier at joined
  rcases Sym2.eq_iff.mp joined with ⟨left, right⟩ | ⟨left, right⟩
  · refine ⟨pair.first, pair.second, first.1, second.1, first.2, second.2, left, ?_, ?_⟩
    · rw [right]; exact order
    · exact bottom_pair_covers M atom pair
  · refine ⟨pair.second, pair.first, second.1, first.1, second.2, first.2, right, ?_, ?_⟩
    · rw [left]; exact order
    · intro port owner
      exact (bottom_pair_covers M atom pair port owner).symm

end
end Boltzmann.Molecule.Section14ClusterPieces
