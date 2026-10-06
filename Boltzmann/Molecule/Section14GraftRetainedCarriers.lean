module

public import Boltzmann.Molecule.Section14GraftChildSlots
public import Boltzmann.Molecule.Section14GraftSourceCoverage

/-! # Proposition 14.4: the cut branch carriers are exactly the original source carriers -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind) (slot : Fin 2)
  (occupied : branches slot ≠ none)

local notation "S" => Section14GraftBranch.source (branches slot)
local notation "M" => molecule branches kind
local notation "D" => RawIncidence.descendantsOf (incidence branches kind) (branchRoot branches kind slot occupied)

private theorem atom_mem (atom : (S).Atom) : oldAtom branches kind slot atom ∈ (D) := by
  rw [branchRoot_descendants]
  exact Finset.mem_image.mpr ⟨atom, Finset.mem_univ _, rfl⟩

private theorem port_origin (port : (incidence branches kind).Port)
    (inside : (incidence branches kind).portAtom port ∈ (D)) :
    ∃ original : (S).Port, port = oldPort branches kind slot original := by
  rw [branchRoot_descendants] at inside
  obtain ⟨atom, _, same⟩ := Finset.mem_image.mp inside
  obtain ⟨original, same, _⟩ := old_atom_port_fiber branches kind slot atom port same.symm
  exact ⟨original, same⟩

private theorem port_injective : Function.Injective (oldPort branches kind slot) := by
  intro first second equal
  apply (Section14GraftBranch.sourcePortEquiv (branches slot)).symm.injective
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((portEquiv branches).injective equal))).2

private theorem line_injective : Function.Injective (oldLine branches kind slot) := by
  intro first second equal
  apply (Section14GraftBranch.sourceLineEquiv (branches slot)).symm.injective
  exact eq_of_heq (Sigma.mk.inj ((lineEquiv branches).injective equal)).2

private def retained_atom (atom : (S).Atom) : RetainedSubmoleculeAtom (M).data (D) :=
  ⟨oldAtom branches kind slot atom, atom_mem branches kind slot occupied atom⟩

/-- Every retained atom is exactly one original source atom. -/
def retainedAtomEquiv : (S).Atom ≃ RetainedSubmoleculeAtom (M).data (D) := by
  apply Equiv.ofBijective (retained_atom branches kind slot occupied)
  constructor
  · intro first second equal
    exact oldAtom_injective branches kind slot (congrArg Subtype.val equal)
  · intro atom
    have inside := (congrArg (fun atoms : Finset (incidence branches kind).Atom => atom.val ∈ atoms)
      (branchRoot_descendants branches kind slot occupied)).mp atom.2
    obtain ⟨original, _, same⟩ := Finset.mem_image.mp inside
    exact ⟨original, Subtype.ext same⟩

private def retained_port (port : (S).Port) : RetainedSubmoleculePort (M).data (D) :=
  ⟨oldPort branches kind slot port, by
    exact (congrArg (fun atom : (incidence branches kind).Atom => atom ∈ (D))
      (old_portAtom branches kind slot port)).mpr (atom_mem branches kind slot occupied _)⟩

/-- Every retained port is exactly one original source port. -/
def retainedPortEquiv : (S).Port ≃ RetainedSubmoleculePort (M).data (D) := by
  apply Equiv.ofBijective (retained_port branches kind slot occupied)
  constructor
  · intro first second equal
    exact port_injective branches kind slot (congrArg Subtype.val equal)
  · intro port
    obtain ⟨original, same⟩ := port_origin branches kind slot occupied port.val port.2
    exact ⟨original, Subtype.ext same.symm⟩

private def retained_edge (edge : (S).Edge) : RetainedSubmoleculeEdge (M).data (D) :=
  ⟨oldEdge branches kind slot edge, by
    obtain ⟨port, attached⟩ := Section14GraftBranch.source_portEdge_surjective (branches slot) occupied edge
    refine ⟨oldPort branches kind slot port, ?_, ?_⟩
    · exact (old_portEdge branches kind slot port).trans (congrArg (oldEdge branches kind slot) attached)
    · exact (congrArg (fun atom : (incidence branches kind).Atom => atom ∈ (D))
        (old_portAtom branches kind slot port)).mpr (atom_mem branches kind slot occupied _)⟩

/-- Every retained edge is exactly one original source edge, including the
original incoming end that became a bond during grafting. -/
def retainedEdgeEquiv : (S).Edge ≃ RetainedSubmoleculeEdge (M).data (D) := by
  apply Equiv.ofBijective (retained_edge branches kind slot occupied)
  constructor
  · intro first second equal
    exact oldEdge_injective branches kind slot (congrArg Subtype.val equal)
  · intro edge
    obtain ⟨port, attached, inside⟩ := edge.2
    obtain ⟨original, same⟩ := port_origin branches kind slot occupied port inside
    refine ⟨(S).portEdge original, Subtype.ext ?_⟩
    exact (old_portEdge branches kind slot original).symm.trans
      ((congrArg (incidence branches kind).portEdge same.symm).trans attached)

private def retained_line (line : (S).Line) :
    {line : (M).data.incidence.Line // (M).data.incidence.LineIntersectsAtomSet (D) line} :=
  ⟨oldLine branches kind slot line, by
    obtain ⟨port, owner⟩ := Section14GraftBranch.source_portLine_surjective (branches slot) occupied line
    refine ⟨oldAtom branches kind slot ((S).portAtom port), atom_mem branches kind slot occupied _,
      oldPort branches kind slot port, old_portAtom branches kind slot port, ?_⟩
    exact (congrArg (incidence branches kind).lineOfEdge (old_portEdge branches kind slot port)).trans
      ((old_lineOfEdge branches kind slot ((S).portEdge port)).trans (congrArg (oldLine branches kind slot) owner))⟩

/-- Every retained particle is exactly one original source particle. -/
def retainedLineEquiv : (S).Line ≃
    {line : (M).data.incidence.Line // (M).data.incidence.LineIntersectsAtomSet (D) line} := by
  apply Equiv.ofBijective (retained_line branches kind slot occupied)
  constructor
  · intro first second equal
    exact line_injective branches kind slot (congrArg Subtype.val equal)
  · intro line
    obtain ⟨atom, inside, port, atAtom, owner⟩ := line.2
    obtain ⟨original, same⟩ := port_origin branches kind slot occupied port (atAtom ▸ inside)
    refine ⟨(S).lineOfEdge ((S).portEdge original), Subtype.ext ?_⟩
    exact (old_lineOfEdge branches kind slot ((S).portEdge original)).symm.trans
      ((congrArg (incidence branches kind).lineOfEdge (old_portEdge branches kind slot original).symm).trans
        ((congrArg (fun port => (incidence branches kind).lineOfEdge ((incidence branches kind).portEdge port))
          same.symm).trans owner))

/-- Exact original atom readback. -/
theorem retainedAtom_read (atom : (S).Atom) :
    (retainedAtomEquiv branches kind slot occupied atom).val = oldAtom branches kind slot atom := rfl

/-- Exact original port readback. -/
theorem retainedPort_read (port : (S).Port) :
    (retainedPortEquiv branches kind slot occupied port).val = oldPort branches kind slot port := rfl

/-- Exact original edge readback. -/
theorem retainedEdge_read (edge : (S).Edge) :
    (retainedEdgeEquiv branches kind slot occupied edge).val = oldEdge branches kind slot edge := rfl

/-- Exact original particle readback. -/
theorem retainedLine_read (line : (S).Line) :
    (retainedLineEquiv branches kind slot occupied line).val = oldLine branches kind slot line := rfl

end
end Boltzmann.Molecule.Section14Graft
