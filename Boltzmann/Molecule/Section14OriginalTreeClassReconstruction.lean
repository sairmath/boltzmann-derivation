module

public import Boltzmann.Molecule.Section14TreeReconstructionIncidence
public import Boltzmann.Molecule.Section14TreeRawIsoExtension

/-! # Proposition 14.4: actual original tree reconstruction and quotient injection -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

namespace Section14TreeReconstruction

variable {n m : ℕ} {M N : LabeledMolecule}
  (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
  (first : Section14OriginalRootBranchIso source target 0)
  (second : Section14OriginalRootBranchIso source target 1)

/-- The constructed root/children maps preserve the entire original raw
incidence, with no omitted edge, port, particle or link carrier. -/
def rawIso (rootKind : N.data.incidence.atomKind
      (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) =
    M.data.incidence.atomKind (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom)) :
    RawIncidenceIso M.data.incidence N.data.incidence := by
  letI : IsEmpty M.data.incidence.Link := ⟨fun link => Fin.elim0 (Fin.cast source.noInitialLinks link.val)⟩
  letI : IsEmpty N.data.incidence.Link := ⟨fun link => Fin.elim0 (Fin.cast target.noInitialLinks link.val)⟩
  exact
    { atomEquiv := atomEquiv source target first second
      edgeEquiv := edgeEquiv source target first second
      portEquiv := portEquiv source target first second
      lineEquiv := lineEquiv source target first second
      linkEquiv := Equiv.equivOfIsEmpty _ _
      atomKind_map := atom_kind source target first second rootKind
      edgeForm_map := edge_form source target first second
      portEdge_map := port_edge source target first second
      portAtom_map := port_atom source target first second
      portSide_map := port_side source target first second
      lineOfEdge_map := edge_line source target first second }

/-- The actual glued incidence isomorphism extends to the full original
Definition 3.3 isomorphism, including all layers and root labels. -/
def labeledIso (rootKind : N.data.incidence.atomKind
      (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) =
    M.data.incidence.atomKind (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom)) :
    LabeledMoleculeIso M N :=
  source.extendRawIso target (rawIso source target first second rootKind)

end Section14TreeReconstruction

namespace Section14DescendantTree

/-- The original root kind and its two actual child classes determine the
entire original molecule up to exactly the paper's Definition 3.3 relation.
Both empty branches and every incidence field are reconstructed internally. -/
def isoOfRootSplit {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
    (same : source.rootSplit = target.rootSplit) : LabeledMoleculeIso M N :=
  Section14TreeReconstruction.labeledIso source target
    (Section14OriginalRootBranchIso.ofClassEquality source target 0
      (congrArg (fun data => data.2.1) same))
    (Section14OriginalRootBranchIso.ofClassEquality source target 1
      (congrArg (fun data => data.2.2) same))
    (congrArg Prod.fst same).symm

end Section14DescendantTree

/-- The actual root/two-child descriptor of the original order-n quotient
is injective. This is proved by constructing the full original isomorphism,
not by assuming a code-to-isomorphism principle or weakening end decorations. -/
theorem section14TreeClassRootSplit_injective (n : ℕ) :
    Function.Injective (@section14TreeClassRootSplit n) := by
  intro first second same
  have reconstructed := first.out.2.isoOfRootSplit second.out.2 same
  calc
    first = Quotient.mk _ first.out := (Quotient.out_eq first).symm
    _ = Quotient.mk _ second.out := Quotient.sound ⟨reconstructed⟩
    _ = second := Quotient.out_eq second

end
end Boltzmann.Molecule
