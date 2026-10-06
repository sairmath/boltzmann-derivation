module

public import Boltzmann.Molecule.Section14RootBoundaryTreeFamily
public import Boltzmann.Molecule.Section14DescendantClassMembership
public import Boltzmann.Molecule.Section14DescendantRootedMolecule
public import Boltzmann.Molecule.Section14OriginalBinarySplit

/-! # Definition 14.1: actual child classes and their strict smaller orders -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- An actual independent child, with exactly the prescribed fixed root
end, belongs to the same original positive-order paper tree family. -/
theorem Section14DescendantTree.child_member {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
    (via : M.data.incidence.ParentVia edge parent child) :
    let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
    let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
    let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
    let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
    Section14DescendantTree (M.data.incidence.descendantsOf child).card (C.section14RootBoundary cu cc ch) := by
  let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
  let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
  let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
  let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
  exact C.section14RootBoundary_descendantTree cu cc ch
    ((congrArg LayerBounds.ellLo (Section14DescendantSubmolecule.bounds_eq M.data M.wellFormed child)).trans tree.lowerLayer)
    ((congrArg LayerBounds.ellHi (Section14DescendantSubmolecule.bounds_eq M.data M.wellFormed child)).trans tree.upperLayer)
    (Section14DescendantSubmolecule.linkCount_zero M.data M.wellFormed child tree.noInitialLinks)
    (Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via)
    (Section14DescendantSubmolecule.recollisionZero M.data M.wellFormed child
      (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.allDescendants tree.rhoZero)
    (Section14DescendantSubmolecule.atomCount M.data M.wellFormed child)

/-- The actual child gives a class in the original Definition 3.3 quotient;
no new isomorphism relation or representative code is used. -/
def Section14DescendantTree.childClass {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
    (via : M.data.incidence.ParentVia edge parent child) :
    Section14DescendantTreeClass (M.data.incidence.descendantsOf child).card :=
  let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
  let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
  let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
  let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
  Quotient.mk _ ⟨C.section14RootBoundary cu cc ch, tree.child_member parent child edge via⟩

/-- Every occupied child has positive order strictly below the actual
original tree's order. This is produced from the original binary split. -/
theorem Section14DescendantTree.child_order_bounds {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M)
    (presentation : M.data.incidence.Definition73AtomBranchPresentation
      (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom))
    (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom)
      presentation slot = some child) :
    0 < (M.data.incidence.descendantsOf child).card ∧ (M.data.incidence.descendantsOf child).card < n := by
  have total := (M.section14_original_binary_root_split
    (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) tree.allDescendants tree.rhoZero presentation).2.2
  rw [tree.atomCount] at total
  have selected : (M.section14OriginalChildDescendants
      (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) presentation slot).card =
      (M.data.incidence.descendantsOf child).card := by
    simp only [LabeledMolecule.section14OriginalChildDescendants, occupied]
  refine ⟨Finset.card_pos.mpr ⟨child, M.data.incidence.self_mem_descendantsOf child⟩, ?_⟩
  fin_cases slot
  · change (M.section14OriginalChildDescendants
      (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) presentation 0).card =
        (M.data.incidence.descendantsOf child).card at selected
    rw [selected] at total
    omega
  · change (M.section14OriginalChildDescendants
      (M.section14RootAtom tree.uniqueRoot tree.connected tree.hasAtom) presentation 1).card =
        (M.data.incidence.descendantsOf child).card at selected
    rw [selected] at total
    omega

end
end Boltzmann.Molecule
