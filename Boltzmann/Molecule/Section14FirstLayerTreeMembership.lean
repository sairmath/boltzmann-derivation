module

public import Boltzmann.Molecule.Section14FirstLayerNormalization
public import Boltzmann.Molecule.Section14DescendantTreeClass

/-!
# Original descendant trees enter the actual first-layer class family

The first-layer rebase retains the original connected component and root
atom. With the paper's fixed-root convention, it therefore produces the
actual Section14DescendantTree predicate used by the finite leading sum.
No substitute tree family, new quotient relation or multiplicity is used.
This is the representative-level input to the leading-family identification
in Proposition 6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical

noncomputable section

variable (M : LabeledMolecule) (noLinks : M.data.incidence.linkCount = 0)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)

include connected

/-- The first-layer molecule has the identical connected root component. -/
theorem section14FirstLayer_connected :
    ∀ line : (M.section14FirstLayer noLinks).data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine (M.section14FirstLayer noLinks)
          ((M.section14FirstLayer noLinks).section14RootLine
            (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot)) =
        HardSphere.definition57ExactComponentOfLine (M.section14FirstLayer noLinks) line := by
  intro line
  change HardSphere.definition57ExactComponentOfLine M
      ((M.section14FirstLayer noLinks).section14RootLine
        (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot)) =
    HardSphere.definition57ExactComponentOfLine M line
  rw [M.section14FirstLayer_rootLine noLinks uniqueRoot]
  exact connected line

/-- The intrinsic root atom is preserved on the original atom carrier. -/
theorem section14FirstLayer_rootAtom (hasAtom : Nonempty M.data.incidence.Atom) :
    (M.section14FirstLayer noLinks).section14RootAtom
        (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot)
        (M.section14FirstLayer_connected noLinks uniqueRoot connected) hasAtom =
      M.section14RootAtom uniqueRoot connected hasAtom := by
  have atTop := ((M.section14FirstLayer noLinks).section14RootAtom_spec
    (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot)
    (M.section14FirstLayer_connected noLinks uniqueRoot connected) hasAtom).1
  change M.data.incidence.EdgeAtAtomOnSide
    ((M.section14FirstLayer noLinks).section14RootAtom
      (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot)
      (M.section14FirstLayer_connected noLinks uniqueRoot connected) hasAtom) .top
    (M.wellFormed.lineEndWellFormed.topEndOf
      ((M.section14FirstLayer noLinks).section14RootLine
        (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot))).val at atTop
  rw [M.section14FirstLayer_rootLine noLinks uniqueRoot] at atTop
  exact M.wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide atTop
    (M.section14RootAtom_spec uniqueRoot connected hasAtom).1

/-- Rebase the actual original descendant tree with its fixed-root end
into precisely the previously constructed original class family M*_n. -/
theorem section14FirstLayer_descendantTree (hasAtom : Nonempty M.data.incidence.Atom)
    (allDescendants : M.data.incidence.descendantsOf
      (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (fixedRoot : ∀ edge : M.data.incidence.Edge,
      M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
        edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val)
    {n : ℕ} (atomCount : M.data.incidence.atomCount = n) :
    Section14DescendantTree n (M.section14FirstLayer noLinks) where
  lowerLayer := rfl
  upperLayer := rfl
  noInitialLinks := noLinks
  uniqueRoot := M.section14FirstLayer_uniqueRoot noLinks uniqueRoot
  connected := M.section14FirstLayer_connected noLinks uniqueRoot connected
  hasAtom := hasAtom
  rhoZero := rhoZero
  atomCount := atomCount
  allDescendants := by
    change M.data.incidence.descendantsOf _ = Finset.univ
    rw [M.section14FirstLayer_rootAtom noLinks uniqueRoot connected hasAtom]
    exact allDescendants
  fixedRootEnd := by
    intro edge
    change M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = (M.wellFormed.lineEndWellFormed.topEndOf
        ((M.section14FirstLayer noLinks).section14RootLine
          (M.section14FirstLayer_uniqueRoot noLinks uniqueRoot))).val
    rw [M.section14FirstLayer_rootLine noLinks uniqueRoot]
    exact fixedRoot edge

end
end Boltzmann.Molecule.LabeledMolecule
