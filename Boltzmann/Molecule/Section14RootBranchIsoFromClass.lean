module

public import Boltzmann.Molecule.Section14RootBranchIsoFromChild
public import Boltzmann.Molecule.Section14RootBranchIsoFromEmpty

/-! # Proposition 14.4: original branch reconstruction from actual quotient equality -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14OriginalRootBranchIso
open Classical
noncomputable section

/-- Equality of the actual original branch classes constructs all branch
incidence data. Empty and occupied branches are both handled internally. -/
def ofClassEquality {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N) (slot : Fin 2)
    (same : source.rootBranchClass slot = target.rootBranchClass slot) :
    Section14OriginalRootBranchIso source target slot := by
  cases sourceAt : M.section14OriginalChildAtSlot
      (M.section14RootAtom source.uniqueRoot source.connected source.hasAtom) source.rootPresentation slot with
  | none =>
      have sourceEmpty := (source.rootBranchClass_none_iff slot).mpr sourceAt
      have targetEmpty := (target.rootBranchClass_none_iff slot).mp (same.symm.trans sourceEmpty)
      exact ofEmpty source target slot sourceAt targetEmpty
  | some child =>
      cases targetAt : N.section14OriginalChildAtSlot
          (N.section14RootAtom target.uniqueRoot target.connected target.hasAtom) target.rootPresentation slot with
      | none =>
          have targetEmpty := (target.rootBranchClass_none_iff slot).mpr targetAt
          have sourceEmpty := (source.rootBranchClass_none_iff slot).mp (same.trans targetEmpty)
          rw [sourceAt] at sourceEmpty
          cases sourceEmpty
      | some otherChild =>
          let iso := Classical.choice (source.rootChildMolecule_iso_of_branchClass_eq target slot child otherChild
            sourceAt targetAt same)
          exact ofChildIso source target slot child otherChild sourceAt targetAt iso

end
end Boltzmann.Molecule.Section14OriginalRootBranchIso
