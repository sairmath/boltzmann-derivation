module

public import Boltzmann.Molecule.Section14GraftChildRawIso
public import Boltzmann.Molecule.Section14TreeRawIsoExtension
public import Boltzmann.Molecule.Section14RootChildClassEquality

/-! # Proposition 14.4: the actual graft recovers both prescribed original child classes -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14Graft
open Classical
noncomputable section

private theorem sigma_class_eq_of_iso {n m : ℕ} {M N : LabeledMolecule}
    (source : Section14DescendantTree n M) (target : Section14DescendantTree m N)
    (iso : LabeledMoleculeIso M N) :
    (⟨n, Quotient.mk (representativeSetoid (Section14DescendantTree n)) ⟨M, source⟩⟩ :
      Σ k, Section14DescendantTreeClass k) =
      ⟨m, Quotient.mk (representativeSetoid (Section14DescendantTree m)) ⟨N, target⟩⟩ := by
  have counts : M.data.incidence.atomCount = N.data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_congr iso.dataIso.incidenceIso.atomEquiv
  have orders : n = m := source.atomCount.symm.trans (counts.trans target.atomCount)
  cases orders
  exact congrArg (Sigma.mk n) (Quotient.sound (show LabeledMoleculeEquivalent M N from ⟨iso⟩))

variable (branches : Fin 2 → Section14TreeBranchClass) (kind : AtomKind)

/-- The actual graft's intrinsic branch class equals the prescribed original
class, including the absent branch. Original Definition 3.3 equivalence is
proved using the full recovered incidence, layers, links and root label. -/
theorem rootBranchClass_read (slot : Fin 2) :
    (member branches kind).rootBranchClass slot = branches slot := by
  cases branchEq : branches slot with
  | none =>
      exact ((member branches kind).rootBranchClass_none_iff slot).mpr
        (childAtSlot_absent branches kind slot branchEq)
  | some branch =>
      obtain ⟨n, treeClass⟩ := branch
      have occupied : branches slot ≠ none := by rw [branchEq]; exact Option.some_ne_none _
      have raw : RawIncidenceIso treeClass.out.1.data.incidence
          (recoveredChild branches kind slot occupied).data.incidence := by
        have sourceEq : Section14GraftBranch.source (branches slot) = treeClass.out.1.data.incidence := by
          rw [branchEq]
          rfl
        exact sourceEq ▸ childRawIso branches kind slot occupied
      let iso := treeClass.out.2.extendRawIso (recoveredChild_member branches kind slot occupied) raw
      have same := sigma_class_eq_of_iso treeClass.out.2 (recoveredChild_member branches kind slot occupied) iso
      rw [(member branches kind).rootBranchClass_some slot (branchRoot branches kind slot occupied)
        (childAtSlot_occupied branches kind slot occupied)]
      apply congrArg some
      exact same.symm.trans (congrArg (Sigma.mk n) (Quotient.out_eq treeClass))

/-- Reading the constructed representative returns exactly the prescribed
root kind and ordered child classes. Class-level representative invariance
is a separate obligation. -/
theorem rootSplit_read : (member branches kind).rootSplit = (kind, branches 0, branches 1) := by
  unfold Section14DescendantTree.rootSplit
  rw [root_kind, rootBranchClass_read, rootBranchClass_read]

end
end Boltzmann.Molecule.Section14Graft
