module

public import Boltzmann.Molecule.Section14ProperNonDescendantSum
public import Boltzmann.Molecule.Section14DescendantTreeClass

/-!
# The positive-order leading subset of the original T family

Keep the literal exact T predicate, rho=0, the strict particle cutoff,
the original atom order and the paper's fixed-root convention. Both tree
parts enter this family by their unchanged original representatives.
This supplies the actual carrier for the class reindexing in (14.4)-(14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The positive-order leading part of the original exact T family. -/
structure Section14ActualLeadingRepresentative (parameters : MoleculeData.Definition320TParameters)
    (n : ℕ) (M : LabeledMolecule) : Prop where
  exactT : MoleculeData.ExactIsTRepresentative parameters M
  rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0
  particleCap : M.data.incidence.lineCount < parameters.clusterCap
  atomCount : M.data.incidence.atomCount = n
  hasAtom : Nonempty M.data.incidence.Atom
  fixedRootEnd : ∀ edge : M.data.incidence.Edge,
    M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine exactT.2.2.2.1)).val

/-- Original Definition 3.3 classes inside the actual leading T subset. -/
abbrev Section14ActualLeadingClass (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :=
  Quotient (representativeSetoid (Section14ActualLeadingRepresentative parameters n))

/-- The literal inclusion retains every original representative field. -/
def section14ActualLeadingClassToExactT (parameters : MoleculeData.Definition320TParameters) {n : ℕ} :
    Section14ActualLeadingClass parameters n → ExactDefinition320T parameters :=
  Quotient.map (fun M => ⟨M.1, M.2.exactT⟩) (fun _ _ related => related)

/-- The inclusion does not collapse any original quotient summands. -/
theorem section14ActualLeadingClassToExactT_injective
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Function.Injective (section14ActualLeadingClassToExactT parameters (n := n)) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  have related : LabeledMoleculeEquivalent source.1 target.1 :=
    @Quotient.exact {M : LabeledMolecule // MoleculeData.ExactIsTRepresentative parameters M}
      (representativeSetoid (MoleculeData.ExactIsTRepresentative parameters)) _ _ equal
  exact Quotient.sound related

/-- Finiteness is inherited from the existing exact T family. -/
theorem section14ActualLeadingClass_finite
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Finite (Section14ActualLeadingClass parameters n) :=
  Finite.of_injective _ (section14ActualLeadingClassToExactT_injective parameters n)

/-- An actual descendant tree below the leading cutoff is literally an
original T representative with the same end decorations. -/
theorem Section14DescendantTree.actualLeading {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) (parameters : MoleculeData.Definition320TParameters)
    (firstLayer : parameters.ell = 1) (below : n + 1 < parameters.clusterCap) :
    Section14ActualLeadingRepresentative parameters n M where
  exactT := section14_tree_is_exact_T parameters M
    (tree.lowerLayer.trans firstLayer.symm) (tree.upperLayer.trans firstLayer.symm)
    tree.noInitialLinks tree.uniqueRoot tree.connected tree.rhoZero (by rw [tree.particleCount]; exact below)
  rhoZero := tree.rhoZero
  particleCap := by rw [tree.particleCount]; exact below
  atomCount := tree.atomCount
  hasAtom := tree.hasAtom
  fixedRootEnd := tree.fixedRootEnd

/-- The actual fixed-root non-descendant family enters the same T subset
without changing its representative. -/
theorem Section14ProperNonDescendantTree.actualLeading
    (parameters : MoleculeData.Definition320TParameters) {n : ℕ} {M : LabeledMolecule}
    (tree : Section14ProperNonDescendantTree parameters.ell parameters.clusterCap n M) :
    Section14ActualLeadingRepresentative parameters n M where
  exactT := section14_tree_is_exact_T parameters M tree.lowerLayer tree.upperLayer
    tree.noInitialLinks tree.uniqueRoot tree.connected tree.rhoZero tree.particleCap
  rhoZero := tree.rhoZero
  particleCap := tree.particleCap
  atomCount := tree.atomCount
  hasAtom := tree.hasAtom
  fixedRootEnd := tree.fixedRootEnd

end
end Boltzmann.Molecule
