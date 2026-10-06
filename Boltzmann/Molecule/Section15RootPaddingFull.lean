module

public import Boltzmann.Molecule.Section15RootPaddingWord
public import Boltzmann.Molecule.Section15ComponentQualification

/-!
# Fullness of the actual root-padded collision source

Source: (5.96) and the literal equation-(7.8) input for the exceptional
single-layer source. No fixed end is manufactured by rerooting an original
component or adding missing empty root spectators. The original physical
collision word is full, and canonical complete-component restriction
preserves its exact original edge forms. Thus its padded source is full
without assuming fullness or identifying a nonfull free cut with a full
molecule. This is not a general nonfull Proposition 15.1 reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical RawIncidence ComponentRestrictionConstruction
open scoped NNReal

theorem section15RootSpectators_full (ell : ℕ) (H : Finset ℕ) :
    (section15RootSpectators ell H).data.incidence.IsFull :=
  physicalCollisionWordRawIncidence_isFull []

/-- Literal disjoint-union edge forms preserve absence of fixed ends. -/
theorem section15RootPadding_full (M : LabeledMolecule) (ell : ℕ) (H : Finset ℕ)
    (noLinks : M.data.incidence.linkCount = 0) (full : M.data.incidence.IsFull) :
    (section15RootPadding M ell H noLinks).data.incidence.IsFull := by
  let spectators := section15RootSpectators ell (H \ M.labels.labelSet)
  change (disjointUnion M.data.incidence spectators.data.incidence).IsFull
  apply (disjointUnion _ _).isFull_iff_no_fixedEnd.mpr
  apply disjointUnion_edge_cases M.data.incidence spectators.data.incidence
  · intro edge
    rw [disjointUnion_edgeForm_inl]
    exact M.data.incidence.isFull_iff_no_fixedEnd.mp full edge
  · intro edge
    rw [disjointUnion_edgeForm_inr]
    exact spectators.data.incidence.isFull_iff_no_fixedEnd.mp
      (section15RootSpectators_full ell (H \ M.labels.labelSet)) edge

variable {N : ℕ} (word : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  (ell : ℕ) (ellPositive : 1 ≤ ell) (tau : PositiveLayerWidth)
  (eventTime : Fin word.length → ℝ≥0)
  (bounded : ∀ event, eventTime event ≤ (ell : ℝ≥0) * tau.1)
  (chronological : StrictMono eventTime) (particle : Fin N)

/-- The original word component inherits full edge forms, not merely its counts. -/
theorem section15WordComponentLabeledMolecule_full :
    (section15WordComponentLabeledMolecule word ell ellPositive tau eventTime bounded
      chronological particle).data.incidence.IsFull :=
  section15Component_full
    (physicalCollisionWordMoleculeData_wellFormed word ell ellPositive tau eventTime bounded chronological)
    _ (physicalCollisionWordRawIncidence_isFull word)

/-- The actual padded source supplies the fullness needed by the unchanged
literal full-input carrier, without any new physical E assertion. -/
theorem section15WordComponentRootPadding_full (outputLayer s : ℕ) :
    (section15WordComponentRootPadding word ell ellPositive tau eventTime bounded chronological
      particle outputLayer s).data.incidence.IsFull :=
  section15RootPadding_full _ _ _ _
    (section15WordComponentLabeledMolecule_full word ell ellPositive tau eventTime bounded chronological particle)

end
end Boltzmann.Molecule
