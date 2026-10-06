module

public import Boltzmann.Molecule.Definition818ActualProfileCutTree
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Actual terminal components in free-before-fixed order

Formalization of Definition 8.16 and equation (8.7), locked
arXiv:2408.07818v3, printed page 74.

The existing actual CutTree supplies the entire carrier. A leaf retains
ALL its actual complete components, including isolated empty edges and
components without atoms. At a cut, the terminal carrier is the sum of
the actual free and fixed child carriers. Its finite enumeration places
the complete free block before the complete fixed block.

Each terminal reads the canonical singleton-component restriction of its
literal leaf data. No atom-based index, connectivity or fullness premise,
new abstract tree, source identity or singular measure claim is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCutTreeFinalComponentOrder

open Classical ActualProfileCutTree ComponentRestrictionConstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

/-- Every actual complete component at every literal leaf, with the
actual free/fixed branch retained in the index. -/
def TerminalComponent {data : MoleculeData} {wellFormed : data.WellFormed} :
    CutTree data wellFormed → Type
  | .leaf data _ => data.incidence.MoleculeComponent
  | .cut _ free fixed => TerminalComponent free ⊕ TerminalComponent fixed

/-- Count the actual terminal carrier, not terminal atoms. -/
def terminalCount {data : MoleculeData} {wellFormed : data.WellFormed} :
    CutTree data wellFormed → ℕ
  | .leaf data _ => Fintype.card data.incidence.MoleculeComponent
  | .cut _ free fixed => terminalCount free + terminalCount fixed

/-- A finite enumeration chosen only at leaves and then concatenated in
the printed free-before-fixed order at every actual cut. -/
def terminalEquivFin {data : MoleculeData} {wellFormed : data.WellFormed} :
    (tree : CutTree data wellFormed) →
      TerminalComponent tree ≃ Fin (terminalCount tree)
  | .leaf data _ => Fintype.equivFin data.incidence.MoleculeComponent
  | .cut _ free fixed =>
      (Equiv.sumCongr (terminalEquivFin free) (terminalEquivFin fixed)).trans
        finSumFinEquiv

/-- Finiteness is obtained from the proved actual enumeration. -/
instance terminalComponentFintype {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) : Fintype (TerminalComponent tree) :=
  Fintype.ofEquiv (Fin (terminalCount tree)) (terminalEquivFin tree).symm

/-- The recursive count is the cardinality of the actual carrier. -/
theorem card_terminalComponent {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    Fintype.card (TerminalComponent tree) = terminalCount tree := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (terminalEquivFin tree)

/-- At a leaf the chosen finite enumeration includes every complete
component; it is not restricted to those containing atoms. -/
theorem terminalEquivFin_leaf (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent) :
    terminalEquivFin (.leaf data wellFormed) component =
      Fintype.equivFin data.incidence.MoleculeComponent component := rfl

section Cut

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- Free descendants occupy the initial block with their existing ranks. -/
theorem terminalEquivFin_inl (terminal : TerminalComponent free) :
    terminalEquivFin (.cut selection free fixed) (Sum.inl terminal) =
      Fin.castAdd (terminalCount fixed) (terminalEquivFin free terminal) := rfl

/-- Fixed descendants occupy the following block with their existing ranks. -/
theorem terminalEquivFin_inr (terminal : TerminalComponent fixed) :
    terminalEquivFin (.cut selection free fixed) (Sum.inr terminal) =
      Fin.natAdd (terminalCount free) (terminalEquivFin fixed terminal) := rfl

/-- Every free terminal precedes every fixed terminal at THIS actual cut,
including descendants representing isolated empty-edge components. -/
theorem free_before_fixed (left : TerminalComponent free) (right : TerminalComponent fixed) :
    terminalEquivFin (.cut selection free fixed) (Sum.inl left) <
      terminalEquivFin (.cut selection free fixed) (Sum.inr right) := by
  rw [terminalEquivFin_inl, terminalEquivFin_inr]
  change (terminalEquivFin free left).val <
    terminalCount free + (terminalEquivFin fixed right).val
  exact lt_of_lt_of_le (terminalEquivFin free left).isLt (Nat.le_add_right _ _)

end Cut

/-- Read the literal canonical singleton restriction at the actual leaf
selected by the terminal index. No molecule is chosen by cardinality. -/
def terminalData {data : MoleculeData} {wellFormed : data.WellFormed} :
    (tree : CutTree data wellFormed) → TerminalComponent tree → MoleculeData
  | .leaf data wellFormed => fun component =>
      componentRestrictionData data wellFormed {component}
  | .cut _ free fixed => fun terminal =>
      match terminal with
      | .inl value => terminalData free value
      | .inr value => terminalData fixed value

/-- Every literal terminal data value has its already-proved canonical
well-formedness, without a new closure assumption. -/
theorem terminalWellFormed {data : MoleculeData} {wellFormed : data.WellFormed} :
    (tree : CutTree data wellFormed) → (terminal : TerminalComponent tree) →
      (terminalData tree terminal).WellFormed
  | .leaf _ wellFormed => fun component =>
      (canonicalComponentRestrictionRealization wellFormed {component}).targetWellFormed
  | .cut _ free fixed => fun terminal =>
      match terminal with
      | .inl value => terminalWellFormed free value
      | .inr value => terminalWellFormed fixed value

/-- Exact actual leaf data, including all inherited fixed edges. -/
theorem terminalData_leaf (data : MoleculeData) (wellFormed : data.WellFormed)
    (component : data.incidence.MoleculeComponent) :
    terminalData (.leaf data wellFormed) component =
      componentRestrictionData data wellFormed {component} := rfl

section Cut

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- A free terminal reads the SAME data as in the actual free subtree. -/
theorem terminalData_inl (terminal : TerminalComponent free) :
    terminalData (.cut selection free fixed) (Sum.inl terminal) =
      terminalData free terminal := rfl

/-- A fixed terminal reads the SAME data as in the actual fixed subtree. -/
theorem terminalData_inr (terminal : TerminalComponent fixed) :
    terminalData (.cut selection free fixed) (Sum.inr terminal) =
      terminalData fixed terminal := rfl

end Cut

/-- The complete ordered family of actual terminal component data. -/
def orderedTerminalData {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (index : Fin (terminalCount tree)) : MoleculeData :=
  terminalData tree ((terminalEquivFin tree).symm index)

/-- Ordering does not change the literal data carried by any terminal. -/
theorem orderedTerminalData_rank {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (terminal : TerminalComponent tree) :
    orderedTerminalData tree (terminalEquivFin tree terminal) = terminalData tree terminal := by
  simp only [orderedTerminalData, Equiv.symm_apply_apply]

end

end Boltzmann.Molecule.ActualCutTreeFinalComponentOrder
