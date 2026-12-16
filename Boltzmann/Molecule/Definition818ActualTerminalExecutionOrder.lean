module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Mathlib.Data.List.OfFn

/-!
# The literal terminal enumeration as a finite execution order

Definition 8.16 and the block concatenation in the proof of Proposition
8.18, printed page 74. This list is the existing terminalEquivFin inverse,
not a new order. It contains every complete component exactly once and
splits at every actual cut into the full free block followed by the full
fixed block. Isolated empty-edge components are not filtered out.

Ordinary-profile formalization. This is the finite ordering needed by dependent
update operators, not an independence or a source measure theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalExecutionOrder

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents

noncomputable section

/-- Execute precisely the existing global terminal enumeration. -/
def terminalExecutionOrder {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) : List (TerminalComponent tree) :=
  List.ofFn (terminalEquivFin tree).symm

/-- No complete terminal, even an atom-free one, is omitted. -/
theorem mem_terminalExecutionOrder {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (terminal : TerminalComponent tree) :
    terminal ∈ terminalExecutionOrder tree := by
  rw [terminalExecutionOrder, List.mem_ofFn]
  exact ⟨terminalEquivFin tree terminal, (terminalEquivFin tree).symm_apply_apply terminal⟩

/-- The order has exactly the existing actual terminal count. -/
theorem length_terminalExecutionOrder {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    (terminalExecutionOrder tree).length = terminalCount tree :=
  List.length_ofFn

/-- Each component occurs once, with no multiplicity introduced by cuts. -/
theorem nodup_terminalExecutionOrder {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) : (terminalExecutionOrder tree).Nodup := by
  exact List.nodup_ofFn.mpr (terminalEquivFin tree).symm.injective

section Cut

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wellFormed selection true)
    (generalCutOutputData_wellFormed data wellFormed selection true))
  (fixed : CutTree (generalCutOutputData data wellFormed selection false)
    (generalCutOutputData_wellFormed data wellFormed selection false))

/-- The complete global order is the chronological concatenation of the
two actual child orders. This never permutes dependent local operators. -/
theorem terminalExecutionOrder_cut :
    terminalExecutionOrder (.cut selection free fixed) =
      (terminalExecutionOrder free).map Sum.inl ++
        (terminalExecutionOrder fixed).map Sum.inr := by
  have left : ∀ index : Fin (terminalCount free),
      (terminalEquivFin (.cut selection free fixed)).symm
        (Fin.castAdd (terminalCount fixed) index) =
          Sum.inl ((terminalEquivFin free).symm index) := by
    intro index
    apply (terminalEquivFin (.cut selection free fixed)).injective
    rw [Equiv.apply_symm_apply, terminalEquivFin_inl, Equiv.apply_symm_apply]
  have right : ∀ index : Fin (terminalCount fixed),
      (terminalEquivFin (.cut selection free fixed)).symm
        (Fin.natAdd (terminalCount free) index) =
          Sum.inr ((terminalEquivFin fixed).symm index) := by
    intro index
    apply (terminalEquivFin (.cut selection free fixed)).injective
    rw [Equiv.apply_symm_apply, terminalEquivFin_inr, Equiv.apply_symm_apply]
  unfold terminalExecutionOrder
  change List.ofFn (fun index : Fin (terminalCount free + terminalCount fixed) =>
    (terminalEquivFin (.cut selection free fixed)).symm index) = _
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  congr 1
  · exact congrArg List.ofFn (funext left)
  · exact congrArg List.ofFn (funext right)

end Cut

end

end Boltzmann.Molecule.ActualTerminalExecutionOrder
