module

public import Boltzmann.Molecule.ActualEmptyFixedOutputEquiv
public import Boltzmann.Molecule.FixedTopIsoVolume
public import Boltzmann.Molecule.ActualEmptyCutCollapse
public import Boltzmann.Molecule.Definition814TerminalFreeFixedEndsAreTop

/-!
# Actual child invariants for singleton-or-zero fixed-subtree recursion

Only the existing actual output carriers are used. The fixed output either
inherits every original coordinate at empty selection or is genuinely empty
at total selection; no new copied boundary is declared harmless by assumption.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SmallCutGeometry

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open ActualEmptyFixedOutputEquiv ActualEmptyCutCollapse FixedTopIsoVolume
open TerminalFreeFixedEndsAreTop

noncomputable section

theorem selection_empty_or_total (data : MoleculeData)
    (small : data.incidence.atomCount ≤ 1) (selection : Finset data.incidence.Atom) :
    selection = ∅ ∨ selection = Finset.univ := by
  letI : Subsingleton data.incidence.Atom :=
    Fintype.card_le_one_iff_subsingleton.mp (by simpa only [Identity.card] using small)
  by_cases empty : selection = ∅
  · exact Or.inl empty
  · obtain ⟨atom, member⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    right
    apply Finset.eq_univ_of_forall
    intro other
    exact (Subsingleton.elim atom other) ▸ member

theorem output_atomCount_le (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) :
    (generalCutOutputData data wf selection side).incidence.atomCount ≤
      data.incidence.atomCount := by
  simpa only [Identity.card] using Fintype.card_le_of_injective
    (fun atom => (generalCutOutputAtomEquiv data wf selection side atom).val)
    (fun a b equal => (generalCutOutputAtomEquiv data wf selection side).injective
      (Subtype.ext equal))

theorem output_allC (data : MoleculeData) (wf : data.WellFormed)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (atom : (generalCutOutputData data wf selection side).incidence.Atom) :
    (generalCutOutputData data wf selection side).incidence.atomKind atom = .C := by
  rw [generalCutOutput_atomKind]
  exact allC (generalCutOutputAtomEquiv data wf selection side atom).val

/-- Top-only fixed ends survive BOTH actual children. The total-selection
fixed side has no edges by arity/noEmpty, not by an atom-only simplification. -/
theorem output_fixedEndsAreTop (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge)
    (fixed : edge ∈ (generalCutOutputData data wf selection side).incidence.fixedEndEdges) :
    (generalCutOutputData data wf selection side).incidence.IsTopEnd edge := by
  cases side with
  | true => exact generalCutFree_fixedEndsAreTop data wf selection fixedAreTop edge fixed
  | false =>
      rcases selection_empty_or_total data small selection with empty | total
      · subst selection
        let iso := emptyFixedIso data wf noEmpty
        exact (iso.isTopEnd_iff edge).mp
          (fixedAreTop (iso.edgeEquiv edge) ((fixed_mem_map iso edge).mpr fixed))
      · subst selection
        letI : IsEmpty (generalCutOutputData data wf Finset.univ false).incidence.Atom := by
          refine ⟨fun atom => ?_⟩
          have impossible := (generalCutOutputAtomEquiv data wf Finset.univ false atom).property
          simp at impossible
        have zero : (generalCutOutputData data wf Finset.univ false).incidence.atomCount = 0 := by
          simpa only [Identity.card] using
            (Fintype.card_eq_zero (α := (generalCutOutputData data wf Finset.univ false).incidence.Atom))
        letI := isEmpty_edges_of_zero_atoms_noEmpty
          (generalCutOutputData data wf Finset.univ false)
          (generalCutOutputData_wellFormed data wf Finset.univ false) zero
          (generalCutOutput_noEmpty data wf noEmpty Finset.univ false)
        exact isEmptyElim edge

end

end Boltzmann.Molecule.SmallCutGeometry
