module

public import Boltzmann.Molecule.Definition818ActualCutTreeFinalComponentOrder
public import Boltzmann.Molecule.Definition818ActualComponentNormalization
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization

/-!
# Atom budget over all literal terminal components


Proposition 9.9, printed pages 94--95, counts selected whole-{3} outputs
against the original atom count. A finite actual CutTree partitions that
atom carrier, including every component of every leaf. In particular, no
empty component is dropped when proving the sum. Only selected components
are required to contain an atom, as follows from their whole-{3} shape.

The complementary terminal count is retained explicitly. This allows the
later velocity-cover application to keep its K outputs, including isolated
empty edges, instead of bounding the total number of components by atoms.
No elementary classification, edge cap, contraction or Y estimate is
assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalAtomBudget

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutOutputNormalization
open scoped BigOperators

noncomputable section

/-- Every original atom is counted once across the actual terminal family.
The leaf partition includes all complete components, even atom-free ones. -/
theorem sum_terminal_atomCount {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) :
    (∑ terminal, (terminalData tree terminal).incidence.atomCount) =
      data.incidence.atomCount := by
  induction tree with
  | leaf data wellFormed =>
      rw [Subsingleton.elim (terminalComponentFintype (.leaf data wellFormed))
        (inferInstance : Fintype data.incidence.MoleculeComponent)]
      exact ActualComponentNormalization.atomCount_sum data wellFormed
  | @cut data wellFormed selection free fixed freeIH fixedIH =>
      rw [Subsingleton.elim (terminalComponentFintype (.cut selection free fixed))
        (inferInstance : Fintype (TerminalComponent free ⊕ TerminalComponent fixed))]
      change (∑ terminal : TerminalComponent free ⊕ TerminalComponent fixed,
        (terminalData (.cut selection free fixed) terminal).incidence.atomCount) = _
      rw [Fintype.sum_sum_type]
      change (∑ terminal, (terminalData free terminal).incidence.atomCount) +
        (∑ terminal, (terminalData fixed terminal).incidence.atomCount) = _
      rw [freeIH, fixedIH]
      exact generalCutOutput_atomCount_add data wellFormed selection

/-- The selected nonempty-atom terminal components consume distinct parts
of the original atom budget; no assumption is made on other terminals. -/
theorem selected_card_le_atomCount {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount) :
    selected.card ≤ data.incidence.atomCount := by
  calc
    selected.card = ∑ _terminal ∈ selected, (1 : ℕ) := by simp
    _ ≤ ∑ terminal ∈ selected, (terminalData tree terminal).incidence.atomCount := by
      exact Finset.sum_le_sum (fun terminal member => positive terminal member)
    _ ≤ ∑ terminal, (terminalData tree terminal).incidence.atomCount :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ selected)
    _ = data.incidence.atomCount := sum_terminal_atomCount tree

/-- Total terminal count is bounded by original atoms PLUS the literal
unselected family. Empty components remain in that complementary count. -/
theorem terminalCount_le_atomCount_add_complement
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (positive : ∀ terminal ∈ selected,
      0 < (terminalData tree terminal).incidence.atomCount) :
    terminalCount tree ≤ data.incidence.atomCount + (Finset.univ \ selected).card := by
  have budget := selected_card_le_atomCount tree selected positive
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ selected)
  rw [Finset.card_univ, card_terminalComponent] at partition
  omega

end

end Boltzmann.Molecule.ActualTerminalAtomBudget
