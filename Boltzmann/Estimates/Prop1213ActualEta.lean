module

public import Boltzmann.Estimates.Prop1213ActualRootNumeric

/-!
# The printed eta exists from the actual index cap

Repeat the literal finite minimum argument on admissible thin layers.
It uses only the actual index cap, not complete Refinement.WellFormed.
The genuine selector's stopping inequalities then give the original vStar
estimate for this eta, including the empty-middle alternative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- With a present lower selector, actual index bounds construct the
printed eta and its numerical stopping inequality internally. -/
theorem q1213_actual_has_eta_of_some
    (data : MoleculeData) (wf : data.WellFormed) (R : data.layers.Refinement)
    (gamma : ℕ) (K : LayerSelectionConstants)
    (sel : Definition1212 data.layers wf.bondOrientation R gamma K)
    (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (lower : ThinLayer data.layers.bounds) (chosen : sel.zetaD = some lower) :
    b1213HasEta sel := by
  classical
  let candidates : Finset (ThinLayer data.layers.bounds) :=
    (layerSelectionAdmissibleThin data.layers.bounds gamma).filter
      (fun thin => lower.Lt thin ∧ thin.Le sel.upper.zetaZero)
  have contains : ∀ atom : data.incidence.Atom, lower.Lt (R.thinLayer atom) →
      (R.thinLayer atom).Lt sel.upper.zetaU → R.thinLayer atom ∈ candidates := by
    intro atom above below
    have index : (R.thinLayer atom).index < gamma + 2 := by
      change R.index atom < gamma + 2
      have bounded := cap atom
      omega
    exact Finset.mem_filter.mpr
      ⟨(layerSelection_mem_admissibleThin data.layers.bounds gamma _).mpr index,
        above, layerSelection_le_zetaZero_of_lt sel.upper.layerBelow_succ index below⟩
  by_cases nonempty : candidates.Nonempty
  · obtain ⟨eta, member, minimum⟩ := Finset.exists_min_image candidates
      (fun thin : ThinLayer data.layers.bounds => layerSelectionThinCount data.layers.bounds gamma thin) nonempty
    have selected := Finset.mem_filter.mp member
    have index : eta.index < gamma + 2 :=
      (layerSelection_mem_admissibleThin data.layers.bounds gamma eta).mp selected.1
    apply b1213EtaData_some sel lower chosen eta index selected.2.1 selected.2.2
    rw [chosen, b1213Middle_some]
    ext atom
    rw [R.mem_atomsThinIoo, R.mem_atomsThinIcc]
    constructor
    · rintro ⟨retained, above, below⟩
      have admissible := contains atom above below
      refine ⟨retained, ?_, (Finset.mem_filter.mp admissible).2.2⟩
      by_contra tooLow
      have earlier : (R.thinLayer atom).Lt eta := by
        by_contra notEarlier
        exact tooLow ((ThinLayer.not_lt_iff_le (R.thinLayer atom) eta).mp notEarlier)
      exact absurd (layerSelectionThinCount_lt data.layers.bounds gamma earlier index)
        (not_lt.mpr (minimum _ admissible))
    · rintro ⟨retained, above, below⟩
      exact ⟨retained, ThinLayer.lt_of_lt_of_le selected.2.1 above,
        ThinLayer.lt_of_le_of_lt below sel.upper.zetaZero_lt⟩
  · apply b1213EtaData_of_middle_empty sel
    rw [chosen, b1213Middle_some]
    apply Finset.eq_empty_of_forall_notMem
    intro atom member
    have middle := (R.mem_atomsThinIoo lower sel.upper.zetaU atom).mp member
    exact nonempty ⟨R.thinLayer atom, contains atom middle.2.1 middle.2.2⟩

end Boltzmann.HardSphere
