module

public import Boltzmann.Molecule.ActualSelectedSourceReadback
public import Boltzmann.Molecule.ActualRegularLocalEnergy
public import Boltzmann.Estimates.InjectiveEnergyCancellation

/-!
# Actual selected energy cancellation on the genuine regular source


The selected actual whole-{3} terminals supply H/F/R and their presentations
once, before any dimension or assignment. Original regular contact propagates
through the SAME causal terminal chart. Presentation independence reconciles
the chosen singleton slots with the constructed terminal presentations; the
actual C/O contact laws give the exact local energy equality on either fixed
side. Summing gives one simultaneous F+H=R ledger.

The already constructed selected injection and full phase readback count each
H or external target at most once. The finite cancellation theorem removes H,
leaving original end energy plus every edge of every unselected terminal.
All original fixed parameters, real diameters, signed clocks and empty/bad
components remain. There is no supplied collision, energy, readback or
contraction law. This proves the (9.111) inequality on genuine original
regular-contact states, not on arbitrary selected-only P9.9 assignments.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSourceEnergy

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalLocalLaws ActualCutTreeRegularContact
open ActualSelectedSingletonSlots ActualSelectedSourceReadback
open scoped BigOperators

noncomputable section

/-- The selected free edges and their original-star injection are chosen
before every source assignment. Genuine original contact alone then yields
the actual simultaneous energy bound, with all bad terminal edges retained. -/
theorem exists_selected_free_energy_le_original_and_bad
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.val).incidence,
      (∀ t : ↥selected,
        (terminalData tree t.val).incidence.edgeForm (F t).val = .nonemptyEnd .free) ∧
      Function.Injective (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.val, F t⟩) ∧
      ∀ (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (∀ atom : data.incidence.Atom,
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
            (presentations atom).definition73RegularContactStateSet epsilon) →
        (∑ t : ↥selected, ‖((terminalState tree d originalFixed input t.val).1 (F t).val).2‖ ^ 2) ≤
          (∑ edge : ↥(data.incidence.endEdges),
            ‖(definition73GlueFixedPhase d data.incidence originalFixed input.1 edge.val).2‖ ^ 2) +
          ∑ terminal : {t : TerminalComponent tree // t ∉ selected},
            ∑ edge : (terminalData tree terminal.val).incidence.Edge,
              ‖((terminalState tree d originalFixed input terminal.val).1 edge).2‖ ^ 2 := by
  obtain ⟨atom, p, side, H, F, R, _one, uniqueFixed, slots, free, injectF, injectR, _disjoint⟩ :=
    exists_selected_singleton_slots tree selected three
  obtain ⟨route, injective, routePhase⟩ := exists_injective_selected_route_with_source_phase
    tree selected H R uniqueFixed (fun t => (free t).2) injectR
  refine ⟨F, (fun t => (free t).1), injectF, ?_⟩
  intro d presentations epsilon originalFixed input regular
  let velocity (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) : Velocity d :=
    ((terminalState tree d originalFixed input t.val).1 edge).2
  let f : ↥selected → Velocity d := fun t => velocity t (F t).val
  let h : ↥selected → Velocity d := fun t => velocity t (H t).val
  let r : ↥selected × Fin 2 → Velocity d := fun slot => velocity slot.1 (R slot.1 slot.2).val
  let original : ↥(data.incidence.endEdges) → Velocity d := fun edge =>
    (definition73GlueFixedPhase d data.incidence originalFixed input.1 edge.val).2
  let bad : (Σ terminal : {t : TerminalComponent tree // t ∉ selected},
      (terminalData tree terminal.val).incidence.Edge) → Velocity d := fun location =>
    ((terminalState tree d originalFixed input location.1.val).1 location.2).2
  let g := Sum.elim original bad
  have localEnergy (t : ↥selected) :
      ‖velocity t ((p t).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity t ((p t).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity t ((p t).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity t ((p t).topEdgeAtSlot 1)‖ ^ 2 := by
    have contact := terminal_regularContact_of_original tree d presentations epsilon
      originalFixed input regular t.val (atom t)
    have sameSet := RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation (d := d)
        (terminalWellFormed tree t.val).linePathWellFormed
        (terminalPresentations tree presentations t.val (atom t)) (p t) epsilon
    rw [sameSet] at contact
    exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact (p t) epsilon
      (terminalState tree d originalFixed input t.val) contact
  have selectedEnergy (t : ↥selected) :
      ‖f t‖ ^ 2 + ‖h t‖ ^ 2 = ‖r (t, 0)‖ ^ 2 + ‖r (t, 1)‖ ^ 2 := by
    change ‖velocity t (F t).val‖ ^ 2 + ‖velocity t (H t).val‖ ^ 2 =
      ‖velocity t (R t 0).val‖ ^ 2 + ‖velocity t (R t 1).val‖ ^ 2
    rcases slots t with ⟨hSlot, fSlot, rSlot⟩
    rw [fSlot, hSlot, rSlot 0, rSlot 1]
    by_cases bottom : side t = .bottom
    · simp only [ite_eq_left bottom]
      simpa only [add_comm] using localEnergy t
    · simp only [ite_eq_right bottom]
      simpa only [add_comm] using (localEnergy t).symm
  have ledger : (∑ t : ↥selected, ‖f t‖ ^ 2) + (∑ t : ↥selected, ‖h t‖ ^ 2) =
      ∑ slot : ↥selected × Fin 2, ‖r slot‖ ^ 2 := by
    calc
      _ = ∑ t : ↥selected, (‖f t‖ ^ 2 + ‖h t‖ ^ 2) := Finset.sum_add_distrib.symm
      _ = ∑ t : ↥selected, (‖r (t, 0)‖ ^ 2 + ‖r (t, 1)‖ ^ 2) :=
        Finset.sum_congr rfl (fun t _ => selectedEnergy t)
      _ = _ := by simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  have readback (slot : ↥selected × Fin 2) : r slot = Sum.elim h g (route slot) := by
    have phase := congrArg Prod.snd
      (routePhase d presentations epsilon originalFixed input regular slot)
    cases routed : route slot with
    | inl target => simpa only [routed, r, h, g, velocity, original, bad,
        Sum.elim_inl, Sum.elim_inr] using phase
    | inr external =>
        cases external with
        | inl edge => simpa only [routed, r, h, g, velocity, original, bad,
            Sum.elim_inl, Sum.elim_inr] using phase
        | inr location => simpa only [routed, r, h, g, velocity, original, bad,
            Sum.elim_inl, Sum.elim_inr] using phase
  have bound := Estimates.InjectiveEnergyCancellation.sum_energy_le_of_ledger
    route injective f h r g readback ledger
  simpa only [g, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma]
    using bound

end

end Boltzmann.Molecule.ActualSelectedSourceEnergy
