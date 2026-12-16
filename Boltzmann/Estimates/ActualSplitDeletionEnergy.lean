module

public import Boltzmann.Molecule.Definition812CutLocalFactors
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Original energy and velocity product on the actual split-line deletion

Locked arXiv:2408.07818v3, printed93, Proposition9.8 Part3.
The existing standalone free cut reconstructs serial-component lines and
has proved well-formedness for mixed C/O data. Its already constructed
ordered branch family and literal same-source reader transport EACH of
the four velocities. Consequently local energy and the complete retained
incoming product are exactly the original ones. No energy, phase alignment,
line-path, or incoming-product correspondence is supplied as a new premise.
All original empty ends remain in the free output. No singular source or
general O-segment measure identity is asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSplitDeletionEnergy

open Classical
open scoped BigOperators

noncomputable section

/-- Exact ordered velocity-slot transport through the existing split-line
cut and its constructed branch presentations, on either output side. -/
theorem output_slot_velocities
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : Finset data.incidence.Atom) (side : Bool)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (atom : (data.toyCutOutput wellFormed selected side).incidence.Atom) (slot : Fin 2) :
    let family := data.toyCutOutputBranchPresentationFamily wellFormed selected side presentations
    let v := fun edge => velocity (data.toyCutOutputEdgeOriginal wellFormed selected side edge)
    let original := (data.toyCutOutputAtoms wellFormed selected side atom).1
    v ((family atom).bottomEdgeAtSlot slot) =
      velocity ((presentations original).bottomEdgeAtSlot slot) ∧
    v ((family atom).topEdgeAtSlot slot) =
      velocity ((presentations original).topEdgeAtSlot slot) := by
  let state : Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (fun edge => ((0 : Position d), velocity edge), fun _ => 0)
  have pairs := data.toyCutOutputAtomBranchPresentation_phasePairs wellFormed selected side
    (presentations (data.toyCutOutputAtoms wellFormed selected side atom).1) state
  fin_cases slot
  · exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) pairs.1,
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) pairs.2⟩
  · exact ⟨congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) pairs.1,
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) pairs.2⟩

/-- The actual free deletion output retains local energy, each original
incoming factor exactly once, and precisely the original selected atom count. -/
theorem output_local_energy_and_original_product
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (selected : Finset data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom ∈ selected,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    let N := data.toyCutOutput wellFormed selected true
    let family := data.toyCutOutputBranchPresentationFamily wellFormed selected true presentations
    let v := fun edge => velocity (data.toyCutOutputEdgeOriginal wellFormed selected true edge)
    (∀ atom : N.incidence.Atom,
      ‖v ((family atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((family atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖v ((family atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖v ((family atom).topEdgeAtSlot 1)‖ ^ 2) ∧
    (∏ atom : N.incidence.Atom,
      (1 + ‖v ((family atom).bottomEdgeAtSlot 0) - v ((family atom).bottomEdgeAtSlot 1)‖)) =
      (∏ atom ∈ selected,
        (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ∧
    N.incidence.atomCount = selected.card := by
  let N := data.toyCutOutput wellFormed selected true
  let family := data.toyCutOutputBranchPresentationFamily wellFormed selected true presentations
  let v := fun edge => velocity (data.toyCutOutputEdgeOriginal wellFormed selected true edge)
  let names : N.incidence.Atom ≃ ↥selected :=
    (data.toyCutOutputAtoms wellFormed selected true).trans
      (Equiv.subtypeEquivRight fun atom => by simp)
  have bottom (atom : N.incidence.Atom) (slot : Fin 2) :
      v ((family atom).bottomEdgeAtSlot slot) =
        velocity ((presentations (names atom).1).bottomEdgeAtSlot slot) :=
    (output_slot_velocities data wellFormed selected true presentations velocity atom slot).1
  have top (atom : N.incidence.Atom) (slot : Fin 2) :
      v ((family atom).topEdgeAtSlot slot) =
        velocity ((presentations (names atom).1).topEdgeAtSlot slot) :=
    (output_slot_velocities data wellFormed selected true presentations velocity atom slot).2
  refine ⟨?_, ?_, ?_⟩
  · intro atom
    change ‖v _‖ ^ 2 + ‖v _‖ ^ 2 = ‖v _‖ ^ 2 + ‖v _‖ ^ 2
    rw [bottom, bottom, top, top]
    exact localEnergy (names atom).1 (names atom).2
  · change (∏ atom : N.incidence.Atom,
      (1 + ‖v ((family atom).bottomEdgeAtSlot 0) - v ((family atom).bottomEdgeAtSlot 1)‖)) = _
    calc
      _ = ∏ atom : ↥selected,
          (1 + ‖velocity ((presentations atom.1).bottomEdgeAtSlot 0) -
            velocity ((presentations atom.1).bottomEdgeAtSlot 1)‖) := by
        refine Fintype.prod_equiv names _ _ ?_
        intro atom
        rw [bottom, bottom]
      _ = _ := Finset.prod_coe_sort selected (fun atom : data.incidence.Atom =>
        1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖)
  · calc
      _ = Fintype.card N.incidence.Atom := by
        simpa only [RawIncidence.atomFinset, Finset.card_univ] using N.incidence.card_atomFinset.symm
      _ = Fintype.card ↥selected := Fintype.card_congr names
      _ = _ := Fintype.card_coe selected

end

end Boltzmann.Molecule.ActualSplitDeletionEnergy
