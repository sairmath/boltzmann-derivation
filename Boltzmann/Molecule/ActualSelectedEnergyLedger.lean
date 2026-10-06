module

public import Boltzmann.Molecule.ActualSelectedSingletonSlots
public import Boltzmann.HardSphere.Collision

/-!
# One simultaneous energy ledger for actual selected singletons


Locked arXiv:2408.07818v3, printed94--95, (9.109) and the energy
cancellation used for (9.111). The actual whole-{3} terminal components
supply the SAME atom, presentation, fixed H, same-side free F and opposite
free pair R as ActualSelectedSingletonSlots. These choices, including the
original-star injections, precede dimension, normals and velocities.

The displayed hypotheses are the two fixed-unit-normal collision equations
at the literal bottom/top presentation slots for C and the two serial-copy
equations for O. No local or summed energy equality is assumed. For a
top-fixed component the energy equality is used in reverse; equivalently,
the displayed C equations can be oriented from its fixed side by the
existing unit-normal collision involution. Thus both fixed sides obey the
paper's convention without assuming regular-contact support or a source law.

The result is ONE sum over the selected components, not a repeated
per-target estimate: E(F) + E(H) = E(R). The R carrier is the uniform
opposite pair, including at O-atoms, where both copy equations are used.
The original-star images of F and R are injective and disjoint. H remains
the actual terminal fixed copy; no injectivity of shared anchors, global
exploration cancellation, linear factorization or Proposition9.9 cover is
asserted here. Velocity assignments may be arbitrary compatible terminal
edge families; an actual original assignment is a later specialization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedEnergyLedger

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin
open scoped BigOperators

noncomputable section

/-- Structural choices are made once, before the fixed normals and velocity
assignments. The literal C/O equations imply the simultaneous selected
energy ledger, with no energy-law premise and with both fixed sides. -/
theorem exists_selected_slots_and_energy_ledger
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (three : ∀ terminal ∈ selected,
      (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ) :
    ∃ (atom : (t : ↥selected) → (terminalData tree t.1).incidence.Atom)
      (p : (t : ↥selected) →
        (terminalData tree t.1).incidence.Definition73AtomBranchPresentation (atom t))
      (side : ↥selected → Side)
      (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
      (F : (t : ↥selected) → Definition73StarEdge (terminalData tree t.1).incidence)
      (R : (t : ↥selected) → Fin 2 → Definition73StarEdge (terminalData tree t.1).incidence),
      (∀ t : ↥selected, (terminalData tree t.1).incidence.atomCount = 1) ∧
      (∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
        edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).1) ∧
      (∀ t : ↥selected,
        (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
        (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1) ∧
        ∀ j : Fin 2, (R t j).1 =
          (if side t = .bottom then (p t).topEdgeAtSlot j else (p t).bottomEdgeAtSlot j)) ∧
      (∀ t : ↥selected,
        (terminalData tree t.1).incidence.edgeForm (F t).1 = .nonemptyEnd .free ∧
        ∀ j : Fin 2, (terminalData tree t.1).incidence.edgeForm (R t j).1 = .nonemptyEnd .free) ∧
      Function.Injective (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.1, F t⟩) ∧
      Function.Injective (fun z : ↥selected × Fin 2 =>
        terminalStarSigmaEquiv tree ⟨z.1.1, R z.1 z.2⟩) ∧
      Disjoint (Set.range (fun t : ↥selected => terminalStarSigmaEquiv tree ⟨t.1, F t⟩))
        (Set.range (fun z : ↥selected × Fin 2 =>
          terminalStarSigmaEquiv tree ⟨z.1.1, R z.1 z.2⟩)) ∧
      ∀ (d : ℕ) (omega : ↥selected → Velocity d),
        (∀ t : ↥selected, ‖omega t‖ = 1) →
        ∀ velocity : (t : ↥selected) → (terminalData tree t.1).incidence.Edge → Velocity d,
          (∀ t : ↥selected, (terminalData tree t.1).incidence.atomKind (atom t) = .C →
            velocity t ((p t).topEdgeAtSlot 0) =
              HardSphere.postVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
                (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t) ∧
            velocity t ((p t).topEdgeAtSlot 1) =
              HardSphere.postPartnerVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
                (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t)) →
          (∀ t : ↥selected, (terminalData tree t.1).incidence.atomKind (atom t) = .O →
            velocity t ((p t).topEdgeAtSlot 0) = velocity t ((p t).bottomEdgeAtSlot 0) ∧
            velocity t ((p t).topEdgeAtSlot 1) = velocity t ((p t).bottomEdgeAtSlot 1)) →
          (∑ t : ↥selected, ‖velocity t (F t).1‖ ^ 2) +
              (∑ t : ↥selected, ‖velocity t (H t).1‖ ^ 2) =
            ∑ z : ↥selected × Fin 2, ‖velocity z.1 (R z.1 z.2).1‖ ^ 2 := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint⟩ :=
    ActualSelectedSingletonSlots.exists_selected_singleton_slots tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free,
    injectF, injectR, disjoint, ?_⟩
  intro d omega unit velocity collision copies
  have localEnergy (t : ↥selected) :
      ‖velocity t ((p t).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity t ((p t).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity t ((p t).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity t ((p t).topEdgeAtSlot 1)‖ ^ 2 := by
    cases kind : (terminalData tree t.1).incidence.atomKind (atom t) with
    | C =>
        rw [(collision t kind).1, (collision t kind).2]
        exact (HardSphere.postCollision_energy
          (velocity t ((p t).bottomEdgeAtSlot 0))
          (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t) (unit t)).symm
    | O => rw [(copies t kind).1, (copies t kind).2]
  have selectedEnergy (t : ↥selected) :
      ‖velocity t (F t).1‖ ^ 2 + ‖velocity t (H t).1‖ ^ 2 =
        ‖velocity t (R t 0).1‖ ^ 2 + ‖velocity t (R t 1).1‖ ^ 2 := by
    rcases slots t with ⟨hSlot, fSlot, rSlot⟩
    rw [fSlot, hSlot, rSlot 0, rSlot 1]
    by_cases bottom : side t = .bottom
    · simp only [ite_eq_left bottom]
      simpa only [add_comm] using localEnergy t
    · simp only [ite_eq_right bottom]
      simpa only [add_comm] using (localEnergy t).symm
  calc
    (∑ t : ↥selected, ‖velocity t (F t).1‖ ^ 2) +
        (∑ t : ↥selected, ‖velocity t (H t).1‖ ^ 2) =
        ∑ t : ↥selected, (‖velocity t (F t).1‖ ^ 2 + ‖velocity t (H t).1‖ ^ 2) :=
      Finset.sum_add_distrib.symm
    _ = ∑ t : ↥selected,
        (‖velocity t (R t 0).1‖ ^ 2 + ‖velocity t (R t 1).1‖ ^ 2) :=
      Finset.sum_congr rfl (fun t _ => selectedEnergy t)
    _ = ∑ z : ↥selected × Fin 2, ‖velocity z.1 (R z.1 z.2).1‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

end

end Boltzmann.Molecule.ActualSelectedEnergyLedger
