module

public import Boltzmann.Molecule.ActualSelectedEnergyLedger
public import Boltzmann.Molecule.ActualSelectedInputRoute
public import Boltzmann.Estimates.InjectiveEnergyCancellation
public import Boltzmann.Molecule.CompatibleRouteLinearSpace
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin

/-!
# One contraction for compatible actual selected velocity readings


The SAME actual singleton choices precede dimension, normals and original
velocity assignments. The actual origin decoder supplies an injective
R-to-H-or-input route. For every such route, the concrete compatible space
imposes precisely its readback and the selected C/O equations. The C1774
ledger and C1777 cancellation derive uniform energy domination; the
existing range-extension theorem then constructs one contraction.

All readings use the SAME original all-edge assignment through the proved
terminalOriginalEdge names. Original fixed velocities stay variable. The
input is the tagged original ends plus every edge of each bad terminal,
including empty components. Repeated original labels do not invalidate
the enlarged-coordinate bound. No equality with the paper's set-union G
is asserted. Both flattened dimensions are literal, and may be zero.

The contraction clause is uniform in the route, so a route strengthened
with actual source readback may be used without identifying two separately
chosen existential witnesses. Source membership and the final measurable
Y set are separate consumers; neither is assumed or claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CompatibleSelectedContraction

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalAllEdgeOrigin
open scoped BigOperators

noncomputable section

private def flattenedRead {E I : Type*} {d n : ℕ}
    (space : Submodule ℝ (E → Velocity d)) (name : I → E)
    (enumeration : Fin d × I ≃ Fin n) : space →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i => x.val (name (enumeration.symm i).2)
    (enumeration.symm i).1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_flattenedRead_sq {E I : Type*} [Fintype I] {d n : ℕ}
    (space : Submodule ℝ (E → Velocity d)) (name : I → E)
    (enumeration : Fin d × I ≃ Fin n) (x : space) :
    ‖flattenedRead space name enumeration x‖ ^ 2 = ∑ i : I, ‖x.val (name i)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i : Fin n,
    ‖x.val (name (enumeration.symm i).2) (enumeration.symm i).1‖ ^ 2) = _
  calc
    _ = ∑ z : Fin d × I, ‖x.val (name z.2) z.1‖ ^ 2 := enumeration.symm.sum_comp _
    _ = ∑ i : I, ∑ j : Fin d, ‖x.val (name i) j‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ i : I, ‖x.val (name i)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]

/-- Actual selected slots and an actual injective input route exist before
analytic variables. Every injective route on these SAME carriers induces
one contraction, valid on the entire concrete compatible linear space. -/
theorem exists_actual_slots_and_compatible_contraction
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
      let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
        (terminalData tree terminal.val).incidence.Edge
      let Input := ↥data.incidence.endEdges ⊕ Bad
      let hName := fun t : ↥selected => terminalOriginalEdge tree t.val (H t).val
      let fName := fun t : ↥selected => terminalOriginalEdge tree t.val (F t).val
      let rName := fun z : ↥selected × Fin 2 => terminalOriginalEdge tree z.1.val (R z.1 z.2).val
      let gName : Input → data.incidence.Edge := Sum.elim Subtype.val
        (fun bad => terminalOriginalEdge tree bad.1.val bad.2)
      let bottom := fun (t : ↥selected) (j : Fin 2) =>
        terminalOriginalEdge tree t.val ((p t).bottomEdgeAtSlot j)
      let top := fun (t : ↥selected) (j : Fin 2) =>
        terminalOriginalEdge tree t.val ((p t).topEdgeAtSlot j)
      let kind := fun t : ↥selected => (terminalData tree t.val).incidence.atomKind (atom t)
      (∃ route : (↥selected × Fin 2) → ↥selected ⊕ Input, Function.Injective route) ∧
      ∀ (route : (↥selected × Fin 2) → ↥selected ⊕ Input), Function.Injective route →
        ∀ (d : ℕ) (omega : ↥selected → Velocity d), (∀ t, ‖omega t‖ = 1) →
          let space := CompatibleRouteLinearSpace.compatibleSpace d
            hName rName gName route bottom top kind omega
          let inputName := Fintype.equivFin (Fin d × Input)
          let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
            (Fintype.equivFin (Fin d × ↥selected)).trans
              (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
          ∃ P : EuclideanSpace ℝ (Fin (Fintype.card (Fin d × Input))) →L[ℝ]
              EuclideanSpace ℝ (Fin (d * selected.card)),
            ‖P‖ ≤ 1 ∧ ∀ x : space,
              P (WithLp.toLp 2 (fun i => x.val (gName (inputName.symm i).2)
                (inputName.symm i).1)) =
                WithLp.toLp 2 (fun i => x.val (fName (outputName.symm i).2)
                  (outputName.symm i).1) := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, ledger⟩ :=
    ActualSelectedEnergyLedger.exists_selected_slots_and_energy_ledger tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free,
    injectF, injectR, disjoint, ?_⟩
  dsimp only
  obtain ⟨actualRoute, actualInjective, _inherited, _created⟩ :=
    ActualSelectedInputRoute.exists_injective_selected_input_route tree selected H R
      fixed (fun t j => (free t).2 j) injectR
  refine ⟨⟨actualRoute, actualInjective⟩, ?_⟩
  intro route injective d omega unit
  let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
  let Input := ↥data.incidence.endEdges ⊕ Bad
  let hName := fun t : ↥selected => terminalOriginalEdge tree t.val (H t).val
  let fName := fun t : ↥selected => terminalOriginalEdge tree t.val (F t).val
  let rName := fun z : ↥selected × Fin 2 => terminalOriginalEdge tree z.1.val (R z.1 z.2).val
  let gName : Input → data.incidence.Edge := Sum.elim Subtype.val
    (fun bad => terminalOriginalEdge tree bad.1.val bad.2)
  let bottom := fun (t : ↥selected) (j : Fin 2) =>
    terminalOriginalEdge tree t.val ((p t).bottomEdgeAtSlot j)
  let top := fun (t : ↥selected) (j : Fin 2) =>
    terminalOriginalEdge tree t.val ((p t).topEdgeAtSlot j)
  let kind := fun t : ↥selected => (terminalData tree t.val).incidence.atomKind (atom t)
  let space := CompatibleRouteLinearSpace.compatibleSpace d
    hName rName gName route bottom top kind omega
  let inputName := Fintype.equivFin (Fin d × Input)
  let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
    (Fintype.equivFin (Fin d × ↥selected)).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  let f := flattenedRead space fName outputName
  let g := flattenedRead space gName inputName
  have dominated (x : space) : ‖f x‖ ≤ ‖g x‖ := by
    have compatible := (CompatibleRouteLinearSpace.mem_compatibleSpace_iff d
      hName rName gName route bottom top kind omega x.val).mp x.property
    let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
      x.val (terminalOriginalEdge tree t.val edge)
    have selectedLedger := ledger d omega unit velocity compatible.2.1 compatible.2.2
    have energy := Estimates.InjectiveEnergyCancellation.sum_energy_le_of_ledger
      route injective (fun t => velocity t (F t).val) (fun t => velocity t (H t).val)
      (fun z => velocity z.1 (R z.1 z.2).val) (fun i => x.val (gName i))
      compatible.1 selectedLedger
    have squared : ‖f x‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
      change ‖flattenedRead space fName outputName x‖ ^ 2 ≤
        ‖flattenedRead space gName inputName x‖ ^ 2
      rw [norm_flattenedRead_sq, norm_flattenedRead_sq]
      exact energy
    exact (sq_le_sq₀ (norm_nonneg (f x)) (norm_nonneg (g x))).mp squared
  obtain ⟨P, contractive, readback⟩ :=
    Estimates.ContractiveLinearFactorization.exists_contractive_factor_of_norm_le
      (d * selected.card) (Fintype.card (Fin d × Input)) f g dominated
  exact ⟨P, contractive, readback⟩

end

end Boltzmann.Molecule.CompatibleSelectedContraction
