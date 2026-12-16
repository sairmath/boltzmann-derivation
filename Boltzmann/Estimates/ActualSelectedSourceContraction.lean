module

public import Boltzmann.Estimates.CompatibleSelectedContraction
public import Boltzmann.Molecule.ActualSelectedCompatibleSource

/-!
# One contraction for the SAME actual selected source velocities


The actual singleton producer chooses atom/presentation/side/H/F/R once.
Its full geometric conclusions are retained, including the same-side F
slot, its nonempty-free form, the original-star injections and disjoint
F/R ranges. The source-compatible injection is then chosen once before
dimension or selected normals. The contraction producer is uniform in
that route, so no two existential route choices are identified.

With the selected unit normals fixed, ONE continuous linear contraction
is chosen before original fixed values, integrated inputs, diameter or
source presentations. Genuine original regular contact and the selected
C/O equations put the original all-edge velocity assignment in the proved
compatible space. Its coordinate identity becomes the literal actual
selected-F identity by unconditional terminal original-edge readback.

Inputs are tagged original ends plus ALL edges of every bad terminal,
including empty components. Repeated original labels are not erased, and
original fixed values remain variable. No contraction, energy or phase
alignment is assumed. This is the genuine regular-source specialization;
it does not assert the full bare selected-assignment Proposition9.9 scope,
a measurable covering set Y, or a cardinality/volume estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSourceContraction

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin

noncomputable section

/-- Actual geometry is chosen first, then one contraction for each fixed
selected normal family, uniformly over all genuine original source inputs.
Its input and output are the literal terminal/source velocity readings. -/
theorem exists_actual_selected_source_contraction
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
      ∀ (d : ℕ) (omega : ↥selected → Velocity d), (∀ t, ‖omega t‖ = 1) →
        let inputName := Fintype.equivFin (Fin d × Input)
        let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
          (Fintype.equivFin (Fin d × ↥selected)).trans
            (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
        ∃ P : EuclideanSpace ℝ (Fin (Fintype.card (Fin d × Input))) →L[ℝ]
            EuclideanSpace ℝ (Fin (d * selected.card)),
          ‖P‖ ≤ 1 ∧
          ∀ (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
            (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
            (input : Definition73RealAssociatedVariables d data.incidence),
            let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
              ((terminalState tree d originalFixed input t.val).1 edge).2
            let gVelocity : Input → Velocity d := Sum.elim
              (fun original => (definition73GlueFixedPhase d data.incidence
                originalFixed input.1 original.val).2)
              (fun bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
            (∀ original : data.incidence.Atom,
              (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
                (presentations original).definition73RegularContactStateSet epsilon) →
            (∀ t : ↥selected, (terminalData tree t.val).incidence.atomKind (atom t) = .C →
              velocity t ((p t).topEdgeAtSlot 0) =
                HardSphere.postVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
                  (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t) ∧
              velocity t ((p t).topEdgeAtSlot 1) =
                HardSphere.postPartnerVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
                  (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t)) →
            (∀ t : ↥selected, (terminalData tree t.val).incidence.atomKind (atom t) = .O →
              velocity t ((p t).topEdgeAtSlot 0) = velocity t ((p t).bottomEdgeAtSlot 0) ∧
              velocity t ((p t).topEdgeAtSlot 1) = velocity t ((p t).bottomEdgeAtSlot 1)) →
            P (WithLp.toLp 2 (fun i => gVelocity (inputName.symm i).2 (inputName.symm i).1)) =
              WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
                (F (outputName.symm i).2).val (outputName.symm i).1) := by
  obtain ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR,
    disjoint, contractions⟩ :=
    CompatibleSelectedContraction.exists_actual_slots_and_compatible_contraction tree selected three
  refine ⟨atom, p, side, H, F, R, one, fixed, slots, free, injectF, injectR, disjoint, ?_⟩
  dsimp only
  obtain ⟨route, injective, compatible⟩ :=
    ActualSelectedCompatibleSource.exists_injective_route_with_original_compatible_source
      tree selected atom p H R fixed (fun t j => (free t).2 j) injectR
  intro d omega unit
  obtain ⟨P, contractive, readback⟩ := contractions.2 route injective d omega unit
  refine ⟨P, contractive, ?_⟩
  intro presentations epsilon originalFixed input regular collision copies
  let originalVelocity : data.incidence.Edge → Velocity d := fun edge =>
    (definition73GlueFixedPhase d data.incidence originalFixed input.1 edge).2
  have membership := compatible d omega presentations epsilon originalFixed input
    regular collision copies
  have identity := readback ⟨originalVelocity, membership⟩
  let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
  let Input := ↥data.incidence.endEdges ⊕ Bad
  have terminalReader (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge) :
      originalVelocity (terminalOriginalEdge tree terminal edge) =
        ((terminalState tree d originalFixed input terminal).1 edge).2 :=
    (congrArg Prod.snd
      (terminalState_phase_eq_original tree terminal edge d originalFixed input)).symm
  have inputReader (target : Input) :
      originalVelocity (Sum.elim Subtype.val
        (fun bad : Bad => terminalOriginalEdge tree bad.1.val bad.2) target) =
      Sum.elim
        (fun original : ↥data.incidence.endEdges => (definition73GlueFixedPhase d
          data.incidence originalFixed input.1 original.val).2)
        (fun bad : Bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
        target := by
    cases target with
    | inl original => rfl
    | inr bad => exact terminalReader bad.1.val bad.2
  let name := Fintype.equivFin (Fin d × Input)
  let gName : Input → data.incidence.Edge := Sum.elim Subtype.val
    (fun bad : Bad => terminalOriginalEdge tree bad.1.val bad.2)
  let gVelocity : Input → Velocity d := Sum.elim
    (fun original => (definition73GlueFixedPhase d
      data.incidence originalFixed input.1 original.val).2)
    (fun bad : Bad => ((terminalState tree d originalFixed input bad.1.val).1 bad.2).2)
  have inputEq :
      WithLp.toLp 2 (fun i => originalVelocity (gName (name.symm i).2) (name.symm i).1) =
        WithLp.toLp 2 (fun i => gVelocity (name.symm i).2 (name.symm i).1) := by
    congr 1
    funext i
    exact congrArg (fun v : Velocity d => v (name.symm i).1)
      (inputReader (name.symm i).2)
  change P (WithLp.toLp 2
    (fun i => originalVelocity (gName (name.symm i).2) (name.symm i).1)) = _ at identity
  rw [inputEq] at identity
  simpa only [terminalReader] using identity

end

end Boltzmann.Molecule.ActualSelectedSourceContraction
