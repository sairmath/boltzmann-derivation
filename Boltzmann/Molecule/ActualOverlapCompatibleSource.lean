module

public import Boltzmann.Molecule.ActualOverlapSelectedReadback
public import Boltzmann.Molecule.CompatibleRouteLinearSpace
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin

/-!
# Original overlap-copy sources in the selected compatible linear space


One actual injective route is chosen before dimension, selected normals,
source presentations and velocities. Original O phase-copy equations give
its exact source readback through the entire actual cut tree. Selected
C/O equations (9.109) then give membership in the EXISTING homogeneous
compatible space on original edges; original fixed values stay variables.

No radial/C-contact law, epsilon, all-node normals, assumed readback,
energy inequality or contraction is added. The copy locus still needs
its exact associated-variable/source realization for the full paper
application; arbitrary finite profiles are not asserted to satisfy it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOverlapCompatibleSource

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin

noncomputable section

/-- Original O phase copies and the printed selected C/O equations give
actual membership on the SAME original-edge linear carrier. -/
theorem exists_injective_route_with_overlap_compatible_source
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))
    (atom : (t : ↥selected) → (terminalData tree t.1).incidence.Atom)
    (p : (t : ↥selected) →
      (terminalData tree t.1).incidence.Definition73AtomBranchPresentation (atom t))
    (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
    (R : (t : ↥selected) → Fin 2 → Definition73StarEdge (terminalData tree t.1).incidence)
    (uniqueFixed : ∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
      edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).val)
    (freeR : ∀ (t : ↥selected) (slot : Fin 2),
      (terminalData tree t.1).incidence.edgeForm (R t slot).val = .nonemptyEnd .free)
    (starInjective : Function.Injective (fun input : ↥selected × Fin 2 =>
      terminalStarSigmaEquiv tree ⟨input.1.val, R input.1 input.2⟩)) :
    let Bad := Σ terminal : {t : TerminalComponent tree // t ∉ selected},
      (terminalData tree terminal.val).incidence.Edge
    let Input := ↥data.incidence.endEdges ⊕ Bad
    let hName := fun t : ↥selected => terminalOriginalEdge tree t.val (H t).val
    let rName := fun z : ↥selected × Fin 2 => terminalOriginalEdge tree z.1.val (R z.1 z.2).val
    let gName : Input → data.incidence.Edge := Sum.elim Subtype.val
      (fun bad => terminalOriginalEdge tree bad.1.val bad.2)
    let bottom := fun (t : ↥selected) (j : Fin 2) =>
      terminalOriginalEdge tree t.val ((p t).bottomEdgeAtSlot j)
    let top := fun (t : ↥selected) (j : Fin 2) =>
      terminalOriginalEdge tree t.val ((p t).topEdgeAtSlot j)
    let kind := fun t : ↥selected => (terminalData tree t.val).incidence.atomKind (atom t)
    ∃ route : (↥selected × Fin 2) → ↥selected ⊕ Input, Function.Injective route ∧
      ∀ (d : ℕ) (omega : ↥selected → Velocity d)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
          ((terminalState tree d originalFixed input t.val).1 edge).2
        (∀ original : data.incidence.Atom, data.incidence.atomKind original = .O →
          (presentations original).outgoingPhasePair
              (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
            (presentations original).incomingPhasePair
              (definition73GlueFixedPhase d data.incidence originalFixed input.1)) →
        (∀ t : ↥selected, kind t = .C →
          velocity t ((p t).topEdgeAtSlot 0) =
            HardSphere.postVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
              (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t) ∧
          velocity t ((p t).topEdgeAtSlot 1) =
            HardSphere.postPartnerVelocity (velocity t ((p t).bottomEdgeAtSlot 0))
              (velocity t ((p t).bottomEdgeAtSlot 1)) (omega t)) →
        (∀ t : ↥selected, kind t = .O →
          velocity t ((p t).topEdgeAtSlot 0) = velocity t ((p t).bottomEdgeAtSlot 0) ∧
          velocity t ((p t).topEdgeAtSlot 1) = velocity t ((p t).bottomEdgeAtSlot 1)) →
        (fun edge => (definition73GlueFixedPhase d data.incidence originalFixed input.1 edge).2) ∈
          CompatibleRouteLinearSpace.compatibleSpace d
            hName rName gName route bottom top kind omega := by
  dsimp only
  obtain ⟨route, injective, readback⟩ :=
    ActualOverlapSelectedReadback.exists_injective_selected_route_with_overlap_phase
      tree selected H R uniqueFixed freeR starInjective
  refine ⟨route, injective, ?_⟩
  intro d omega presentations originalFixed input overlap collision copies
  have reader (terminal : TerminalComponent tree)
      (edge : (terminalData tree terminal).incidence.Edge) :
      ((terminalState tree d originalFixed input terminal).1 edge).2 =
        (definition73GlueFixedPhase d data.incidence originalFixed input.1
          (terminalOriginalEdge tree terminal edge)).2 :=
    congrArg Prod.snd
      (terminalState_phase_eq_original tree terminal edge d originalFixed input)
  rw [CompatibleRouteLinearSpace.mem_compatibleSpace_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro slot
    have phase := readback d presentations originalFixed input overlap slot
    cases routed : route slot with
    | inl target =>
        rw [routed] at phase
        exact (reader slot.1.val (R slot.1 slot.2).val).symm.trans
          ((congrArg Prod.snd phase).trans (reader target.val (H target).val))
    | inr target =>
        cases target with
        | inl original =>
            rw [routed] at phase
            exact (reader slot.1.val (R slot.1 slot.2).val).symm.trans
              (congrArg Prod.snd phase)
        | inr bad =>
            rw [routed] at phase
            exact (reader slot.1.val (R slot.1 slot.2).val).symm.trans
              ((congrArg Prod.snd phase).trans (reader bad.1.val bad.2))
  · intro t isC
    simpa only [reader] using collision t isC
  · intro t isO
    simpa only [reader] using copies t isO

end

end Boltzmann.Molecule.ActualOverlapCompatibleSource
