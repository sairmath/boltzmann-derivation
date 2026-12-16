module

public import Boltzmann.Molecule.ActualSelectedSourceReadback
public import Boltzmann.Molecule.CompatibleRouteLinearSpace
public import Boltzmann.Molecule.ActualTerminalAllEdgeOrigin

/-!
# Genuine original sources in the selected compatible linear space


The actual selected H/R injection is chosen once, before dimension,
selected normals, original fixed values or integrated inputs. All names
in the compatible space are ORIGINAL all-edge coordinates: terminal
H/R/bottom/top and bad-terminal edges use terminalOriginalEdge, while an
original end keeps its literal original label. These are exactly the
carriers used by CompatibleSelectedContraction; its contraction is
uniform in the injective route, so this strengthened route can be used.

The original regular-contact input supplies the proved full-phase route
readback. The selected C equations (9.109) and selected O copies are stated
on the SAME actual terminal states. Unconditional terminal coordinate
readback then proves membership in the homogeneous compatible space.
No readback, energy domination, contraction or all-node normal is assumed.
Unit normals are unnecessary for membership, though needed downstream
for the selected energy ledger. Original fixed velocities remain among
the assignment's variables, and every bad/empty component is retained.

H/R/p and their displayed structural properties are the outputs of the
actual singleton-slot producer. This theorem is a genuine original-source
specialization, not a claim about arbitrary independently assigned
terminal states or the full Proposition9.9 measurable covering set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedCompatibleSource

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualCutTreeRegularContact ActualTerminalAllEdgeOrigin

noncomputable section

/-- One actual route precedes every source assignment. Selected collision
and copy equations imply membership on the literal ORIGINAL edge carrier;
the necessary route equalities are proved from genuine original contact. -/
theorem exists_injective_route_with_original_compatible_source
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
        (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        let velocity := fun (t : ↥selected) (edge : (terminalData tree t.val).incidence.Edge) =>
          ((terminalState tree d originalFixed input t.val).1 edge).2
        (∀ original : data.incidence.Atom,
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
            (presentations original).definition73RegularContactStateSet epsilon) →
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
    ActualSelectedSourceReadback.exists_injective_selected_route_with_source_phase
      tree selected H R uniqueFixed freeR starInjective
  refine ⟨route, injective, ?_⟩
  intro d omega presentations epsilon originalFixed input regular collision copies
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
    have phase := readback d presentations epsilon originalFixed input regular slot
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

end Boltzmann.Molecule.ActualSelectedCompatibleSource
