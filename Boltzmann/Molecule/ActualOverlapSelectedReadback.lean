module

public import Boltzmann.Molecule.ActualSelectedInputRoute
public import Boltzmann.Molecule.ActualOverlapFreeRouteReadback

/-!
# Selected input route on the original overlap-copy locus


The SAME existing structural R-to-H/original-end/bad-edge injection is
chosen before dimension, presentations and concrete source assignments.
Global actual phase readback now requires only original O ordered phase
copies. No radial contact, C collision or normal premise is introduced.
Original fixed inputs, all bad edges and empty components are retained.

This removes the stronger regular-contact premise of the earlier consumer,
not the need to establish the exact copy locus of the paper's associated
variables. Arbitrary ordinary/profile tuples need not lie on this locus.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule.ActualOverlapSelectedReadback

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualTerminalStarOrigin
open ActualCreatedEventOrigin ActualGlobalFreeFixedRoute ActualSelectedInputRoute
open ActualCutTreeRegularContact ActualOverlapFreeRouteReadback

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (selected : Finset (TerminalComponent tree))

local notation "Bad" =>
  Σ terminal : {t : TerminalComponent tree // t ∉ selected},
    (terminalData tree terminal.val).incidence.Edge
local notation "Target" => ↥selected ⊕ (↥(data.incidence.endEdges) ⊕ Bad)
local notation "LocatedEdge" =>
  Σ terminal : TerminalComponent tree, (terminalData tree terminal).incidence.Edge

private theorem fixed_phase (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (location : Σ terminal : TerminalComponent tree,
      Definition73FixedEdge (terminalData tree terminal).incidence) :
    (terminalState tree d originalFixed input location.1).1 location.2.val =
      terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input)
        location.1 location.2 := by
  exact definition73GlueFixedPhase_apply_fixed d (terminalData tree location.1).incidence
    (terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input) location.1)
    (terminalMeasurableEquiv tree d input location.1).1 location.2

/-- A single injective selected route precedes every source assignment.
All three target branches read full phase on the SAME actual terminal chart;
only original O phase-copy equations supply the source readback. -/
theorem exists_injective_selected_route_with_overlap_phase
    (H : (t : ↥selected) → Definition73FixedEdge (terminalData tree t.1).incidence)
    (R : (t : ↥selected) → Fin 2 → Definition73StarEdge (terminalData tree t.1).incidence)
    (uniqueFixed : ∀ (t : ↥selected) (edge : (terminalData tree t.1).incidence.Edge),
      edge ∈ (terminalData tree t.1).incidence.fixedEndEdges ↔ edge = (H t).val)
    (freeR : ∀ (t : ↥selected) (slot : Fin 2),
      (terminalData tree t.1).incidence.edgeForm (R t slot).val = .nonemptyEnd .free)
    (starInjective : Function.Injective (fun input : ↥selected × Fin 2 =>
      terminalStarSigmaEquiv tree ⟨input.1.val, R input.1 input.2⟩)) :
    ∃ route : (↥selected × Fin 2) → Target, Function.Injective route ∧
      ∀ (d : ℕ) (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .O →
          (presentations atom).outgoingPhasePair
              (definition73GlueFixedPhase d data.incidence originalFixed input.1) =
            (presentations atom).incomingPhasePair
              (definition73GlueFixedPhase d data.incidence originalFixed input.1)) →
        ∀ slot : ↥selected × Fin 2,
          (terminalState tree d originalFixed input slot.1.val).1 (R slot.1 slot.2).val =
            match route slot with
            | Sum.inl target => (terminalState tree d originalFixed input target.val).1 (H target).val
            | Sum.inr (Sum.inl original) =>
                definition73GlueFixedPhase d data.incidence originalFixed input.1 original.val
            | Sum.inr (Sum.inr bad) =>
                (terminalState tree d originalFixed input bad.1.val).1 bad.2 := by
  obtain ⟨route, injective, inherited, created⟩ :=
    exists_injective_selected_input_route tree selected H R uniqueFixed freeR starInjective
  refine ⟨route, injective, ?_⟩
  intro d presentations originalFixed input overlap slot
  let reached : TerminalNonemptyFree tree :=
    ⟨slot.1.val, ⟨R slot.1 slot.2, freeR slot.1 slot.2⟩⟩
  have readback := terminal_phase_eq_decoded_origin_of_overlapCopies tree d
    presentations originalFixed input overlap reached
  cases decoded : freeOriginDecode tree reached with
  | inl original =>
      obtain ⟨routed, _⟩ := inherited slot original decoded
      rw [routed]
      simpa only [decoded] using readback
  | inr event =>
      have phase : (terminalState tree d originalFixed input slot.1.val).1
          (R slot.1 slot.2).val =
          terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input)
            (createdFixedLocation tree event).1 (createdFixedLocation tree event).2 := by
        simpa only [decoded] using readback
      rcases created slot event decoded with ⟨target, routed, location⟩ | ⟨target, routed, location⟩
      · rw [routed]
        have value := congrArg
          (fun located : Σ terminal : TerminalComponent tree,
              Definition73FixedEdge (terminalData tree terminal).incidence =>
            terminalFixedParameters tree d originalFixed (terminalMeasurableEquiv tree d input)
              located.1 located.2) location
        exact (phase.trans value).trans (fixed_phase tree d originalFixed input ⟨target.val, H target⟩).symm
      · rw [routed]
        have value := congrArg
          (fun located : LocatedEdge => (terminalState tree d originalFixed input located.1).1 located.2)
          location
        exact (phase.trans (fixed_phase tree d originalFixed input (createdFixedLocation tree event)).symm).trans value

end

end Boltzmann.Molecule.ActualOverlapSelectedReadback
