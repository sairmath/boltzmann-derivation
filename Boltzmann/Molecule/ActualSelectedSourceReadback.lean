module

public import Boltzmann.Molecule.ActualSelectedInputRoute
public import Boltzmann.Molecule.ActualGlobalFreeRouteReadback

/-!
# One actual selected input route with genuine-source phase readback


The selected H/R carriers satisfy exactly the structural facts already
derived by C1771. The C1779 injection is chosen once, before dimension,
presentations, source parameters or input. C1781 then supplies full phase
readback on the SAME original regular-contact input and causal terminal
chart. Selected targets read their actual H edge; inherited targets read
their original end; bad targets read the literal bad terminal edge.

Creation-event Sigma equalities are transported by actual evaluation,
not by a shared-anchor injection or an independent boundary assignment.
All original ends and every bad component remain in the target carrier,
including empty components. No energy inequality, contraction or full
arbitrary selected-only Proposition 9.9 assertion is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false

namespace Boltzmann.Molecule.ActualSelectedSourceReadback

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality ActualTerminalStarOrigin
open ActualCreatedEventOrigin ActualGlobalFreeFixedRoute ActualSelectedInputRoute
open ActualCutTreeRegularContact ActualGlobalFreeRouteReadback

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
only the original regular-contact premise supplies the analytic readback. -/
theorem exists_injective_selected_route_with_source_phase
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
        (epsilon : ℝ) (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (input : Definition73RealAssociatedVariables d data.incidence),
        (∀ atom : data.incidence.Atom,
          (definition73GlueFixedPhase d data.incidence originalFixed input.1, input.2) ∈
            (presentations atom).definition73RegularContactStateSet epsilon) →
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
  intro d presentations epsilon originalFixed input regular slot
  let reached : TerminalNonemptyFree tree :=
    ⟨slot.1.val, ⟨R slot.1 slot.2, freeR slot.1 slot.2⟩⟩
  have readback := terminal_phase_eq_decoded_origin_of_regularContact tree d
    presentations epsilon originalFixed input regular reached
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

end Boltzmann.Molecule.ActualSelectedSourceReadback
