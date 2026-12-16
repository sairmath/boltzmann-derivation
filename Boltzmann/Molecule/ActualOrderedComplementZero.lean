module

public import Boltzmann.Molecule.ActualJointZeroEarlierState
public import Boltzmann.Molecule.Definition818ActualTerminalExecutionOrder

/-!
# Joint zero in the existing actual free-before-fixed component order

Use the already constructed complete terminal enumeration, restricting only
the residual-zero steps to the selected unconsumed carrier. This does not
remove the other terminals from the molecule or its kernel composition.
Coverage is proved from the actual enumeration, not supplied by a caller.
The real source-coordinate fold consequently reaches the same joint zero.

The intended consumer is C2048's actual native output on that same joint
zero source. This connects its pointwise endpoint to the printed component
order; it does not identify a singular measure or certify arbitrary lists
as paper operation sequences. Original fixed parameters and all clocks
are untouched by these ROOT-coordinate changes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOrderedComplementZero

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalExecutionOrder ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualOrderedNativeElimination
open ActualJointZeroFold

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))

local notation "I" => {terminal : TerminalComponent tree // terminal ∈ parts}

/-- The literal subsequence of the existing actual component order. -/
def selectedExecutionOrder : List I :=
  ((terminalExecutionOrder tree).filter
    (fun terminal => decide (terminal ∈ parts))).attach.map
      (fun terminal => ⟨terminal.val, by
        simpa only [decide_eq_true_eq] using (List.mem_filter.mp terminal.property).2⟩)

/-- Actual enumeration supplies every selected residual step. -/
theorem mem_selectedExecutionOrder (i : I) : i ∈ selectedExecutionOrder tree parts := by
  have member : i.val ∈ (terminalExecutionOrder tree).filter
      (fun terminal => decide (terminal ∈ parts)) :=
    List.mem_filter.mpr ⟨mem_terminalExecutionOrder tree i.val, by simp only [i.property, decide_true]⟩
  unfold selectedExecutionOrder
  apply List.mem_map.mpr
  refine ⟨⟨i.val, member⟩, ?_, ?_⟩
  · exact List.mem_attach _ _
  · exact Subtype.ext rfl

/-- In the printed complete-component order, all actual selected source
zeros yield the SAME simultaneous zero, with no coverage premise or inner
limit exchange. The global spectator tuple is retained literally. -/
theorem selectedExecutionOrder_zero_fold
    (incoming outgoing : I → RootCoordinate tree)
    (different : ∀ i : I, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i : I, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i : I, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ)
    (residual : I → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
    let chart := simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d
    (selectedExecutionOrder tree parts).foldl
        (zeroComplement tree parts incoming outgoing different d)
        (chart.symm (residual, spectators)) = chart.symm (0, spectators) :=
  zeroComplement_complete_fold tree parts incoming outgoing different ownIncoming ownOutgoing d
    (selectedExecutionOrder tree parts) (mem_selectedExecutionOrder tree parts) residual spectators

end

end Boltzmann.Molecule.ActualOrderedComplementZero
