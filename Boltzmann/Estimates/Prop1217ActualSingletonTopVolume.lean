module

public import Boltzmann.Estimates.Prop1217ActualFrontierSourceVolume

/-!
# Exact native top-pair volume for every actual singleton terminal

The complete actual component has exactly the two top ends of its real
presentation. Their order gives a measurable, volume-preserving chart from
ALL native line phases to its outgoing pair. No empty original component
is removed: the chart concerns this complete atom-bearing terminal only.
Both C and O use the same literal top edges, without reversing clocks,
retagging fixed endpoints or assuming a source identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalLocalLaws
open ActualSingleAtomComponentTopShape
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem terminal_top_shape
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree)
      (_one : (terminalData tree terminal).incidence.atomCount = 1)
      (atom : (terminalData tree terminal).incidence.Atom)
      (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
      (edge : (terminalData tree terminal).incidence.Edge),
      (terminalData tree terminal).incidence.IsTopEnd edge ↔
        edge = p.topEdgeAtSlot 0 ∨ edge = p.topEdgeAtSlot 1 := by
  induction tree with
  | leaf data wf =>
      intro terminal one atom p edge
      exact canonical_singleton_top_shape data wf terminal one atom p edge
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal one atom p edge
      cases terminal with
      | inl terminal => exact ihFree terminal one atom p edge
      | inr terminal => exact ihFixed terminal one atom p edge

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)
  (one : (terminalData tree terminal).incidence.atomCount = 1)
  (atom : (terminalData tree terminal).incidence.Atom)
  (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)

local notation "N" => MoleculeData.incidence (terminalData tree terminal)
local notation "path" => MoleculeData.WellFormed.linePathWellFormed (terminalWellFormed tree terminal)

private def topSlotEquiv : Fin 2 ≃ (N).TopEnd :=
  Equiv.ofBijective (fun slot => ⟨p.topEdgeAtSlot slot, by
    apply (terminal_top_shape tree terminal one atom p _).mpr
    fin_cases slot
    · exact Or.inl rfl
    · exact Or.inr rfl⟩)
    ⟨by
      intro a b equal
      exact p.topEdgeAtSlot_injective path (congrArg Subtype.val equal), by
      intro edge
      rcases (terminal_top_shape tree terminal one atom p edge.1).mp edge.2 with first | second
      · exact ⟨0, Subtype.ext first.symm⟩
      · exact ⟨1, Subtype.ext second.symm⟩⟩

private def lineSlotEquiv : Fin 2 ≃ (N).Line :=
  (topSlotEquiv tree terminal one atom p).trans (path).lineEnds.lineEquivTopEnd.symm

/-- ALL native line phases are precisely the two actual ordered top
phases of this complete singleton terminal. -/
def q1217ActualSingletonTopPhaseChart :
    Definition73LinePhaseConfiguration d (N) ≃ᵐ (PhasePoint d × PhasePoint d) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (N).Line => PhasePoint d)
    (lineSlotEquiv tree terminal one atom p)).symm.trans MeasurableEquiv.finTwoArrow

/-- The native top-pair chart preserves the original finite-product
phase volume with exact coefficient one, for either atom kind. -/
theorem q1217_actual_singleton_top_phase_volume :
    MeasurePreserving (q1217ActualSingletonTopPhaseChart (d := d) tree terminal one atom p)
      (volume : Measure (Definition73LinePhaseConfiguration d (N)))
      (volume : Measure (PhasePoint d × PhasePoint d)) := by
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : (N).Line => PhasePoint d) (lineSlotEquiv tree terminal one atom p)).symm _
  exact (volume_preserving_finTwoArrow (PhasePoint d)).comp reindex

/-- The chart reads the actual outgoing pair from every complete native
raw state, preserving the real edge labels and presentation order. -/
theorem q1217_actual_singleton_top_phase_read
    (state : Definition73AllEdgeRealAssociatedVariables d (N)) :
    q1217ActualSingletonTopPhaseChart tree terminal one atom p
      (fun line => state.1 ((path).lineEnds.topEndOf line).1) =
        p.outgoingPhasePair state.1 := by
  change (state.1 ((path).lineEnds.topEndOf (lineSlotEquiv tree terminal one atom p 0)).1,
    state.1 ((path).lineEnds.topEndOf (lineSlotEquiv tree terminal one atom p 1)).1) = _
  have read (slot : Fin 2) :
      (path).lineEnds.topEndOf (lineSlotEquiv tree terminal one atom p slot) =
        topSlotEquiv tree terminal one atom p slot :=
    (path).lineEnds.lineEquivTopEnd.apply_symm_apply _
  rw [read, read]
  rfl

end

end Boltzmann.HardSphere
