module

public import Boltzmann.Molecule.ActualOrderedNativeElimination
public import Boltzmann.Molecule.ActualNonownerNativeCopyFactor

/-!
# The actual copied anchor is an earlier spectator at joint zero

A copied class root need not lie outside the selected outgoing tags. If it
is an earlier outgoing coordinate, joint zero reads the corresponding
earlier incoming spectator instead. The actual tag retraction below makes
that distinction literally, preserves the original coordinate owner, and
fixes every spectator. It uses only the SAME tags/owner facts already
constructed by the actual C2043 source theorem.

The nonowner-copy bond belongs to its original class, whose first owner is
strictly earlier than this terminal. Hence its retracted anchor is earlier
too, and cannot be the incoming spectator of this or any later terminal.
At arbitrary residuals the same readback has one explicit residual offset;
it is independent of spectators and is retained for the full positive-scale
source before the common shrinking limit. Zero is only a specialization.
This supplies actual spectator dependence for the next radial/printed-flux
source application, not a restriction of ambient volume to a zero slice.
All terminal components and unselected root tags remain in the carriers.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualJointZeroAnchor

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition
open ActualTerminalClassStarSource ActualTerminalPartnerSourceChart
open ActualTerminalOwnedChain ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualNonownerNativeCopyFactor ActualOrderedNativeElimination

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}

/-- The actual zero-source retraction. A selected outgoing reads its own
incoming spectator; every other original coordinate keeps its literal tag. -/
def spectatorRetraction (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (coordinate : RootCoordinate tree) :
    {other : RootCoordinate tree // other ∉ Set.range outgoing} :=
  dite (coordinate ∈ Set.range outgoing)
    (fun selected : coordinate ∈ Set.range outgoing =>
    ⟨incoming (Classical.choose selected),
      incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing
        (Classical.choose selected)⟩)
    (fun selected : coordinate ∉ Set.range outgoing => ⟨coordinate, selected⟩)

/-- No new tag choice is made for a known outgoing coordinate. -/
theorem spectatorRetraction_outgoing
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (i : {terminal : TerminalComponent tree // terminal ∈ parts}) :
    spectatorRetraction tree parts incoming outgoing different ownIncoming ownOutgoing
        (outgoing i) =
      ⟨incoming i,
        incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩ :=
  let selected : outgoing i ∈ Set.range outgoing := ⟨i, rfl⟩
  (show spectatorRetraction tree parts incoming outgoing different ownIncoming ownOutgoing
      (outgoing i) =
        ⟨incoming (Classical.choose selected),
          incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing
            (Classical.choose selected)⟩ from dite_eq_left selected).trans
    (Subtype.ext (congrArg incoming
      ((outgoing_injective tree parts outgoing ownOutgoing) (Classical.choose_spec selected))))

/-- The retraction fixes the whole spectator carrier, including untouched
and atom-empty original coordinates. -/
theorem spectatorRetraction_spectator
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (coordinate : {other : RootCoordinate tree // other ∉ Set.range outgoing}) :
    spectatorRetraction tree parts incoming outgoing different ownIncoming ownOutgoing
      coordinate.val = coordinate := dite_eq_right coordinate.property

/-- Replacing an outgoing by its incoming preserves its actual terminal
owner. In particular an earlier outgoing cannot turn into a later anchor. -/
theorem spectatorRetraction_owner
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (coordinate : RootCoordinate tree) :
    rootCoordinateOwner tree
        (spectatorRetraction tree parts incoming outgoing different ownIncoming ownOutgoing
          coordinate).val = rootCoordinateOwner tree coordinate :=
  Classical.byCases
    (fun selected : coordinate ∈ Set.range outgoing =>
      Exists.elim selected (fun i equal => equal ▸
        (congrArg
          (fun tag : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
            rootCoordinateOwner tree tag.val)
          (spectatorRetraction_outgoing tree parts incoming outgoing different
            ownIncoming ownOutgoing i)).trans ((ownIncoming i).trans (ownOutgoing i).symm)))
    (fun selected : coordinate ∉ Set.range outgoing =>
      congrArg
        (fun tag : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
          rootCoordinateOwner tree tag.val)
        (spectatorRetraction_spectator tree parts incoming outgoing different
          ownIncoming ownOutgoing ⟨coordinate, selected⟩))

/-- The literal residual offset of an actual source coordinate: a selected
outgoing keeps its own residual, while every spectator has zero offset.
It depends on no spectator phase and introduces no new coordinate choice. -/
def residualOffset (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (coordinate : RootCoordinate tree)
    (residual : {terminal : TerminalComponent tree // terminal ∈ parts} → PhasePoint d) : PhasePoint d :=
  dite (coordinate ∈ Set.range outgoing)
    (fun selected : coordinate ∈ Set.range outgoing => residual (Classical.choose selected))
    (fun _ : coordinate ∉ Set.range outgoing => 0)

theorem residualOffset_outgoing
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (_ownOutgoing : ∀ i : {terminal : TerminalComponent tree // terminal ∈ parts}, rootCoordinateOwner tree (outgoing i) = i.val)
    (d : ℕ) (residual : {terminal : TerminalComponent tree // terminal ∈ parts} → PhasePoint d) (i : {terminal : TerminalComponent tree // terminal ∈ parts}) :
    residualOffset tree parts outgoing d (outgoing i) residual = residual i :=
  let selected : outgoing i ∈ Set.range outgoing := ⟨i, rfl⟩
  (show residualOffset tree parts outgoing d (outgoing i) residual =
      residual (Classical.choose selected) from dite_eq_left selected).trans
    (congrArg residual ((outgoing_injective tree parts outgoing _ownOutgoing)
      (Classical.choose_spec selected)))

theorem residualOffset_zero
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree) (d : ℕ) (coordinate : RootCoordinate tree) :
    residualOffset tree parts outgoing d coordinate 0 = 0 :=
  Classical.byCases
    (fun selected : coordinate ∈ Set.range outgoing => dite_eq_left selected)
    (fun selected : coordinate ∉ Set.range outgoing => dite_eq_right selected)

/-- The full positive-scale source uses this arbitrary-residual readback.
No ambient integral is replaced by its zero slice. The explicit offset may
be an earlier residual and is constant in every spectator coordinate. -/
theorem jointResidual_readback
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ) (residual : {terminal : TerminalComponent tree // terminal ∈ parts} → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
    (coordinate : RootCoordinate tree) :
    let roots := (simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d).symm (residual, spectators)
    Sum.elim roots.1 roots.2 coordinate =
      residualOffset tree parts outgoing d coordinate residual +
      spectators (spectatorRetraction tree parts incoming outgoing different
        ownIncoming ownOutgoing coordinate) :=
  let read := simultaneousResidualChart_inverse_readback tree parts incoming outgoing
    different ownIncoming ownOutgoing d residual spectators
  Classical.byCases
    (fun selected : coordinate ∈ Set.range outgoing =>
      Exists.elim selected (fun i equal => equal ▸
        (read.1 i).trans
          (congrArg₂
            (fun (offset : PhasePoint d)
              (tag : {other : RootCoordinate tree // other ∉ Set.range outgoing}) =>
                offset + spectators tag)
            (residualOffset_outgoing tree parts outgoing ownOutgoing d residual i).symm
            (spectatorRetraction_outgoing tree parts incoming outgoing different
              ownIncoming ownOutgoing i).symm)))
    (fun selected : coordinate ∉ Set.range outgoing =>
      (read.2 ⟨coordinate, selected⟩).trans
        ((congrArg₂
          (fun (offset : PhasePoint d)
            (tag : {other : RootCoordinate tree // other ∉ Set.range outgoing}) =>
              offset + spectators tag)
          (show residualOffset tree parts outgoing d coordinate residual = 0 from dite_eq_right selected)
          (spectatorRetraction_spectator tree parts incoming outgoing different
            ownIncoming ownOutgoing ⟨coordinate, selected⟩)).trans (zero_add _)).symm)

/-- Exact zero-source readback is a specialization of the full arbitrary-
residual readback, not an inference about a measure on its image. -/
theorem jointZero_readback
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (d : ℕ)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
    (coordinate : RootCoordinate tree) :
    let roots := (simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d).symm (0, spectators)
    Sum.elim roots.1 roots.2 coordinate =
      spectators (spectatorRetraction tree parts incoming outgoing different
        ownIncoming ownOutgoing coordinate) :=
  (jointResidual_readback tree parts incoming outgoing different ownIncoming ownOutgoing
    d 0 spectators coordinate).trans
    ((congrArg
      (fun offset : PhasePoint d => offset + spectators
        (spectatorRetraction tree parts incoming outgoing different
          ownIncoming ownOutgoing coordinate))
      (residualOffset_zero tree parts outgoing d coordinate)).trans (zero_add _))

/-- The actual copied anchor at arbitrary residuals retains a literal
offset, including when its source root was an earlier selected outgoing. -/
theorem copied_anchor_residual_readback
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (terminal : TerminalComponent tree)
    (copy : NonOwnerBondAt tree terminal) (d : ℕ) (residual : {terminal : TerminalComponent tree // terminal ∈ parts} → PhasePoint d)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
    let roots := (simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d).symm (residual, spectators)
    roots.2 copy.1.val = residualOffset tree parts outgoing d (Sum.inr copy.1.val) residual +
      spectators (spectatorRetraction tree parts incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr copy.1.val)) :=
  jointResidual_readback tree parts incoming outgoing different ownIncoming ownOutgoing
    d residual spectators (Sum.inr copy.1.val)

/-- The SAME copied original class root is a literal spectator value after
joint zero, even if its original root tag was an earlier selected outgoing. -/
theorem copied_anchor_readback
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (terminal : TerminalComponent tree)
    (copy : NonOwnerBondAt tree terminal) (d : ℕ)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d) :
    let roots := (simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d).symm (0, spectators)
    roots.2 copy.1.val =
      spectators (spectatorRetraction tree parts incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr copy.1.val)) :=
  jointZero_readback tree parts incoming outgoing different ownIncoming ownOutgoing
    d spectators (Sum.inr copy.1.val)

/-- Actual bond membership and nonownership prove strict precedence;
no separate causal/alignment premise is supplied. -/
theorem copied_anchor_owner_before
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (terminal : TerminalComponent tree)
    (copy : NonOwnerBondAt tree terminal) :
    terminalEquivFin tree (rootCoordinateOwner tree
        (spectatorRetraction tree parts incoming outgoing different ownIncoming ownOutgoing
          (Sum.inr copy.1.val)).val) < terminalEquivFin tree terminal :=
  Eq.mpr
    (congrArg
      (fun owner : TerminalComponent tree =>
        terminalEquivFin tree owner < terminalEquivFin tree terminal)
      (spectatorRetraction_owner tree parts incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr copy.1.val)))
    (lt_of_le_of_ne
      (owner_le_of_mem tree copy.1.val.val
        (splitClass_bondCount_positive tree copy.1.val) terminal copy.2.val
        ((mem_terminalBonds tree copy.1.val.val terminal copy.2.val).mpr copy.2.property))
      (fun equal => copy.1.property ((terminalEquivFin tree).injective equal)))

/-- The actual copied anchor is not the incoming spectator at this or a
later terminal. A possibly earlier outgoing anchor is handled by retraction. -/
theorem copied_anchor_ne_incoming
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (terminal : TerminalComponent tree)
    (copy : NonOwnerBondAt tree terminal) (i : {terminal : TerminalComponent tree // terminal ∈ parts})
    (_later : terminalEquivFin tree terminal ≤ terminalEquivFin tree i.val) :
    spectatorRetraction tree parts incoming outgoing different ownIncoming ownOutgoing
        (Sum.inr copy.1.val) ≠
      ⟨incoming i,
        incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩ :=
  fun equal =>
    (not_lt_of_ge _later)
      (Eq.mp
        (congrArg
          (fun owner : TerminalComponent tree =>
            terminalEquivFin tree owner < terminalEquivFin tree terminal)
          ((congrArg
            (fun coordinate : {other : RootCoordinate tree // other ∉ Set.range outgoing} =>
              rootCoordinateOwner tree coordinate.val) equal).trans (ownIncoming i)))
        (copied_anchor_owner_before tree parts incoming outgoing different
          ownIncoming ownOutgoing terminal copy))

/-- Changing any current/later incoming spectator leaves the SAME actual
copied anchor unchanged at joint zero. This is a pointwise independence
statement for the actual source coordinates, not a singular-source law. -/
theorem copied_anchor_unchanged_of_later_update
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (parts : Finset (TerminalComponent tree))
    (incoming outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val) (terminal : TerminalComponent tree)
    (copy : NonOwnerBondAt tree terminal) (i : {terminal : TerminalComponent tree // terminal ∈ parts})
    (_later : terminalEquivFin tree terminal ≤ terminalEquivFin tree i.val) (d : ℕ)
    (spectators : {other : RootCoordinate tree // other ∉ Set.range outgoing} → PhasePoint d)
    (phase : PhasePoint d) :
    let coordinate : {other : RootCoordinate tree // other ∉ Set.range outgoing} :=
      ⟨incoming i,
        incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩
    let chart := simultaneousResidualChart tree parts incoming outgoing different
      ownIncoming ownOutgoing d
    (chart.symm (0, Function.update spectators coordinate phase)).2 copy.1.val =
      (chart.symm (0, spectators)).2 copy.1.val :=
  let coordinate : {other : RootCoordinate tree // other ∉ Set.range outgoing} :=
    ⟨incoming i,
      incoming_not_selected tree parts incoming outgoing different ownIncoming ownOutgoing i⟩
  (copied_anchor_readback tree parts incoming outgoing different ownIncoming ownOutgoing
    terminal copy d (Function.update spectators coordinate phase)).trans
    ((Function.update_of_ne
      (copied_anchor_ne_incoming tree parts incoming outgoing different
        ownIncoming ownOutgoing terminal copy i _later) phase spectators).trans
      (copied_anchor_readback tree parts incoming outgoing different ownIncoming ownOutgoing
        terminal copy d spectators).symm)

end

end Boltzmann.Molecule.ActualJointZeroAnchor
