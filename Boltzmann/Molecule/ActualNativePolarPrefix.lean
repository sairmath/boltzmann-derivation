module

public import Boltzmann.Molecule.ActualJointWholeProfileConsumer
public import Boltzmann.Molecule.ActualOrderedComplementZero

/-!
# Actual earlier native polar prefixes preserve the next source coordinate

Every step reads its copied anchor from the current reconstructed spectator
tuple, with its full original residual offset. Its exact positive-radius
Jacobian, radial profile and printed negative flux are accumulated once.
The owner theorem already used in C2061 makes an arbitrary later selected
coordinate invisible to all these earlier steps. The complete left fold
therefore commutes with that update, including its accumulated weight.

The final consumer uses the actual selected terminal order filtered by the
literal terminal rank. This is a pointwise prefix result for the next finite
Pi marginal, not a contact limit, an independence certificate or a claim
that an arbitrary list is a legal paper operation sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNativePolarPrefix

open Classical Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalPartnerSourceChart
open ActualTerminalClassStarSource ActualNonownerNativeCopyFactor
open ActualOrderedNativeElimination ActualJointZeroAnchor ActualOrderedComplementZero
open scoped ENNReal InnerProductSpace

noncomputable section

attribute [local instance] Classical.propDecidable

/-- One actual copied-anchor reconstruction and its entire positive-profile
polar weight. The anchor equals the copied ROOT coordinate by the existing
`copied_anchor_residual_readback`, at every residual and spectator tuple. -/
def nativePolarStep
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d)
    (velocity : ↥active → Velocity d) (time : ↥active → ℝ)
    (radius : ↥active → Ioi (0 : ℝ))
    (normal : ↥active → HardSphere.CollisionNormal d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (i : ↥active) :
    ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) × ℝ≥0∞ :=
  let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
    ⟨incoming i, incoming_not_selected tree active incoming outgoing different
      ownIncoming ownOutgoing i⟩
  let anchorTag := spectatorRetraction tree active incoming outgoing different
    ownIncoming ownOutgoing (Sum.inr (copy i).1.val)
  let offset := residualOffset tree active outgoing d (Sum.inr (copy i).1.val) residual
  let anchor := offset + spectators anchorTag
  let phase : PhasePoint d :=
    (anchor.1 + time i • (anchor.2 - velocity i) -
      (radius i).val • (normal i : Velocity d), velocity i)
  let originalAtom := terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
  let weight : ℝ≥0∞ :=
    ENNReal.ofReal ((radius i).val ^ (d - 1)) *
      (radial originalAtom ((radius i).val - epsilon) *
        (ENNReal.ofReal ((radius i).val / epsilon) *
          ENNReal.ofReal (-min (⟪anchor.2 - velocity i, (normal i : Velocity d)⟫_ℝ) 0)))
  (Function.update spectators selected phase, weight)

/-- Execute the displayed list from left to right. Each weight is evaluated
BEFORE its own update on the actual state left by all preceding updates. -/
def nativePolarPrefix
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d)
    (velocity : ↥active → Velocity d) (time : ↥active → ℝ)
    (radius : ↥active → Ioi (0 : ℝ))
    (normal : ↥active → HardSphere.CollisionNormal d)
    (order : List ↥active)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) :
    ({r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d) × ℝ≥0∞ :=
  order.foldl (fun current i =>
    let step := nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual velocity time radius normal current.1 i
    (step.1, current.2 * step.2)) (spectators, 1)

private theorem nativePolarStep_update_later
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d)
    (velocity : ↥active → Velocity d) (time : ↥active → ℝ)
    (radius : ↥active → Ioi (0 : ℝ))
    (normal : ↥active → HardSphere.CollisionNormal d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (i j : ↥active)
    (before : terminalEquivFin tree i.val < terminalEquivFin tree j.val)
    (laterPhase : PhasePoint d) :
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming j, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing j⟩
    nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing atom copy
        d epsilon radial residual velocity time radius normal
        (Function.update spectators selected laterPhase) i =
      (Function.update (nativePolarStep tree active incoming outgoing different ownIncoming
        ownOutgoing atom copy d epsilon radial residual velocity time radius normal spectators i).1
          selected laterPhase,
        (nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
          atom copy d epsilon radial residual velocity time radius normal spectators i).2) := by
  intro selected
  let first : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
    ⟨incoming i, incoming_not_selected tree active incoming outgoing different
      ownIncoming ownOutgoing i⟩
  have selectedDifferent : first ≠ selected := by
    intro equal
    have same : i.val = j.val := (ownIncoming i).symm.trans
      ((congrArg (rootCoordinateOwner tree) (congrArg Subtype.val equal)).trans (ownIncoming j))
    exact (ne_of_lt before) (congrArg (terminalEquivFin tree) same)
  have anchorDifferent := copied_anchor_ne_incoming tree active incoming outgoing different
    ownIncoming ownOutgoing i.val (copy i) j (le_of_lt before)
  have anchorRead : Function.update spectators selected laterPhase
      (spectatorRetraction tree active incoming outgoing different ownIncoming ownOutgoing
        (Sum.inr (copy i).1.val)) =
      spectators (spectatorRetraction tree active incoming outgoing different ownIncoming
        ownOutgoing (Sum.inr (copy i).1.val)) :=
    Function.update_of_ne anchorDifferent laterPhase spectators
  unfold nativePolarStep
  dsimp only
  rw [anchorRead]
  apply Prod.ext
  · exact Function.update_comm selectedDifferent.symm laterPhase _ spectators
  · rfl

/-- Every actual earlier polar reconstruction commutes with a later selected
spectator replacement. The second component states that the ENTIRE exact
prefix weight is unchanged, including all radius Jacobians and epsilon ratios.
No zero residual, contact radius, source equality or alignment premise occurs. -/
theorem nativePolarPrefix_update_later
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d)
    (velocity : ↥active → Velocity d) (time : ↥active → ℝ)
    (radius : ↥active → Ioi (0 : ℝ))
    (normal : ↥active → HardSphere.CollisionNormal d)
    (order : List ↥active) (later : ↥active)
    (earlier : ∀ i ∈ order,
      terminalEquivFin tree i.val < terminalEquivFin tree later.val)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (laterPhase : PhasePoint d) :
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming later, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing later⟩
    nativePolarPrefix tree active incoming outgoing different ownIncoming ownOutgoing atom copy
        d epsilon radial residual velocity time radius normal order
        (Function.update spectators selected laterPhase) =
      (Function.update (nativePolarPrefix tree active incoming outgoing different ownIncoming
        ownOutgoing atom copy d epsilon radial residual velocity time radius normal order spectators).1
          selected laterPhase,
        (nativePolarPrefix tree active incoming outgoing different ownIncoming ownOutgoing
          atom copy d epsilon radial residual velocity time radius normal order spectators).2) := by
  intro selected
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let advance := fun (current : (S → PhasePoint d) × ℝ≥0∞) (i : ↥active) =>
    let step := nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual velocity time radius normal current.1 i
    (step.1, current.2 * step.2)
  let update := fun current : (S → PhasePoint d) × ℝ≥0∞ =>
    (Function.update current.1 selected laterPhase, current.2)
  have stepComm (current : (S → PhasePoint d) × ℝ≥0∞) (i : ↥active)
      (before : terminalEquivFin tree i.val < terminalEquivFin tree later.val) :
      advance (update current) i = update (advance current i) := by
    have step := nativePolarStep_update_later tree active incoming outgoing different
      ownIncoming ownOutgoing atom copy d epsilon radial residual velocity time radius normal
      current.1 i later before laterPhase
    dsimp only at step
    dsimp only [advance, update]
    rw [step]
  have foldComm : ∀ earlierList : List ↥active,
      (∀ i ∈ earlierList, terminalEquivFin tree i.val < terminalEquivFin tree later.val) →
      ∀ current : (S → PhasePoint d) × ℝ≥0∞,
        earlierList.foldl advance (update current) = update (earlierList.foldl advance current) := by
    intro earlierList
    induction earlierList with
    | nil => intro _ current; rfl
    | cons i tail ih =>
        intro before current
        change tail.foldl advance (advance (update current) i) =
          update (tail.foldl advance (advance current i))
        rw [stepComm current i (before i List.mem_cons_self)]
        exact ih (fun k hk => before k (List.mem_cons_of_mem i hk)) (advance current i)
  exact foldComm order earlier (spectators, 1)

/-- The literal existing terminal enumeration supplies the earlier-prefix
condition internally. Filtering selects only these polar steps; it does not
delete the other terminals, their fixed data, clocks or empty components. -/
theorem actualEarlierPolarPrefix_update_later
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d)
    (velocity : ↥active → Velocity d) (time : ↥active → ℝ)
    (radius : ↥active → Ioi (0 : ℝ))
    (normal : ↥active → HardSphere.CollisionNormal d)
    (later : ↥active)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (laterPhase : PhasePoint d) :
    let earlierList := (selectedExecutionOrder tree active).filter
      (fun i => decide (terminalEquivFin tree i.val < terminalEquivFin tree later.val))
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming later, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing later⟩
    nativePolarPrefix tree active incoming outgoing different ownIncoming ownOutgoing atom copy
        d epsilon radial residual velocity time radius normal earlierList
        (Function.update spectators selected laterPhase) =
      (Function.update (nativePolarPrefix tree active incoming outgoing different ownIncoming
        ownOutgoing atom copy d epsilon radial residual velocity time radius normal earlierList spectators).1
          selected laterPhase,
        (nativePolarPrefix tree active incoming outgoing different ownIncoming ownOutgoing
          atom copy d epsilon radial residual velocity time radius normal earlierList spectators).2) := by
  intro earlierList selected
  apply nativePolarPrefix_update_later tree active incoming outgoing different ownIncoming ownOutgoing
    atom copy d epsilon radial residual velocity time radius normal earlierList later
      (spectators := spectators) (laterPhase := laterPhase)
  intro i hi
  simpa only [decide_eq_true_eq] using (List.mem_filter.mp hi).2

end

end Boltzmann.Molecule.ActualNativePolarPrefix
