module

public import Boltzmann.Molecule.ActualFinitePrefixIntegral
public import Boltzmann.Molecule.ActualPrefixFreshness
public import Boltzmann.Molecule.ActualOriginalNativeRadialFlux

/-!
# The actual next finite polar-prefix source and radial/flux factor

The attached C2073 prefix uses only its own angular parameters. Its actual
next spectator is unchanged; replacing that spectator commutes with the
entire reconstruction and preserves the entire earlier weight. The copied
anchor is consequently independent of this replacement. Original clocks
and the finite original radial/flux remainder are read without a new source
law. The local nativeIncoming argument is the retained output of the SAME
C2054 witness, not an independently assumed global source interface.

All statements hold on the full spectator tuple used inside the literal
C2073 lmarginal, hence also on its updateFinset-filled retained input. No
outside normal completion, nonempty carrier, contact law or limit is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFinitePrefixRadialReadback

open Classical Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualCutTreeRegularContact ActualTerminalClassStarSource
open ActualTerminalPartnerSourceChart ActualTerminalAtomPartition ActualTerminalLocalLaws
open ActualNonownerNativeCopyFactor ActualOrderedNativeElimination ActualJointZeroAnchor
open ActualOrderedComplementZero ActualNativePolarPrefix ActualFinitePrefixIntegral
open ActualPrefixFreshness ActualOriginalNativeRadialFlux FiniteOriginalRadialRemainder
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private theorem attachedPrefix_update_next
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (phase : PhasePoint d) :
    let next := (selectedExecutionOrder tree active)[m]'hasNext
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming next, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing next⟩
    let rebuild := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta
    rebuild (Function.update spectators selected phase) =
      (Function.update (rebuild spectators).1 selected phase, (rebuild spectators).2) := by
  intro next selected rebuild
  let S := {r : RootCoordinate tree // r ∉ Set.range outgoing}
  let advance := fun (current : (S → PhasePoint d) × ℝ≥0∞)
      (i : PrefixIndex tree active m) =>
    let step := nativePolarStep tree active incoming outgoing different ownIncoming ownOutgoing
      atom copy d epsilon radial residual (fun _ => (theta i).1) (fun _ => (theta i).2.1)
      (fun _ => (theta i).2.2.1) (fun _ => (theta i).2.2.2) current.1 i.val
    (step.1, current.2 * step.2)
  let replace := fun current : (S → PhasePoint d) × ℝ≥0∞ =>
    (Function.update current.1 selected phase, current.2)
  have stepComm (current : (S → PhasePoint d) × ℝ≥0∞)
      (i : PrefixIndex tree active m) :
      advance (replace current) i = replace (advance current i) := by
    have before : terminalEquivFin tree i.val.val < terminalEquivFin tree next.val :=
      (actualPrefix_next_fresh_and_earlier tree active m hasNext).2 i.val i.property
    have step := nativePolarPrefix_update_later tree active incoming outgoing different
      ownIncoming ownOutgoing atom copy d epsilon radial residual
      (fun _ => (theta i).1) (fun _ => (theta i).2.1)
      (fun _ => (theta i).2.2.1) (fun _ => (theta i).2.2.2) [i.val] next
      (by
        intro k member
        rcases List.mem_singleton.mp member with rfl
        exact before) current.1 phase
    simp only [nativePolarPrefix, List.foldl_cons, List.foldl_nil, one_mul] at step
    dsimp only [advance, replace]
    exact congrArg (fun value : (S → PhasePoint d) × ℝ≥0∞ =>
      (value.1, current.2 * value.2)) step
  exact List.foldl_hom replace (g₁ := advance) (g₂ := advance)
    (l := ((selectedExecutionOrder tree active).take m).attach)
    (init := (spectators, 1)) stepComm

private theorem attachedClocks_read_next
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (d : ℕ) (m : ℕ) (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d)
    (times : data.incidence.Atom → ℝ) :
    let next := (selectedExecutionOrder tree active)[m]'hasNext
    let originalAtom := terminalAtomSigmaEquiv tree ⟨next.val, atom next⟩
    prefixClocks tree active atom d m theta times originalAtom = times originalAtom := by
  intro next originalAtom
  let advance := fun (current : data.incidence.Atom → ℝ) (i : PrefixIndex tree active m) =>
    Function.update current (terminalAtomSigmaEquiv tree ⟨i.val.val, atom i.val⟩) (theta i).2.1
  have different (i : PrefixIndex tree active m) :
      originalAtom ≠ terminalAtomSigmaEquiv tree ⟨i.val.val, atom i.val⟩ := by
    intro equal
    have sameTerminal : next.val = i.val.val :=
      congrArg Sigma.fst ((terminalAtomSigmaEquiv tree).injective equal)
    have same : next = i.val := Subtype.ext sameTerminal
    apply (actualPrefix_next_fresh_and_earlier tree active m hasNext).1
    change next ∈ (List.take m (selectedExecutionOrder tree active)).toFinset
    rw [same]
    exact List.mem_toFinset.mpr i.property
  have preserve : ∀ indices : List (PrefixIndex tree active m),
      ∀ current : data.incidence.Atom → ℝ,
        (indices.foldl advance current) originalAtom = current originalAtom := by
    intro indices
    induction indices with
    | nil => intro current; rfl
    | cons i tail ih =>
        intro current
        change (tail.foldl advance (advance current i)) originalAtom = current originalAtom
        rw [ih]
        exact Function.update_of_ne (different i) (theta i).2.1 current
  exact preserve ((selectedExecutionOrder tree active).take m).attach times

/-- The actual next input survives the attached prefix. Replacing it
preserves the full prefix weight, leaves its genuine copied anchor unchanged,
and does not overwrite its original signed clock. No extra order oracle is
supplied: all earlier ranks come from the actual take-m enumeration. -/
theorem actualPrefix_next_source_readback
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (d : ℕ) (epsilon : ℝ) (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d)
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (times : data.incidence.Atom → ℝ) :
    let next := (selectedExecutionOrder tree active)[m]'hasNext
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming next, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing next⟩
    let rebuild := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta
    let anchorTag := spectatorRetraction tree active incoming outgoing different
      ownIncoming ownOutgoing (Sum.inr (copy next).1.val)
    let anchor := fun sp => residualOffset tree active outgoing d
      (Sum.inr (copy next).1.val) residual + (rebuild sp).1 anchorTag
    (rebuild spectators).1 selected = spectators selected ∧
      (∀ phase : PhasePoint d, rebuild (Function.update spectators selected phase) =
        (Function.update (rebuild spectators).1 selected phase, (rebuild spectators).2)) ∧
      (∀ phase : PhasePoint d, anchor (Function.update spectators selected phase) =
        anchor spectators) ∧
      prefixClocks tree active atom d m theta times
          (terminalAtomSigmaEquiv tree ⟨next.val, atom next⟩) =
        times (terminalAtomSigmaEquiv tree ⟨next.val, atom next⟩) := by
  intro next selected rebuild anchorTag anchor
  have commute := attachedPrefix_update_next tree active incoming outgoing different ownIncoming
    ownOutgoing atom copy d epsilon radial residual m hasNext theta spectators
  change ∀ phase : PhasePoint d, rebuild (Function.update spectators selected phase) =
    (Function.update (rebuild spectators).1 selected phase, (rebuild spectators).2) at commute
  have unchanged := commute (spectators selected)
  rw [Function.update_eq_self] at unchanged
  have read := congrArg (fun current => current.1 selected) unchanged
  simp only [Function.update_self] at read
  refine ⟨read, commute, ?_, attachedClocks_read_next tree active atom d m hasNext theta times⟩
  intro phase
  have anchorDifferent : anchorTag ≠ selected :=
    copied_anchor_ne_incoming tree active incoming outgoing different ownIncoming ownOutgoing
      next.val (copy next) next (le_refl _)
  dsimp only [anchor]
  rw [commute phase]
  dsimp only
  rw [Function.update_of_ne anchorDifferent]

/-- The next actual finite remainder factors at its native copied anchor
and untouched incoming spectator. The explicit original vector mask stays
fixed, both Bool vector factors and the SAME Q remain in the successor
remainder, and every original clock is retained by the actual prefix fold.

`nativeIncoming` is local retained witness data from C2054/C2073, not a new
source identity. A later actual integral consumer must instantiate it from
that SAME once-chosen producer. No profile-limit assertion is made here. -/
theorem actualPrefix_next_finite_radial_factor
    {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (active : Finset (TerminalComponent tree))
    (incoming outgoing : ↥active → RootCoordinate tree)
    (different : ∀ i, incoming i ≠ outgoing i)
    (ownIncoming : ∀ i, rootCoordinateOwner tree (incoming i) = i.val)
    (ownOutgoing : ∀ i, rootCoordinateOwner tree (outgoing i) = i.val)
    (atom : (i : ↥active) → (terminalData tree i.val).incidence.Atom)
    (copy : (i : ↥active) → NonOwnerBondAt tree i.val)
    (common : data.incidence.Definition73AtomBranchPresentationFamily)
    (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (epsilon : ℝ) (mask : Finset (data.incidence.Atom × Bool))
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (residual : ↥active → PhasePoint d) (m : ℕ)
    (hasNext : m < (selectedExecutionOrder tree active).length)
    (theta : PrefixIndex tree active m → Angular d)
    (nativeIncoming : ∀ (times : data.incidence.Atom → ℝ) (roots : RootBlocks tree d),
      let next := (selectedExecutionOrder tree active)[m]'hasNext
      let native := terminalState tree d fixed
        (starReader tree d (rootBlockReader tree d roots), times) next.val
      (terminalPresentations tree common next.val (atom next)).incomingPhasePair native.1 =
        (roots.2 (copy next).1.val, Sum.elim roots.1 roots.2 (incoming next)))
    (spectators : {r : RootCoordinate tree // r ∉ Set.range outgoing} → PhasePoint d)
    (times : data.incidence.Atom → ℝ) (time : ℝ) :
    let order := selectedExecutionOrder tree active
    let next := order[m]'hasNext
    let selected : {r : RootCoordinate tree // r ∉ Set.range outgoing} :=
      ⟨incoming next, incoming_not_selected tree active incoming outgoing different
        ownIncoming ownOutgoing next⟩
    let originalAtom := fun i : ↥active => terminalAtomSigmaEquiv tree ⟨i.val, atom i⟩
    let extracted := (order.take m).toFinset.image originalAtom
    let rebuilt := prefixReconstruction tree active incoming outgoing different ownIncoming
      ownOutgoing atom copy d epsilon radial residual m theta spectators
    let anchor := residualOffset tree active outgoing d (Sum.inr (copy next).1.val) residual +
      rebuilt.1 (spectatorRetraction tree active incoming outgoing different
        ownIncoming ownOutgoing (Sum.inr (copy next).1.val))
    let roots := (simultaneousResidualChart tree active incoming outgoing different
      ownIncoming ownOutgoing d).symm (residual, rebuilt.1)
    let clocks := prefixClocks tree active atom d m theta
      (Function.update times (originalAtom next) time)
    let original := (allEdgeReader tree d fixed (rootBlockReader tree d roots), clocks)
    remainingAfterFiniteRadialFlux common epsilon mask vectors radial extracted Q original =
      radial (originalAtom next)
          (‖anchor.1 - (spectators selected).1 +
            time • (anchor.2 - (spectators selected).2)‖ - epsilon) *
        definition73IncomingFlux epsilon (time, (anchor, spectators selected)) *
        remainingAfterFiniteRadialFlux common epsilon mask vectors radial
          (insert (originalAtom next) extracted) Q original := by
  intro order next selected originalAtom extracted rebuilt anchor roots clocks original
  have prefixRead := actualPrefix_next_source_readback tree active incoming outgoing different
    ownIncoming ownOutgoing atom copy d epsilon radial residual m hasNext theta spectators times
  have partner : Sum.elim roots.1 roots.2 (incoming next) = spectators selected :=
    ((simultaneousResidualChart_inverse_readback tree active incoming outgoing different
      ownIncoming ownOutgoing d residual rebuilt.1).2 selected).trans prefixRead.1
  have copied : roots.2 (copy next).1.val = anchor :=
    copied_anchor_residual_readback tree active incoming outgoing different ownIncoming ownOutgoing
      next.val (copy next) d residual rebuilt.1
  have nativePair := nativeIncoming clocks roots
  change (terminalPresentations tree common next.val (atom next)).incomingPhasePair
    (terminalState tree d fixed
      (starReader tree d (rootBlockReader tree d roots), clocks) next.val).1 =
      (roots.2 (copy next).1.val, Sum.elim roots.1 roots.2 (incoming next)) at nativePair
  rw [copied, partner] at nativePair
  have sourceRead := root_terminal_incoming_and_clock_eq_original tree d common roots fixed
    clocks next.val (atom next)
  have originalPair : (common (originalAtom next)).incomingPhasePair original.1 =
      (anchor, spectators selected) := sourceRead.2.symm.trans nativePair
  have clock : clocks (originalAtom next) = time := by
    have read := attachedClocks_read_next tree active atom d m hasNext theta
      (Function.update times (originalAtom next) time)
    change clocks (originalAtom next) =
      Function.update times (originalAtom next) time (originalAtom next) at read
    simpa only [Function.update_self] using read
  have scalar : (definition73AllEdgeLiteralPrintedResidual common epsilon original
      (originalAtom next)).2 =
      ‖anchor.1 - (spectators selected).1 +
        time • (anchor.2 - (spectators selected).2)‖ - epsilon := by
    change ‖((common (originalAtom next)).incomingPhasePair original.1).1.1 -
      ((common (originalAtom next)).incomingPhasePair original.1).2.1 +
      clocks (originalAtom next) •
        (((common (originalAtom next)).incomingPhasePair original.1).1.2 -
          ((common (originalAtom next)).incomingPhasePair original.1).2.2)‖ - epsilon = _
    rw [originalPair, clock]
  have fresh : originalAtom next ∉ extracted :=
    (actualPrefix_next_coordinate_atom_fresh tree active incoming outgoing different
      ownIncoming ownOutgoing atom m hasNext).2
  rw [remainingAfterFiniteRadialFlux_eq_radial_flux_mul_insert common epsilon mask vectors radial
    extracted (originalAtom next) fresh Q original]
  rw [scalar, originalPair]
  change _ * definition73IncomingFlux epsilon
    (clocks (originalAtom next), (anchor, spectators selected)) * _ = _
  rw [clock]

end

end Boltzmann.Molecule.ActualFinitePrefixRadialReadback
