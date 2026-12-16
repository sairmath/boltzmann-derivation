module

public import Boltzmann.Estimates.Section92ActualLinkLeafRouteB

/-!
# The empty ends of the terminal remainder and the terminal links of a leaf

Locked arXiv:2408.07818v3: Definition 8.12 (the variables of the edges of a
cut molecule, pp. 71–72), Definition 9.4(2b), (3f) (pp. 83–84), Proposition
9.2(3), (9.18)–(9.19) (p. 77), the remark before (9.78) (p. 89).

The terminal transfer with terminal links
(`Section92ActualLinkTerminalLinksB`) reads each terminal link on an empty end
of the terminal remainder `R_N` (an edge of the free output of its empty cut)
and on an edge of the terminal piece. Only the counts of these empty ends were
public (`prefix_emptyEndCountB`, `empty_selection_free_edgeCount`). This module
constructs the reading.

* `prefix_originalEdgeReaderB`: the original-edge reader
  `actualBuildPrefixOriginalEdgeB` of every prefix of the extended build is
  injective and sends empty ends to empty ends. Each step of the build is the
  free output of the node's cut, whose edges read their original STAR edge
  (`originalFreeEdge`); the step is identified through the phases of the SAME
  prefix reader (`actual_build_prefix_all_edge_phase_readbackB`,
  `actual_build_prefix_headB`): two edges with the same phase at every state are
  equal (`edge_eq_of_phase_eq`).
* `terminalEmptyEquivB`: **the empty ends of the leaf target are exactly the
  edges of the free output of the empty cut of `R_N`**, through their original
  edges `terminalEmptyOriginalEdgeB` (injective, empty, and the two counts
  agree). `terminalEmptyEdgeOfTargetB` is the public map from the target's empty
  ends to these free-output edges; `terminalEmptyOriginalEdgeB_ofTargetB` reads
  it back.
* `eq_of_sameMaximalOvSegment_emptyEndB`: an empty end is alone in its maximal
  ov-segment (it has no port). Hence a link read on an empty end is never read
  on two ports (`terminalLinksB_disjointB`: the terminal links are disjoint
  from the node links of the canonical assignment), and the original edge of
  a terminal-piece edge is not an empty end
  (`terminalPieceOriginalEdgeB_ne_emptyEndB`).
* `terminalLinksB`: the source links read on an empty end of `R_N` and a
  terminal-piece edge; `terminalLinkEmptyEdgeB`, `terminalLinkPieceEdgeB`: the
  reading, on the finite type of terminal links (a reading on ALL links,
  `TerminalLinkReadingB`, does not exist when the leaf target has no empty end
  and the source has a link; `terminalLinkReadingB` gives it when the target
  has an empty end).
* `canonicalTerminalAssignmentB`: the canonical node assignment
  (`canonicalLinkAssignmentB`) with these terminal links; it is valid under
  `LinkReadOnceB`; its terminal factor is the product of the terminal
  majorants on regular states.
* `exists_weighted_terminal_indexed_link_transfer_and_boundB`: the weighted
  terminal with terminal links read through any finite index type (the form of
  `exists_weighted_terminal_link_transfer_and_boundB` that needs no total
  reading), and `exists_weighted_terminal_canonical_transfer_and_boundB` for
  the canonical assignment.
* `terminal_paid_of_linkedB`: the once-gain count of the terminal
  (`goodEmptyCount ≤ #onEmpty + #(linked empty ends)`) holds when every good
  empty end without an initial-gain mark is initially linked to an edge of the
  terminal piece.

## Nonclaims

An empty end linked to an edge of a block peeled at an earlier node, or to
another empty end, is not paid at the terminal here; the once-gain count is a
named input of the route.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkTerminalReadingB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutPhaseReader ActualGeneralFreeFullness
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualTerminalEventTransferB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB Section92ActualLinkLeafRouteB
open scoped ENNReal BigOperators

noncomputable section

/-! ## Edges separated by their phases -/

section Separation

/-- **Two edges with the same phase at every state are equal**: the state
putting a nonzero phase on `e` alone separates `e` from every other edge. -/
theorem edge_eq_of_phase_eq {d : ℕ} (hd : 1 ≤ d) {M : RawIncidence} {e e' : M.Edge}
    (same : ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
      state.1 e = state.1 e') : e = e' := by
  have vNonzero : ((EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0) : PhasePoint d) ≠ 0 := by
    intro zero
    have norm := congrArg (fun x : PhasePoint d => ‖x.1‖) zero
    simp at norm
  by_contra different
  have other : e' ≠ e := fun h => different h.symm
  have read := same (fun f => if f = e then
    ((EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0) : PhasePoint d) else 0, fun _ => 0)
  change (if e = e then ((EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0) : PhasePoint d)
      else 0) = (if e' = e then ((EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0) : PhasePoint d)
      else 0) at read
  rw [ite_eq_left rfl, ite_eq_right other] at read
  exact vNonzero read

end Separation

/-! ## The free STAR edges of a cut -/

section FreeEdges

variable (data : MoleculeData) (wf : data.WellFormed) (cut : Finset data.incidence.Atom)
  (full : data.IsFull)

/-- The free reader of a cut keeps the phase of the original STAR edge of every
free-output edge (the public form of the phase readback of
`ActualFreeOriginalPositionTube`). -/
theorem freeReader_phase_originalB {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (edge : (generalCutOutputData data wf cut true).incidence.Edge) :
    (ActualNativeKeptFreeReadback.freeReader data wf cut d state).1 edge =
      state.1 (ActualFreeOriginalPositionTube.originalFreeEdge data wf cut full edge) := by
  let star : Definition73StarEdge (generalCutOutputData data wf cut true).incidence :=
    (definition73FullStarEdgeEquiv (generalCutOutput_free_isFull data wf cut full)).symm edge
  have star_val : star.val = edge := rfl
  have read := generalCutPhaseReader_star wf.linePathWellFormed wf.parentAcyclic cut d state.1
    (generalCutOutputStarSumEquiv data wf cut (Sum.inl star))
  change (generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic cut d state.1)
      (generalCutOutputEdgeEquiv data wf cut true edge).val =
    state.1 (generalCutOutputOriginalStarSumEquiv data wf cut (Sum.inl star)).val
  rw [generalCutOutputStarSumEquiv_inl_val, star_val] at read
  exact read

/-- The original STAR edge of a free-output edge determines it. -/
theorem originalFreeEdge_injectiveB :
    Function.Injective (ActualFreeOriginalPositionTube.originalFreeEdge data wf cut full) := by
  intro e e' same
  unfold ActualFreeOriginalPositionTube.originalFreeEdge at same
  have stars := Subtype.val_injective same
  have sums := (generalCutOutputOriginalStarSumEquiv data wf cut).injective stars
  have frees := Sum.inl_injective sums
  exact (definition73FullStarEdgeEquiv (generalCutOutput_free_isFull data wf cut full)).symm.injective
    frees

/-- The original STAR edge of an empty free-output edge is an empty end. -/
theorem originalFreeEdge_emptyEndB (edge : (generalCutOutputData data wf cut true).incidence.Edge)
    (empty : (generalCutOutputData data wf cut true).incidence.edgeForm edge = .emptyEnd) :
    data.incidence.edgeForm (ActualFreeOriginalPositionTube.originalFreeEdge data wf cut full edge) =
      .emptyEnd :=
  (GeneralCutStarEmptyPreservation.generalCutOutputOriginalStarSumEquiv_emptyEnd_iff data wf cut
    (Sum.inl ((definition73FullStarEdgeEquiv
      (generalCutOutput_free_isFull data wf cut full)).symm edge))).mp empty

end FreeEdges

/-! ## The original-edge reader of the prefixes -/

section Reader

/-- **An original-edge reader**: injective, and empty ends go to empty ends. -/
def OriginalEdgeReaderB (M : RawIncidence) {T : RawIncidence} (f : M.Edge → T.Edge) : Prop :=
  Function.Injective f ∧ ∀ e, M.edgeForm e = .emptyEnd → T.edgeForm (f e) = .emptyEnd

/-- One peel of a free remainder keeps an original-edge reader, when the two
readers are the edge readers of two state readers related by the free reader
of the peel. -/
theorem originalEdgeReaderB_peel {T : MoleculeData} (d : ℕ) (hd : 1 ≤ d)
    (R : FreeRemainder T) (selection : Finset R.data.incidence.Atom)
    (R' : FreeRemainder T) (same : R' = R.peel selection)
    (orig : R.data.incidence.Edge → T.incidence.Edge)
    (orig' : R'.data.incidence.Edge → T.incidence.Edge)
    (read : Definition73AllEdgeRealAssociatedVariables d T.incidence →
      Definition73AllEdgeRealAssociatedVariables d R.data.incidence)
    (read' : Definition73AllEdgeRealAssociatedVariables d T.incidence →
      Definition73AllEdgeRealAssociatedVariables d R'.data.incidence)
    (phase : ∀ state e, (read state).1 e = state.1 (orig e))
    (phase' : ∀ state e, (read' state).1 e = state.1 (orig' e))
    (heq : ∀ state, HEq (read' state)
      (ActualNativeKeptFreeReadback.freeReader R.data R.wf selection d (read state)))
    (props : OriginalEdgeReaderB R.data.incidence orig) :
    OriginalEdgeReaderB R'.data.incidence orig' := by
  subst same
  have step : ∀ e, orig' e =
      orig (ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf selection R.full e) := by
    intro e
    apply edge_eq_of_phase_eq hd
    intro state
    rw [← phase' state e, eq_of_heq (heq state), freeReader_phase_originalB, phase]
  refine ⟨fun e e' equal => ?_, fun e empty => ?_⟩
  · rw [step, step] at equal
    exact originalFreeEdge_injectiveB R.data R.wf selection R.full (props.1 equal)
  · rw [step]
    exact props.2 _ (originalFreeEdge_emptyEndB R.data R.wf selection R.full e empty)

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The original-edge reader of every prefix of the extended build** is
injective and sends empty ends to empty ends. -/
theorem prefix_originalEdgeReaderB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ n : ℕ, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      OriginalEdgeReaderB (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ _ equal => equal, fun _ empty => empty⟩
  | succ k previous =>
      intro guard
      have more : k + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        guard.resolve_right (by omega)
      obtain ⟨node, remainderEq, -, -, readEq⟩ :=
        actual_build_prefix_headB output leaf select noTwo k more
      exact originalEdgeReaderB_peel 1 le_rfl (actualBuildPrefixFreeRemainderB output leaf select
        noTwo k) node.selection (actualBuildPrefixFreeRemainderB output leaf select noTwo (k + 1))
        remainderEq (actualBuildPrefixOriginalEdgeB output leaf select noTwo k)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo (k + 1))
        (actualBuildPrefixStateB output leaf select noTwo k 1)
        (actualBuildPrefixStateB output leaf select noTwo (k + 1) 1)
        (actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo k 1)
        (actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo (k + 1) 1)
        (readEq 1) (previous (Or.inl (Nat.lt_of_succ_lt more)))

end Reader

/-! ## The empty ends of the terminal remainder -/

section TerminalEmpty

/-- The edge of the free output of an unaffected cut determines its original
edge. -/
theorem isolatedFreeEdgeB_injective (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) :
    Function.Injective (isolatedFreeEdgeB M path selection unaffected) := by
  intro e e' same
  unfold isolatedFreeEdgeB at same
  exact (generalCutOutputEdgeEquiv M path selection true).injective
    (Subtype.ext ((unaffectedEdgeEquiv M path selection unaffected).symm.injective same))

/-- The original edge of a free-output edge of an unaffected cut has its form. -/
theorem isolatedFreeEdgeB_edgeForm (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection))
    (edge : (generalCutOutputData M path selection true).incidence.Edge) :
    M.incidence.edgeForm (isolatedFreeEdgeB M path selection unaffected edge) =
      (generalCutOutputData M path selection true).incidence.edgeForm edge := by
  have form := edgeForm_unaffectedEdgeEquiv M path selection unaffected
    (isolatedFreeEdgeB M path selection unaffected edge)
  unfold isolatedFreeEdgeB at form ⊢
  rw [Equiv.apply_symm_apply] at form
  rw [← form, generalCutOutputEdgeEquiv_edgeForm]

/-- The original edge of a piece edge of an unaffected cut has its form. -/
theorem isolatedPieceEdgeB_edgeForm (M : MoleculeData) (path : M.WellFormed)
    (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection))
    (edge : (generalCutOutputData M path selection false).incidence.Edge) :
    M.incidence.edgeForm (isolatedPieceEdgeB M path selection unaffected edge) =
      (generalCutOutputData M path selection false).incidence.edgeForm edge := by
  have form := edgeForm_unaffectedEdgeEquiv M path selection unaffected
    (isolatedPieceEdgeB M path selection unaffected edge)
  unfold isolatedPieceEdgeB at form ⊢
  rw [Equiv.apply_symm_apply] at form
  rw [← form, generalCutOutputEdgeEquiv_edgeForm]

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- Every edge of the free output of the empty cut of `R_N` is an empty end. -/
theorem terminal_free_emptyEndB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge) :
    (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.edgeForm edge =
        .emptyEnd := by
  letI := empty_selection_free_isEmpty_atom (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf
  exact emptyEnd_of_isEmpty_atom _ (generalCutOutputData_wellFormed _ _ ∅ true) edge

/-- The original (leaf-target) edge of an empty end of `R_N` is an empty end. -/
theorem terminalEmptyOriginalEdgeB_emptyEndB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge) :
    (output.word.target leaf.1).incidence.edgeForm
      (terminalEmptyOriginalEdgeB output leaf select noTwo edge) = .emptyEnd := by
  apply (prefix_originalEdgeReaderB output leaf select noTwo (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)).2
  rw [isolatedFreeEdgeB_edgeForm]
  exact terminal_free_emptyEndB output leaf select noTwo edge

/-- The original edge of an empty end of `R_N` determines it. -/
theorem terminalEmptyOriginalEdgeB_injectiveB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Function.Injective (terminalEmptyOriginalEdgeB output leaf select noTwo) :=
  (prefix_originalEdgeReaderB output leaf select noTwo (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)).1.comp
    (isolatedFreeEdgeB_injective _ _ ∅ (terminal_unaffectedB output leaf select noTwo))

private theorem card_emptyEnds (M : RawIncidence) :
    RawIncidence.GoodnessContext.emptyEndCount M =
      Fintype.card {edge : M.Edge // M.edgeForm edge = .emptyEnd} := by
  unfold RawIncidence.GoodnessContext.emptyEndCount
  rw [Fintype.card_subtype]
  rfl

/-- **The empty ends of the leaf target are the edges of the free output of the
empty cut of `R_N`**, through their original edges. -/
def terminalEmptyEquivB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge ≃
    {edge : (output.word.target leaf.1).incidence.Edge //
      (output.word.target leaf.1).incidence.edgeForm edge = .emptyEnd} :=
  Equiv.ofBijective
    (fun edge => ⟨terminalEmptyOriginalEdgeB output leaf select noTwo edge,
      terminalEmptyOriginalEdgeB_emptyEndB output leaf select noTwo edge⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun e e' same => terminalEmptyOriginalEdgeB_injectiveB output leaf select noTwo
        (congrArg Subtype.val same), ?_⟩
      rw [← card_emptyEnds, ← prefix_emptyEndCountB output leaf select noTwo
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select),
        ← empty_selection_free_edgeCount]
      exact Identity.card)

/-- **The free-output edge of an empty end of the leaf target**: the public map
from the target's empty ends to the empty ends of `R_N` (the edges of the free
output of its empty cut). -/
def terminalEmptyEdgeOfTargetB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm edge = .emptyEnd) :
    (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge :=
  (terminalEmptyEquivB output leaf select noTwo).symm ⟨edge, empty⟩

/-- The original edge of the free-output edge of a target empty end is that
empty end. -/
theorem terminalEmptyOriginalEdgeB_ofTargetB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (output.word.target leaf.1).incidence.Edge)
    (empty : (output.word.target leaf.1).incidence.edgeForm edge = .emptyEnd) :
    terminalEmptyOriginalEdgeB output leaf select noTwo
        (terminalEmptyEdgeOfTargetB output leaf select noTwo edge empty) = edge :=
  congrArg Subtype.val ((terminalEmptyEquivB output leaf select noTwo).apply_symm_apply
    ⟨edge, empty⟩)

/-- The original edge of a terminal-piece edge is not an empty end: the empty
ends are read by the free output of the empty cut, and the reader of `R_N` is
injective. -/
theorem terminalPieceOriginalEdgeB_ne_emptyEndB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (edge : (terminalPieceB output leaf select noTwo).incidence.Edge) :
    (output.word.target leaf.1).incidence.edgeForm
      (terminalPieceOriginalEdgeB output leaf select noTwo edge) ≠ .emptyEnd := by
  intro empty
  have readback := terminalEmptyOriginalEdgeB_ofTargetB output leaf select noTwo _ empty
  have same := (prefix_originalEdgeReaderB output leaf select noTwo
    (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1 readback
  have freeForm := isolatedFreeEdgeB_edgeForm _ _ ∅ (terminal_unaffectedB output leaf select noTwo)
    (terminalEmptyEdgeOfTargetB output leaf select noTwo _ empty)
  rw [same, isolatedPieceEdgeB_edgeForm, terminal_free_emptyEndB] at freeForm
  exact fixed_output_no_emptyB _ _ ∅ edge freeForm

end TerminalEmpty

/-! ## An empty end is alone in its maximal ov-segment -/

section Alone

/-- **An empty end is alone in its maximal ov-segment**: it has no port, so no
serial passage through an O atom starts at it. -/
theorem eq_of_sameMaximalOvSegment_emptyEndB (data : MoleculeData) (wf : data.WellFormed)
    {E X : data.incidence.Edge} (empty : data.incidence.edgeForm E = .emptyEnd)
    (same : data.incidence.SameMaximalOvSegment E X) : X = E := by
  have noPort : ∀ port : data.incidence.Port, data.incidence.portEdge port ≠ E := by
    intro port atE
    have noPorts := wf.emptyEndsHaveNoPorts E empty
    have hasPort : 0 < (data.incidence.portsOfEdge E).card :=
      Finset.card_pos.mpr ⟨port, (data.incidence.mem_portsOfEdge _ _).mpr atE⟩
    omega
  have noSide : ∀ (atom : data.incidence.Atom) (side : Side),
      ¬ data.incidence.EdgeAtAtomOnSide atom side E := by
    intro atom side onSide
    obtain ⟨port, -, -, edge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp onSide
    exact noPort port edge
  rcases Relation.ReflTransGen.cases_head same with equal | ⟨c, step, -⟩
  · exact equal.symm
  · exfalso
    rcases step with ⟨atom, -, serial⟩ | ⟨atom, -, serial⟩
    · exact noSide atom .bottom serial.1
    · exact noSide atom .top serial.2.1

/-- An empty end is in the maximal ov-segment of no port edge. -/
theorem not_sameMaximalOvSegment_portEdge_of_emptyEndB (data : MoleculeData)
    (wf : data.WellFormed) {E : data.incidence.Edge}
    (empty : data.incidence.edgeForm E = .emptyEnd) (port : data.incidence.Port) :
    ¬ data.incidence.SameMaximalOvSegment E (data.incidence.portEdge port) := by
  intro same
  have equal := eq_of_sameMaximalOvSegment_emptyEndB data wf empty same
  have noPorts := wf.emptyEndsHaveNoPorts E empty
  have hasPort : 0 < (data.incidence.portsOfEdge E).card :=
    Finset.card_pos.mpr ⟨port, (data.incidence.mem_portsOfEdge _ _).mpr equal⟩
  omega

end Alone

/-! ## The terminal links of a leaf -/

section Links

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The terminal links of a leaf**: the source links read (`LinkReadsB`) on
an empty end of `R_N` and an edge of the terminal piece. -/
def terminalLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Finset source.molecule.data.incidence.Link :=
  Finset.univ.filter fun l =>
    ∃ (g : (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge)
      (h : (terminalPieceB output leaf select noTwo).incidence.Edge),
      LinkReadsB output leaf l (terminalEmptyOriginalEdgeB output leaf select noTwo g)
        (terminalPieceOriginalEdgeB output leaf select noTwo h)

theorem mem_terminalLinksB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : source.molecule.data.incidence.Link) :
    l ∈ terminalLinksB output leaf select noTwo ↔
      ∃ (g : (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge)
        (h : (terminalPieceB output leaf select noTwo).incidence.Edge),
        LinkReadsB output leaf l (terminalEmptyOriginalEdgeB output leaf select noTwo g)
          (terminalPieceOriginalEdgeB output leaf select noTwo h) := by
  unfold terminalLinksB
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The empty end of `R_N` read by a terminal link. -/
def terminalLinkEmptyEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : {l // l ∈ terminalLinksB output leaf select noTwo}) :
    (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge :=
  Classical.choose ((mem_terminalLinksB output leaf select noTwo l.1).mp l.2)

/-- The terminal-piece edge read by a terminal link. -/
def terminalLinkPieceEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : {l // l ∈ terminalLinksB output leaf select noTwo}) :
    (terminalPieceB output leaf select noTwo).incidence.Edge :=
  Classical.choose (Classical.choose_spec
    ((mem_terminalLinksB output leaf select noTwo l.1).mp l.2))

/-- A terminal link reads its empty end and its terminal-piece edge. -/
theorem terminalLink_readsB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (l : {l // l ∈ terminalLinksB output leaf select noTwo}) :
    LinkReadsB output leaf l.1
      (terminalEmptyOriginalEdgeB output leaf select noTwo
        (terminalLinkEmptyEdgeB output leaf select noTwo l))
      (terminalPieceOriginalEdgeB output leaf select noTwo
        (terminalLinkPieceEdgeB output leaf select noTwo l)) :=
  Classical.choose_spec (Classical.choose_spec
    ((mem_terminalLinksB output leaf select noTwo l.1).mp l.2))

/-- **A link read on an empty end of the target is never read on two port
edges**: the empty end would share a maximal ov-segment with one of the two
port edges. -/
theorem not_linkReads_ports_of_emptyEndB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (l : source.molecule.data.incidence.Link)
    {E F : (output.word.target leaf.1).incidence.Edge}
    (empty : (output.word.target leaf.1).incidence.edgeForm E = .emptyEnd)
    (reads : LinkReadsB output leaf l E F)
    (e e' : (output.word.target leaf.1).incidence.Port)
    (readsPorts : LinkReadsB output leaf l ((output.word.target leaf.1).incidence.portEdge e)
      ((output.word.target leaf.1).incidence.portEdge e')) : False := by
  have wf := (output.word.trace leaf.1).target_wellFormed
  have alone := not_sameMaximalOvSegment_portEdge_of_emptyEndB (output.word.target leaf.1) wf empty
  rcases reads with ⟨sameE, -⟩ | ⟨sameE, -⟩ <;>
    rcases readsPorts with ⟨same₁, same₂⟩ | ⟨same₁, same₂⟩
  · exact alone e ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same₁))
  · exact alone e' ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same₂))
  · exact alone e' ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same₂))
  · exact alone e ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm same₁))

/-- **The terminal links are disjoint from the node links of the canonical
assignment**: a node link is read on two port edges of its node's witness, a
terminal link on an empty end, which is alone in its maximal ov-segment. -/
theorem terminalLinksB_disjointB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Disjoint (canonicalLinkAssignmentB output leaf select).nodeLinks
      (terminalLinksB output leaf select noTwo) := by
  rw [Finset.disjoint_left]
  intro l nodeMember terminalMember
  obtain ⟨n, -, chosen⟩ := (Finset.mem_filter.mp nodeMember).2
  obtain ⟨B, -, -, e, e', -, readsPorts⟩ := chosenLinkB_spec output leaf select chosen
  obtain ⟨g, h, reads⟩ := (mem_terminalLinksB output leaf select noTwo l).mp terminalMember
  exact not_linkReads_ports_of_emptyEndB output leaf l
    (terminalEmptyOriginalEdgeB_emptyEndB output leaf select noTwo g) reads e e' readsPorts

/-- **The canonical assignment with terminal links**: the canonical node links
(`canonicalLinkAssignmentB`) and the terminal links of the leaf. -/
def canonicalTerminalAssignmentB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    LinkAssignmentB output leaf select :=
  assignmentWithTerminalLinksB (canonicalLinkAssignmentB output leaf select)
    (terminalLinksB output leaf select noTwo) (terminalLinksB_disjointB output leaf select noTwo)

/-- The canonical assignment with terminal links is valid when no source link is
read at two link nodes. -/
theorem canonicalTerminalAssignmentB_valid (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (once : LinkReadOnceB output leaf select) :
    LinkAssignmentValidB output leaf select (canonicalTerminalAssignmentB output leaf select noTwo) :=
  assignmentWithTerminalLinksB_valid output leaf select _ _ _
    (canonicalLinkAssignmentB_valid output leaf select once)

/-- On regular target states the terminal factor of the canonical assignment
is the product, over the terminal links, of the majorants of their reading
edges. -/
theorem canonicalTerminalAssignmentB_terminalFactor (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (original : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (regular : TargetRegularB output leaf original) :
    (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor original =
      ∏ i ∈ (Finset.univ : Finset {l // l ∈ terminalLinksB output leaf select noTwo}),
        edgeLinkMajorantB d epsilon
          (terminalEmptyOriginalEdgeB output leaf select noTwo
            (terminalLinkEmptyEdgeB output leaf select noTwo i))
          (terminalPieceOriginalEdgeB output leaf select noTwo
            (terminalLinkPieceEdgeB output leaf select noTwo i)) original := by
  change ∏ l ∈ terminalLinksB output leaf select noTwo, linkFactorB output leaf l original = _
  rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (linkFactorB_eq_of_reads output leaf i.1 (terminalLink_readsB output leaf select noTwo i)
    original regular).symm

/-- **A reading of the terminal links on all links** (`TerminalLinkReadingB`),
when the leaf target has an empty end: the reading of the terminal links,
extended by an arbitrary empty end and piece edge. -/
def terminalLinkReadingB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    [Nonempty (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge]
    [Nonempty (terminalPieceB output leaf select noTwo).incidence.Edge] :
    TerminalLinkReadingB output leaf select noTwo
      (canonicalTerminalAssignmentB output leaf select noTwo) where
  emptyEdge := fun l => if member : l ∈ terminalLinksB output leaf select noTwo then
    terminalLinkEmptyEdgeB output leaf select noTwo ⟨l, member⟩ else Classical.arbitrary _
  pieceEdge := fun l => if member : l ∈ terminalLinksB output leaf select noTwo then
    terminalLinkPieceEdgeB output leaf select noTwo ⟨l, member⟩ else Classical.arbitrary _
  reads := by
    intro l member
    change l ∈ terminalLinksB output leaf select noTwo at member
    simp only [dite_eq_left member]
    exact terminalLink_readsB output leaf select noTwo ⟨l, member⟩

end Links

/-! ## The weighted terminal with terminal links read through an index -/

section Terminal

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted terminal of the fold with terminal links read through a
finite index**, and its (9.78) bound: the statement of
`exists_weighted_terminal_link_transfer_and_boundB` for a terminal factor that
is, on regular target states, the product of the majorants of the links
`(g i, h i)`, `i ∈ links`, joining empty ends of `R_N` to terminal-piece edges;
every good empty end is paid by an initial-gain mark or one of the linked
empty ends `g i`. -/
theorem exists_weighted_terminal_indexed_link_transfer_and_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ) (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (certificate : TerminalBlockCertificateB output leaf select noTwo)
    {ι : Type*} (links : Finset ι)
    (g : ι → (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge)
    (h : ι → (terminalPieceB output leaf select noTwo).incidence.Edge)
    (Tfactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (factorRead : ∀ original, TargetRegularB output leaf original →
      Tfactor original = ∏ i ∈ links, edgeLinkMajorantB d p.epsilon
        (terminalEmptyOriginalEdgeB output leaf select noTwo (g i))
        (terminalPieceOriginalEdgeB output leaf select noTwo (h i)) original)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (links.image g).card) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
          ℝ≥0∞), (∀ original, H original ≤ 1) →
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv H Tfactor t) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        TerminalBoundB output leaf select c₁ K₁ t := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg ((le_max_right _ _).trans (le_max_right _ _))))
  have kLe : (links.image g).card ≤
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
    calc (links.image g).card ≤
          Fintype.card (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.Edge :=
          Finset.card_le_univ _
      _ = (generalCutOutputData (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ true).incidence.edgeCount :=
          Identity.card
      _ = RawIncidence.GoodnessContext.emptyEndCount
            (terminalRemainderB output leaf select noTwo).data.incidence :=
          empty_selection_free_edgeCount _ _
      _ = _ := prefix_emptyEndCountB output leaf select noTwo (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select)
  obtain ⟨m, mNonnegative, block, events⟩ := exists_terminal_piece_eventB p hd two f0 finite
    output leaf select noTwo tau_same beta betaPositive q ell before highest T horizon Bq
    BqNonnegative solutionBound Cv Cx radiusBound small certificate
  refine ⟨ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        (2 * RawIncidence.farThreshold d p.epsilon) ^ (links.image g).card),
    fun alpha choices orientations schedule theta H weightOne => ?_,
    fun c₁ K₁ two_le_c₁ K₁Nonnegative exponent => ?_⟩
  · obtain ⟨Epiece, measurablePiece, mass, event⟩ := events alpha
    exact weighted_terminal_piece_link_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx CxNonnegative
      radiusBound emptySmall Epiece measurablePiece (event choices orientations schedule theta) m
      mass links g h H Tfactor weightOne factorRead
  · exact terminal_bound_of_block_linkB output leaf select positive epsilonOne logOne c₁ K₁
      two_le_c₁ Cx Cv (((le_max_right _ _).trans (le_max_right _ _)).trans exponent) _ kLe paid m
      mNonnegative (block c₁ K₁ (by linarith) K₁Nonnegative exponent)

/-- **The weighted terminal of the canonical assignment with terminal links**,
and its (9.78) bound, when every good empty end is paid by an initial-gain mark
or a linked empty end of `R_N`. -/
theorem exists_weighted_terminal_canonical_transfer_and_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ) (CxNonnegative : 0 ≤ Cx)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (certificate : TerminalBlockCertificateB output leaf select noTwo)
    (paid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo)).card) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
          ℝ≥0∞), (∀ original, H original ≤ 1) →
        PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv H
          (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor t) ∧
      ∀ c₁ K₁ : ℝ, 2 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        TerminalBoundB output leaf select c₁ K₁ t :=
  exists_weighted_terminal_indexed_link_transfer_and_boundB p hd two f0 finite output leaf select
    noTwo tau_same beta betaPositive gamma gammaNonnegative q ell before highest T horizon Bq
    BqNonnegative solutionBound Cv Cx CxNonnegative radiusBound small certificate Finset.univ
    (terminalLinkEmptyEdgeB output leaf select noTwo) (terminalLinkPieceEdgeB output leaf select noTwo)
    (canonicalTerminalAssignmentB output leaf select noTwo).terminalFactor
    (fun original regular => canonicalTerminalAssignmentB_terminalFactor output leaf select noTwo
      original regular) paid

end Terminal

/-! ## The once-gain count of the terminal from the links to the terminal piece -/

section Paid

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **Every good empty end without an initial-gain mark is initially linked to
an edge of the terminal piece** (Definition 9.4(3f) at the terminal of the
fold). -/
def GoodEmptyEndsLinkedToTerminalPieceB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) : Prop :=
  ∀ E : (output.word.target leaf.1).incidence.Edge,
    InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) E →
    ¬ InitialGainGoodness.HasGainEdge (inheritedGain output.word leaf) E →
    ∃ h : (terminalPieceB output leaf select noTwo).incidence.Edge,
      RawIncidence.LinksEdges (goodnessContext input output.word leaf).links E
        (terminalPieceOriginalEdgeB output leaf select noTwo h)

/-- A good empty end is an empty end. -/
theorem emptyEnd_of_isGoodEmptyEndB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) {E : (output.word.target leaf.1).incidence.Edge}
    (good : InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) E) :
    (output.word.target leaf.1).incidence.edgeForm E = .emptyEnd := by
  rcases good with ⟨empty, -⟩ | ⟨empty, -⟩
  · exact empty
  · exact empty

/-- **A link reads at most one empty end with a non-empty partner**: an empty
end read by the link together with a non-empty edge is every empty end the
link reads. -/
theorem emptyEnd_unique_of_linkReadsB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (l : source.molecule.data.incidence.Link)
    {E E' F F' : (output.word.target leaf.1).incidence.Edge}
    (empty : (output.word.target leaf.1).incidence.edgeForm E = .emptyEnd)
    (empty' : (output.word.target leaf.1).incidence.edgeForm E' = .emptyEnd)
    (nonempty : (output.word.target leaf.1).incidence.edgeForm F ≠ .emptyEnd)
    (reads : LinkReadsB output leaf l E F) (reads' : LinkReadsB output leaf l E' F') :
    E' = E := by
  have wf := (output.word.trace leaf.1).target_wellFormed
  rcases reads with ⟨sameE, sameF⟩ | ⟨sameE, sameF⟩ <;>
    rcases reads' with ⟨sameE', sameF'⟩ | ⟨sameE', sameF'⟩
  · exact eq_of_sameMaximalOvSegment_emptyEndB (output.word.target leaf.1) wf empty
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE
        ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm sameE'))
  · have equal := eq_of_sameMaximalOvSegment_emptyEndB (output.word.target leaf.1) wf empty'
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE'
        ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm sameF))
    exact absurd (equal ▸ empty') nonempty
  · have equal := eq_of_sameMaximalOvSegment_emptyEndB (output.word.target leaf.1) wf empty'
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE'
        ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm sameF))
    exact absurd (equal ▸ empty') nonempty
  · exact eq_of_sameMaximalOvSegment_emptyEndB (output.word.target leaf.1) wf empty
      ((output.word.target leaf.1).incidence.sameMaximalOvSegment_trans sameE
        ((output.word.target leaf.1).incidence.sameMaximalOvSegment_symm sameE'))

/-- **The once-gain count of the terminal** (the premise `paid` of the
terminal with terminal links): if every good empty end without an initial-gain
mark is initially linked to an edge of the terminal piece, every good empty end
is paid by an initial-gain mark or by the empty end of a terminal link. -/
theorem terminal_paid_of_linkedB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (linked : GoodEmptyEndsLinkedToTerminalPieceB output leaf select noTwo) :
    goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card +
        (Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo)).card := by
  let gain := inheritedGain output.word leaf
  let G := (output.word.target leaf.1).incidence.edgeFinset.filter fun edge =>
    InitialGainGoodness.Component.IsGoodEmptyEnd gain (goodnessContext input output.word leaf) edge
  change G.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not
    (fun edge => InitialGainGoodness.HasGainEdge gain edge)]
  refine Nat.add_le_add ?_ ?_
  · -- the marked good empty ends are the edges of the marks on empty ends
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (s := InitialGainAllocation.onEmpty gain) (f := fun bottom => bottom.1))
    intro E member
    obtain ⟨goodMember, marked⟩ := Finset.mem_filter.mp member
    have good := (Finset.mem_filter.mp goodMember).2
    obtain ⟨bottom, bottomMember, bottomEdge⟩ := marked
    refine Finset.mem_image.mpr ⟨bottom, ?_, bottomEdge⟩
    unfold InitialGainAllocation.onEmpty
    refine Finset.mem_filter.mpr ⟨bottomMember, ?_⟩
    rw [bottomEdge]
    exact emptyEnd_of_isGoodEmptyEndB output leaf good
  · -- the unmarked good empty ends are read by terminal links
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (s := Finset.univ.image (terminalLinkEmptyEdgeB output leaf select noTwo))
        (f := terminalEmptyOriginalEdgeB output leaf select noTwo))
    intro E member
    obtain ⟨goodMember, unmarked⟩ := Finset.mem_filter.mp member
    have good := (Finset.mem_filter.mp goodMember).2
    have empty := emptyEnd_of_isGoodEmptyEndB output leaf good
    obtain ⟨h, linksEdges⟩ := linked E good unmarked
    obtain ⟨l, reads⟩ := exists_linkReadsB_of_linksEdges output leaf linksEdges
    have readback := terminalEmptyOriginalEdgeB_ofTargetB output leaf select noTwo E empty
    have member : l ∈ terminalLinksB output leaf select noTwo :=
      (mem_terminalLinksB output leaf select noTwo l).mpr
        ⟨terminalEmptyEdgeOfTargetB output leaf select noTwo E empty, h, by rw [readback]; exact reads⟩
    have same := emptyEnd_unique_of_linkReadsB output leaf l empty
      (terminalEmptyOriginalEdgeB_emptyEndB output leaf select noTwo
        (terminalLinkEmptyEdgeB output leaf select noTwo ⟨l, member⟩))
      (terminalPieceOriginalEdgeB_ne_emptyEndB output leaf select noTwo h)
      reads (terminalLink_readsB output leaf select noTwo ⟨l, member⟩)
    exact Finset.mem_image.mpr ⟨terminalLinkEmptyEdgeB output leaf select noTwo ⟨l, member⟩,
      Finset.mem_image.mpr ⟨⟨l, member⟩, Finset.mem_univ _, rfl⟩, same⟩

end Paid

end

end Boltzmann.Estimates.Section92ActualLinkTerminalReadingB
