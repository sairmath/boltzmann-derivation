module

public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordStatement
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderSelected
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderTerminal
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderRestoration
public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Boltzmann.Molecule.Definition73Equation78PlusInput

/-!
# The (9.66) reordering on actual words: target-to-source readers (W3, W4)

Locked arXiv:2408.07818v3, Definition 3.10, Definition 8.10 and Proposition
8.13 (the deletion prefix of a word), (9.75) and the input of Proposition 9.9
(printed pp. 28, 71–72, 88–90).

The co-spine of a word leaf lives on the TARGET of the leaf's own deletion
prefix, while the word readback graph `wordReadbackGraph` is a set of
ORIGINAL source states: original regular contact of every source atom, and
the selected parameters read on the transported state
`(output.word.trace leaf.1).stateTransport state`. This file reads the
target-side conclusions back on the source.

**W3 (selected clocks).** On the word graph, every selected source clock
`wordSelectedClocks` is the ORIGINAL clock of its retained source atom
(`wordSelectedClocks_eq_of_graph`): the generic readback `timeReadback` on the
transported state and the retained-clock identity `stateTransport_clock` of
the deletion prefix. Hence an original state in the original strict time
domain puts the selected clocks in the original projected domain with the
unselected source atoms omitted
(`wordSelectedClocks_mem_projectedDomain_of_graph`); a nonzero original PLUS
time-zero extension puts the state in that time domain
(`timeDomain_of_plusTimeZeroExtension_ne_zero`).

**W4 (contact, edges and terminals).**
* the word graph gives the target readback graph at the transported state,
  for every target presentation family (`readbackGraph_of_wordReadbackGraph`),
  through the regular-contact transport `regular_stateTransport`;
* a regular original state copies the phases of every original O atom
  (`overlapCopies_of_regular`), so the transported state reads the phase of
  EVERY original edge at its image (`stateTransport_phase_edgeMap_of_regular`);
* every bottom, top and end edge of the target is the image of an original
  bottom, top and end edge (`exists_bottomEnd_preimage`,
  `exists_topEnd_preimage`, `exists_endEdge_preimage`), by the end-edge
  equivalences of the actual surgeries;
* `wordOverlapVelocityImage_inputs` is `overlapVelocityImage_inputs` on the
  word graph: the C-scattering / O-copy inputs of
  `ActualOverlapVelocityImage.exists_overlap_selected_velocity_image` on the
  co-spine's tree, at the transported state.

All conclusions are pointwise on the graph: no source identity, no AE
transfer to a copied boundary or a fixed angle, and no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word

open Classical MeasureTheory
open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualODeletionPrefixClockBlock ActualCutTreeRegularContact
open ActualCutTreeFinalComponentOrder ActualProjectedClockDomain
open scoped ENNReal BigOperators

noncomputable section

/-! ## Prefix-level readers -/

/-- A regular original state copies the incoming phase pair of every O atom. -/
theorem overlapCopies_of_regular {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, M.atomKind atom = .O →
      (presentations atom).outgoingPhasePair state.1 =
        (presentations atom).incomingPhasePair state.1 := by
  intro atom kind
  simpa only [kind, definition73SerialOutput] using (regular atom).2.2

/-- On a regular original state, the transported state reads the phase of
EVERY original edge at its image under the prefix's edge map. -/
theorem stateTransport_phase_edgeMap_of_regular {original target : MoleculeData} {d : ℕ}
    (trace : ODeletionPrefix original target)
    (presentations : original.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d original.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (edge : original.incidence.Edge) :
    (trace.stateTransport state).1 (trace.edgeMap edge) = state.1 edge :=
  trace.stateTransport_phase_edgeMap presentations state
    (overlapCopies_of_regular presentations epsilon state regular) edge

/-- Every bottom end of the target is the image of an original bottom end. -/
theorem exists_bottomEnd_preimage {original target : MoleculeData}
    (trace : ODeletionPrefix original target) :
    ∀ edge : target.incidence.Edge, target.incidence.IsBottomEnd edge →
      ∃ originalEdge : original.incidence.Edge,
        original.incidence.IsBottomEnd originalEdge ∧ trace.edgeMap originalEdge = edge := by
  induction trace with
  | done _ _ =>
      intro edge bottom
      exact ⟨edge, bottom, rfl⟩
  | step first rest ih =>
      intro edge bottom
      obtain ⟨middle, middleBottom, middleMap⟩ := ih edge bottom
      refine ⟨(first.bottomEndEquiv.symm ⟨middle, middleBottom⟩).val,
        (first.bottomEndEquiv.symm ⟨middle, middleBottom⟩).property, ?_⟩
      have read := first.bottomEndEquiv_edge (first.bottomEndEquiv.symm ⟨middle, middleBottom⟩)
      rw [Equiv.apply_symm_apply] at read
      show rest.edgeMap (first.edgeMap (first.bottomEndEquiv.symm ⟨middle, middleBottom⟩).val) =
        edge
      rw [← read]
      exact middleMap

/-- Every top end of the target is the image of an original top end. -/
theorem exists_topEnd_preimage {original target : MoleculeData}
    (trace : ODeletionPrefix original target) :
    ∀ edge : target.incidence.Edge, target.incidence.IsTopEnd edge →
      ∃ originalEdge : original.incidence.Edge,
        original.incidence.IsTopEnd originalEdge ∧ trace.edgeMap originalEdge = edge := by
  induction trace with
  | done _ _ =>
      intro edge top
      exact ⟨edge, top, rfl⟩
  | step first rest ih =>
      intro edge top
      obtain ⟨middle, middleTop, middleMap⟩ := ih edge top
      refine ⟨(first.topEndEquiv.symm ⟨middle, middleTop⟩).val,
        (first.topEndEquiv.symm ⟨middle, middleTop⟩).property, ?_⟩
      have read := first.topEndEquiv_edge (first.topEndEquiv.symm ⟨middle, middleTop⟩)
      rw [Equiv.apply_symm_apply] at read
      show rest.edgeMap (first.edgeMap (first.topEndEquiv.symm ⟨middle, middleTop⟩).val) = edge
      rw [← read]
      exact middleMap

/-- In a line-path well-formed incidence every end is a bottom or a top end. -/
private theorem isBottomEnd_or_isTopEnd {M : RawIncidence} (hpath : M.LinePathWellFormed)
    {edge : M.Edge} (member : edge ∈ M.endEdges) : M.IsBottomEnd edge ∨ M.IsTopEnd edge := by
  have sided (status : EndStatus) (form : M.edgeForm edge = .nonemptyEnd status) :
      M.IsBottomEnd edge ∨ M.IsTopEnd edge := by
    have arity := hpath.nonemptyEndArity edge status form
    obtain ⟨port, portMember⟩ := Finset.card_pos.mp (by omega : 0 < (M.portsOfEdge edge).card)
    cases side : M.portSide port with
    | bottom => exact Or.inl ((M.mem_bottomEndEdges edge).mpr ⟨member, Or.inr ⟨port, portMember, side⟩⟩)
    | top => exact Or.inr ((M.mem_topEndEdges edge).mpr ⟨member, Or.inr ⟨port, portMember, side⟩⟩)
  rcases (M.mem_endEdges edge).mp member with free | fixed | empty
  · exact sided .free free
  · exact sided .fixed fixed
  · exact Or.inl ((M.mem_bottomEndEdges edge).mpr ⟨member, Or.inl empty⟩)

/-- **Every end edge of the target is the image of an original end edge.** -/
theorem exists_endEdge_preimage {original target : MoleculeData}
    (trace : ODeletionPrefix original target) (edge : target.incidence.Edge)
    (member : edge ∈ target.incidence.endEdges) :
    ∃ originalEdge ∈ original.incidence.endEdges, trace.edgeMap originalEdge = edge := by
  rcases isBottomEnd_or_isTopEnd trace.target_wellFormed.linePathWellFormed member with
    bottom | top
  · obtain ⟨originalEdge, originalBottom, map⟩ := exists_bottomEnd_preimage trace edge bottom
    exact ⟨originalEdge, ((original.incidence.mem_bottomEndEdges originalEdge).mp
      originalBottom).1, map⟩
  · obtain ⟨originalEdge, originalTop, map⟩ := exists_topEnd_preimage trace edge top
    exact ⟨originalEdge, ((original.incidence.mem_topEndEdges originalEdge).mp
      originalTop).1, map⟩

/-- **The original PLUS input is supported in the original strict time
domain**: if the real-time zero extension of
`definition73FullProofPlusMagnitudeInput` is nonzero at an original all-edge
state, its clocks lie in `definition73RealAssociatedTimeDomain`. -/
theorem timeDomain_of_plusTimeZeroExtension_ne_zero {d : ℕ} {data : MoleculeData}
    {wellFormed : data.WellFormed} {epsilon : ℝ} (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (nonzero : definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive labels tau fA
          initialLinks)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm state) ≠ 0) :
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
  by_contra outside
  have inputOutside : ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      hfull).symm state).2 ∉ definition73RealAssociatedTimeDomain data.layers tau := outside
  apply nonzero
  rw [definition73RealTimeZeroExtension_equation78Plus_eq_bottomWeight, ite_eq_right inputOutside]

/-! ## The word graph -/

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The word graph gives the target readback graph** at the transported
state, for every target presentation family. -/
theorem readbackGraph_of_wordReadbackGraph (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations :
      (output.word.target leaf.1).incidence.Definition73AtomBranchPresentationFamily)
    {parameters : Parameters (wordSpine output leaf no33B).2 d}
    {state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence}
    (graph : (parameters, state) ∈
      wordReadbackGraph output leaf no33B choices orientations sourcePresentations) :
    (parameters, (output.word.trace leaf.1).stateTransport state) ∈
      readbackGraph (wordSpine output leaf no33B).2 choices orientations (targetFull output leaf)
        d epsilon targetPresentations :=
  ⟨regular_stateTransport (output.word.trace leaf.1) sourcePresentations targetPresentations
    epsilon state graph.1, graph.2⟩

/-- **W3: the selected source clocks are the original clocks** of their
retained source atoms, on the word graph. -/
theorem wordSelectedClocks_eq_of_graph (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ)
    (velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d
        ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      wordReadbackGraph output leaf no33B choices orientations sourcePresentations) :
    wordSelectedClocks output leaf no33B time = fun atom => state.2 atom.val := by
  funext atom
  have member : atom.val ∈ sourceSelectedAtoms output leaf no33B := by
    by_contra absent
    exact (Finset.mem_sdiff.mp atom.property).2
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)
  have decoded : (output.word.trace leaf.1).retainedAtomEmbedding
      ((sourceSelectedEquiv output leaf no33B).symm ⟨atom.val, member⟩).val = atom.val :=
    congrArg Subtype.val ((sourceSelectedEquiv output leaf no33B).apply_symm_apply
      ⟨atom.val, member⟩)
  have clock := timeReadback (wordSpine output leaf no33B).2 choices orientations
    (targetFull output leaf) d epsilon _ ((output.word.trace leaf.1).stateTransport state) graph.2
    ((sourceSelectedEquiv output leaf no33B).symm ⟨atom.val, member⟩)
  rw [MeasurableEquiv.apply_symm_apply, stateTransport_clock, decoded] at clock
  exact clock

/-- **W3: nonzero support in time.** On the word graph, an original state in
the original strict time domain puts the selected clocks in the original
projected domain, the unselected source atoms omitted. -/
theorem wordSelectedClocks_mem_projectedDomain_of_graph (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ)
    (velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d
        ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      wordReadbackGraph output leaf no33B choices orientations sourcePresentations)
    (tau : PositiveLayerWidth)
    (intime : state.2 ∈ definition73RealAssociatedTimeDomain source.molecule.data.layers tau) :
    wordSelectedClocks output leaf no33B time ∈
      projectedDomain source.molecule.data.layers tau
        (Finset.univ \ sourceSelectedAtoms output leaf no33B) := by
  rw [wordSelectedClocks_eq_of_graph output leaf no33B choices orientations sourcePresentations
    omega time velocity state graph]
  exact ⟨state.2, intime, rfl⟩

/-- **W4: the C-scattering / O-copy inputs of the actual velocity image on the
word graph.** For any slot geometry of the selected terminals of the leaf's
co-spine tree, at the state transported from the original state: the O copies
of every target O atom at the glued restricted state, the literal slot
velocities of a selected C terminal scattered by its selected normal, the
copied slot velocities of a selected O terminal, and the selected velocity at
every `F` slot. -/
theorem wordOverlapVelocityImage_inputs (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (witness : IncomingWitness (wordSpine output leaf no33B).2 choices orientations)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations :
      (output.word.target leaf.1).incidence.Definition73AtomBranchPresentationFamily)
    (omega : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → ℝ)
    (velocity : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Velocity d)
    (state : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjection (wordSpine output leaf no33B).2 d
        ((terminalCoordinates (wordSpine output leaf no33B).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), state) ∈
      wordReadbackGraph output leaf no33B choices orientations sourcePresentations)
    (atom : (t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2)) →
      (terminalData (wordSpine output leaf no33B).1 t.1).incidence.Atom)
    (p : (t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2)) →
      (terminalData (wordSpine output leaf no33B).1 t.1).incidence.Definition73AtomBranchPresentation
        (atom t))
    (side : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2) → Side)
    (H : (t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2)) →
      Definition73FixedEdge (terminalData (wordSpine output leaf no33B).1 t.1).incidence)
    (F : (t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2)) →
      Definition73StarEdge (terminalData (wordSpine output leaf no33B).1 t.1).incidence)
    (slots : ∀ t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2),
      (H t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 0 else (p t).topEdgeAtSlot 0) ∧
      (F t).1 = (if side t = .bottom then (p t).bottomEdgeAtSlot 1 else (p t).topEdgeAtSlot 1)) :
    let targetState := (output.word.trace leaf.1).stateTransport state
    let originalFixed :=
      definition73RestrictFixedPhase d (output.word.target leaf.1).incidence targetState.1
    let starInput : Definition73RealAssociatedVariables d (output.word.target leaf.1).incidence :=
      (definition73RestrictStarPhase d (output.word.target leaf.1).incidence targetState.1,
        targetState.2)
    let read := fun (t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2))
        (edge : (terminalData (wordSpine output leaf no33B).1 t.val).incidence.Edge) =>
      ((terminalState (wordSpine output leaf no33B).1 d originalFixed starInput t.val).1 edge).2
    (∀ targetAtom : (output.word.target leaf.1).incidence.Atom,
      (output.word.target leaf.1).incidence.atomKind targetAtom = .O →
        (targetPresentations targetAtom).outgoingPhasePair
            (definition73GlueFixedPhase d (output.word.target leaf.1).incidence originalFixed
              starInput.1) =
          (targetPresentations targetAtom).incomingPhasePair
            (definition73GlueFixedPhase d (output.word.target leaf.1).incidence originalFixed
              starInput.1)) ∧
    (∀ t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2),
      (terminalData (wordSpine output leaf no33B).1 t.val).incidence.atomKind (atom t) = .C →
        read t ((p t).topEdgeAtSlot 0) =
          HardSphere.postVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d) ∧
        read t ((p t).topEdgeAtSlot 1) =
          HardSphere.postPartnerVelocity (read t ((p t).bottomEdgeAtSlot 0))
            (read t ((p t).bottomEdgeAtSlot 1)) (omega t : Velocity d)) ∧
    (∀ t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2),
      (terminalData (wordSpine output leaf no33B).1 t.val).incidence.atomKind (atom t) = .O →
        read t ((p t).topEdgeAtSlot 0) = read t ((p t).bottomEdgeAtSlot 0) ∧
        read t ((p t).topEdgeAtSlot 1) = read t ((p t).bottomEdgeAtSlot 1)) ∧
    (∀ t : ↥(selectedTerminalComponents (wordSpine output leaf no33B).2),
      read t (F t).val = velocity t) :=
  overlapVelocityImage_inputs (wordSpine output leaf no33B).2 choices orientations witness
    (targetFull output leaf) d epsilon targetPresentations omega time velocity
    ((output.word.trace leaf.1).stateTransport state)
    (readbackGraph_of_wordReadbackGraph output leaf no33B choices orientations
      sourcePresentations targetPresentations graph)
    atom p side H F slots

end

end Boltzmann.Molecule.MixedFixedRootComposition.Reorder.Word
