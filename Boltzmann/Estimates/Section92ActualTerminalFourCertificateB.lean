module

public import Boltzmann.Estimates.Section92ActualGoodFourTransferB
public import Boltzmann.Estimates.Section92ActualTerminalEventTransferB

/-!
# The terminal certificate of a leaf whose first run component is a `{4}`

Locked arXiv:2408.07818v3: Definition 9.4(2a),(3e) (printed p. 76,
pp. 83–84), Proposition 9.1(3) and Proposition 9.2(2), (9.16)–(9.17)
(pp. 75–77), the normalization (7.6) (p. 65) and the fold (9.74)–(9.80)
(pp. 88–89).

The terminal of the extended fold (`Section92ActualTerminalEventTransferB`)
reads the first run component through the certificate
`TerminalBlockCertificateB`. This module derives its shape premises.

* `restriction_regularB`: every state of the leaf's goodness restriction is a
  regular contact state of the leaf's target (it is the deletion transport of
  a state of the original support, `regular_stateTransport`). Hence the
  phase of `z` at the original edge read by a prefix edge of a port is the
  phase of `z` at the port's target edge (`prefix_port_target_phase`).
* `first_component_isolatedB`: the first run component (nothing is cut before
  it) has no broken segment, so its atoms have degree `4`: it is a `{4}` or a
  `{44}`.
* `terminal_atomCount_of_fourB`: if it is a `{4}`, the terminal remainder `R_N`
  has exactly one atom (the frame of the reversed build at the terminal index
  is the first block of the plan).
* `terminal_box_certificateB`: the box certificate of a first `{4}` that is not
  good or carries an initial-gain mark; `terminal_pair_certificateB`: the
  (9.16) pair certificate of a first `{4}` with an end pair `ei ≠ ej`
  (non-serial at an O atom) and `PositionsNear` or `VelocitiesNear`; the
  slots of the terminal piece are its four presentation ports, identified with
  the remainder ports of `ei`, `ej`.
* `terminal_certificateB_of_links`: the certificate of every leaf, from two
  named inputs: a first `{4}` that is good only through an initial link, and a
  first `{44}` (its `FortyFourShapeB` is not derived, see
  `Section92ActualFortyFourShapeB`). The external branch (3e)(i) cannot occur
  for the first component (no component is listed before it).

Nonclaims: no estimate, no initial-link gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualTerminalFourCertificateB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualEventTransfersB Section92ActualPrefixBlockReaderB
open Section92ActualGoodThreeTransfersB Section92ActualGoodThreeEventParent
open Section92ActualGoodThreeEventChart (SerialSlots)
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalEventTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualPrefixPortIdentificationB Section92ActualGoodFourTransferB
open scoped ENNReal

noncomputable section

section Terminal

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-! ## The goodness restriction is regular -/

/-- **Every state of the goodness restriction is a regular contact state** of
the leaf's target: it is the deletion transport of a state of the original
support, whose contacts are regular. -/
theorem restriction_regularB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {z : RawIncidence.Definition94Variables d (output.word.target leaf.1).incidence}
    (member : z ∈ (goodnessContext input output.word leaf).restriction) :
    ∀ atom, z ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
      atom).definition73RegularContactStateSet epsilon := by
  obtain ⟨y, ⟨s, ⟨support, -⟩, rfl⟩, rfl⟩ := member
  unfold ActualProfileCutTree.P818.stageMap
  rw [MeasurableEquiv.apply_symm_apply]
  exact regular_stateTransport (output.word.trace leaf.1) input.presentations _ epsilon _
    support.2

/-- On the goodness restriction, the original edge read by the edge of a
prefix port carries the phase of the port's target edge. -/
theorem prefix_port_target_phase (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    {z : RawIncidence.Definition94Variables d (output.word.target leaf.1).incidence}
    (member : z ∈ (goodnessContext input output.word leaf).restriction)
    (P : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port) :
    z.1 (actualBuildPrefixOriginalEdgeB output leaf select noTwo n
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P)) =
      z.1 ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P)) := by
  rw [← actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d z]
  exact (actual_build_prefix_frame_source_readbackB (epsilon := epsilon) output leaf select noTwo
    n d z (restriction_regularB output leaf member)).2.1 P

/-! ## The first run component -/

/-- **The first run component is a `{4}` or a `{44}`**: nothing is cut before
it, so none of its segments is broken and its atoms have degree `4`. -/
theorem first_component_isolatedB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) :
    X.IsFour ∨ X.IsFortyFour := by
  have full : (output.word.target leaf.1).incidence.IsFull := targetFullCore output leaf
  have targetWf := (output.word.trace leaf.1).target_wellFormed
  have notDead : ∀ e, ¬ X.dead e := by
    intro e dead
    obtain ⟨a, member, -⟩ := (dead_iff_earlierB output leaf lookup e).mp dead
    simp [CutMolecule.atomsUnion] at member
  have four : ∀ a, X.degree a = 4 := by
    intro a
    have empty : X.fixedPortsAt a = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro port member
      exact notDead _ (dead_of_portForm_fixed full ((mem_fixedPortsAt_iff X a port).mp member).2)
    have total := card_fixedPortsAt_add_degree targetWf.atomsHaveTwoTopPorts
      targetWf.atomsHaveTwoBottomPorts X a
    rw [empty, Finset.card_empty] at total
    omega
  have elementary := output_elementaryCore output leaf X (List.mem_of_getElem? lookup)
  rcases elementary with ⟨n, -, two⟩ | ⟨n, -, three⟩ | isFour | ⟨m, n, -, -, -, three, -⟩ |
    isFortyFour
  · have := four n
    have := two.1
    omega
  · have := four n
    omega
  · exact Or.inl isFour
  · have := four m
    omega
  · exact Or.inr isFortyFour

/-- **The terminal remainder of a first `{4}` has one atom**: at the terminal
index the frame of the reversed build is the first block of the plan, the
block of the first `{4}`. -/
theorem terminal_atomCount_of_fourB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour) :
    (terminalRemainderB output leaf select noTwo).data.incidence.atomCount = 1 := by
  obtain ⟨rest, plan⟩ := refinePlanB_eq_cons_of_isolated output leaf select lookup (Or.inl four)
  have below : terminalIndexB output leaf select <
      (refinePlanB select (outputMolecule output.word leaf)).length := by
    unfold terminalIndexB
    rw [plan, List.length_cons]
    omega
  obtain ⟨-, image, -⟩ := prefixBuildB_of_lt output leaf select noTwo
    (terminalIndexB output leaf select) (Or.inl below)
  have dropEq : (refinePlanB select (outputMolecule output.word leaf)).reverse.drop
      (terminalIndexB output leaf select) =
      [(⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence)] := by
    unfold terminalIndexB
    rw [plan, List.reverse_cons, List.length_cons, Nat.add_sub_cancel]
    have length : rest.length = rest.reverse.length := List.length_reverse.symm
    rw [length, List.drop_left]
  rw [dropEq, atomsOfB_singleton] at image
  obtain ⟨a, atomsA, -⟩ := four
  rw [atomsA] at image
  obtain ⟨x, hx⟩ := (image a).mp (Finset.mem_singleton_self a)
  have unique : ∀ y, y = x := by
    intro y
    apply (terminalRemainderB output leaf select noTwo).atom.injective
    have member := (image ((terminalRemainderB output leaf select noTwo).atom y)).mpr ⟨y, rfl⟩
    rw [Finset.mem_singleton.mp member, hx]
  have cardinal : Fintype.card (terminalRemainderB output leaf select noTwo).data.incidence.Atom =
      1 := Fintype.card_eq_one_iff.mpr ⟨x, unique⟩
  simpa only [Identity.card] using cardinal

/-! ## The certificates -/

/-- **The box certificate of a first `{4}`** that is not good or carries an
initial-gain mark at its atom. -/
theorem terminal_box_certificateB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (paid : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X ∨
      InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms) :
    TerminalBlockCertificateB output leaf select noTwo :=
  .box X lookup four paid (terminal_atomCount_of_fourB output leaf select noTwo lookup four)

/-- Serial ports of the fixed output of a selection equal to `univ.erase site`
decode to serial ports. -/
theorem decode_serial_of_selection (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (selection : Finset data.incidence.Atom)
    (selEq : selection = Finset.univ.erase site)
    (q q' : (generalCutOutputData data wf selection false).incidence.Port)
    (serial : (generalCutOutputData data wf selection false).incidence.SerialPortsAt q q') :
    data.incidence.SerialPortsAt (generalCutOutputPortEquiv data wf selection false q).val
      (generalCutOutputPortEquiv data wf selection false q').val := by
  subst selEq
  exact decodePort_serial data wf site q q' serial.2.1 serial.2.2

/-- **The (9.16) pair certificate of a first `{4}`**: an end pair `ei ≠ ej` of
its atom (non-serial at an O atom) with `PositionsNear` or `VelocitiesNear`
throughout the restriction. -/
theorem terminal_pair_certificateB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (a : (output.word.target leaf.1).incidence.Atom) (atomsA : X.atoms = {a})
    (ei ej : (output.word.target leaf.1).incidence.Port) (endPair : X.EndPairAt a ei ej)
    (near : (goodnessContext input output.word leaf).VelocitiesNear
        ((output.word.target leaf.1).incidence.portEdge ei)
        ((output.word.target leaf.1).incidence.portEdge ej) ∨
      (goodnessContext input output.word leaf).PositionsNear
        ((output.word.target leaf.1).incidence.portEdge ei)
        ((output.word.target leaf.1).incidence.portEdge ej)) :
    TerminalBlockCertificateB output leaf select noTwo := by
  have one := terminal_atomCount_of_fourB output leaf select noTwo lookup four
  have bound := terminalIndexB_guard output leaf select
  -- the single atom of the terminal remainder is `a`
  obtain ⟨rest, plan⟩ := refinePlanB_eq_cons_of_isolated output leaf select lookup (Or.inl four)
  have below : terminalIndexB output leaf select <
      (refinePlanB select (outputMolecule output.word leaf)).length := by
    unfold terminalIndexB
    rw [plan, List.length_cons]
    omega
  obtain ⟨-, image, -⟩ := prefixBuildB_of_lt output leaf select noTwo
    (terminalIndexB output leaf select) (Or.inl below)
  have dropEq : (refinePlanB select (outputMolecule output.word leaf)).reverse.drop
      (terminalIndexB output leaf select) =
      [(⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence)] := by
    unfold terminalIndexB
    rw [plan, List.reverse_cons, List.length_cons, Nat.add_sub_cancel]
    have length : rest.length = rest.reverse.length := List.length_reverse.symm
    rw [length, List.drop_left]
  rw [dropEq, atomsOfB_singleton, atomsA] at image
  obtain ⟨site, siteEq⟩ := (image a).mp (Finset.mem_singleton_self a)
  have everyAtom : ∀ y, y = site := by
    intro y
    apply (terminalRemainderB output leaf select noTwo).atom.injective
    have member := (image ((terminalRemainderB output leaf select noTwo).atom y)).mpr ⟨y, rfl⟩
    rw [Finset.mem_singleton.mp member, siteEq]
  have selEq : (∅ : Finset (terminalRemainderB output leaf select noTwo).data.incidence.Atom) =
      Finset.univ.erase site := by
    ext y
    simp only [Finset.notMem_empty, Finset.mem_erase, Finset.mem_univ, and_true, false_iff,
      not_not]
    exact everyAtom y
  -- the remainder ports of `ei`, `ej`
  obtain ⟨atI, atJ, different, -, -, nonserial⟩ := endPair
  obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo
    (terminalIndexB output leaf select) bound
  obtain ⟨Pi, hPi, atPi⟩ := prefix_port_of_target output leaf select noTwo
    (terminalIndexB output leaf select) bound site ei (by rw [atI, siteEq])
  obtain ⟨Pj, hPj, atPj⟩ := prefix_port_of_target output leaf select noTwo
    (terminalIndexB output leaf select) bound site ej (by rw [atJ, siteEq])
  -- the terminal piece and its slots
  let pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  let shape : FourShapeB (terminalPieceB output leaf select noTwo) :=
    ⟨canonicalSchedule pieceWf, canonicalFamily pieceWf,
      (terminalPieceB_atomCount output leaf select noTwo).trans one⟩
  let qi := (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false).symm ⟨Pi, by simp⟩
  let qj := (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false).symm ⟨Pj, by simp⟩
  have decodedI : (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false qi).val = Pi :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have decodedJ : (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false qj).val = Pj :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨ki, slotI⟩ := exists_slot_of_port shape.schedule shape.presentations shape.one qi
  obtain ⟨kj, slotJ⟩ := exists_slot_of_port shape.schedule shape.presentations shape.one qj
  have kDifferent : ki ≠ kj := by
    intro same
    rw [same, slotJ] at slotI
    apply different
    rw [← hPi, ← hPj, ← decodedI, ← decodedJ, ← slotI]
  have legal : (terminalPieceB output leaf select noTwo).incidence.atomKind
      (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1))) = .O →
      ({ki, kj} : Finset (Fin 4)) ≠ {0, 2} ∧ ({ki, kj} : Finset (Fin 4)) ≠ {1, 3} := by
    intro kindO
    by_contra illegal
    have pieceSerial := slots_serial shape.schedule shape.presentations shape.one
      (serialSlots_of_illegal kDifferent illegal)
    rw [slotI, slotJ] at pieceSerial
    have decodedSerial := decode_serial_of_selection _ _ site ∅ selEq qi qj pieceSerial
    rw [decodedI, decodedJ] at decodedSerial
    have targetSerial := (faithful Pi Pj).mp decodedSerial
    rw [hPi, hPj] at targetSerial
    apply nonserial _ targetSerial
    have kind := generalCutOutput_atomKind (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false
      (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1)))
    rw [kindO] at kind
    have atomSite := everyAtom (generalCutOutputAtomEquiv
      (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ false
        (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1)))).val
    change AtomKind.O = (terminalRemainderB output leaf select noTwo).data.incidence.atomKind
      (generalCutOutputAtomEquiv (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false
          (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1)))).val at kind
    rw [atomSite, (terminalRemainderB output leaf select noTwo).atomKind, siteEq] at kind
    exact kind.symm
  -- the target edges of the slots carry the phases of `ei`, `ej`
  have slotTarget : ∀ (k : Fin 4) (P : (terminalRemainderB output leaf select noTwo).data.incidence.Port)
      (qq : (terminalPieceB output leaf select noTwo).incidence.Port),
      (generalCutOutputPortEquiv (terminalRemainderB output leaf select noTwo).data
        (terminalRemainderB output leaf select noTwo).wf ∅ false qq).val = P →
      chartSlotPort (shape.presentations (shape.schedule.atomAt (Fin.cast shape.one.symm
        (0 : Fin 1)))) .bottom k = qq →
      ∀ z ∈ (goodnessContext input output.word leaf).restriction,
        z.1 (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo) (shape.slot k)) =
        z.1 ((output.word.target leaf.1).incidence.portEdge
          ((terminalRemainderB output leaf select noTwo).port P)) := by
    intro k P qq decoded slot z member
    have slotEq : shape.slot k = (terminalPieceB output leaf select noTwo).incidence.portEdge qq := by
      rw [← slot]
      exact slotEdge_eq_portEdge shape.schedule shape.presentations shape.one k
    unfold prefixPieceTargetEdgeB
    rw [slotEq, isolatedPieceEdgeB_portEdge, decoded]
    exact prefix_port_target_phase output leaf select noTwo (terminalIndexB output leaf select)
      member P
  refine .pair X lookup four shape ki kj kDifferent legal ?_
  rcases near with velocity | position
  · right
    intro z member
    rw [slotTarget ki Pi qi decodedI slotI z member, slotTarget kj Pj qj decodedJ slotJ z member,
      hPi, hPj]
    exact velocity z member
  · left
    intro z member
    rw [slotTarget ki Pi qi decodedI slotI z member, slotTarget kj Pj qj decodedJ slotJ z member,
      hPi, hPj]
    exact position z member

/-- **The terminal certificate of every leaf, from the initial-link and
`{44}` inputs.** The first run component is a `{4}` or a `{44}`
(`first_component_isolatedB`), or the run output is empty (`noAtom`). A
first `{4}` that is not good or is gain-marked has the box certificate; a
good one with a near end pair has the pair certificate (its external branch
cannot occur: no component is listed before it). Left open: a first `{4}`
good only through an initial link (`linkFour`, the initial-link factor is not
exposed by the fold's test) and a first `{44}` (`fortyFourFirst`, its
`FortyFourShapeB` needs the regularity after fixing, which is not a clause of
Definition 9.4(3d)). -/
theorem terminal_certificateB_of_links (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (linkFour : ∀ X : (output.word.target leaf.1).incidence.CutComponent,
      (outputMolecule output.word leaf)[0]? = some X → X.IsFour →
      InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X →
      ¬ InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms →
      ¬ (∃ a, X.atoms = {a} ∧ ∃ ei ej : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt a ei ej ∧
          ((goodnessContext input output.word leaf).VelocitiesNear
              ((output.word.target leaf.1).incidence.portEdge ei)
              ((output.word.target leaf.1).incidence.portEdge ej) ∨
            (goodnessContext input output.word leaf).PositionsNear
              ((output.word.target leaf.1).incidence.portEdge ei)
              ((output.word.target leaf.1).incidence.portEdge ej))) →
      TerminalBlockCertificateB output leaf select noTwo)
    (fortyFourFirst : ∀ X : (output.word.target leaf.1).incidence.CutComponent,
      (outputMolecule output.word leaf)[0]? = some X → X.IsFortyFour →
      TerminalBlockCertificateB output leaf select noTwo) :
    TerminalBlockCertificateB output leaf select noTwo := by
  cases lookup : (outputMolecule output.word leaf)[0]? with
  | none =>
      have empty : outputMolecule output.word leaf = [] := by
        rw [List.getElem?_eq_none_iff] at lookup
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact .noAtom empty
  | some X =>
      rcases first_component_isolatedB output leaf lookup with four | fortyFour
      · by_cases paid : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X ∨
          InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms
        · exact terminal_box_certificateB output leaf select noTwo lookup four paid
        · obtain ⟨good, unmarked⟩ := not_or.mp paid
          have good := not_not.mp good
          by_cases pairNear : ∃ a, X.atoms = {a} ∧
              ∃ ei ej : (output.word.target leaf.1).incidence.Port, X.EndPairAt a ei ej ∧
              ((goodnessContext input output.word leaf).VelocitiesNear
                  ((output.word.target leaf.1).incidence.portEdge ei)
                  ((output.word.target leaf.1).incidence.portEdge ej) ∨
                (goodnessContext input output.word leaf).PositionsNear
                  ((output.word.target leaf.1).incidence.portEdge ei)
                  ((output.word.target leaf.1).incidence.portEdge ej))
          · obtain ⟨a, atomsA, ei, ej, endPair, near⟩ := pairNear
            exact terminal_pair_certificateB output leaf select noTwo lookup four a atomsA ei ej
              endPair near
          · exact linkFour X lookup four good unmarked pairNear
      · exact fortyFourFirst X lookup fortyFour

end Terminal

end

end Boltzmann.Estimates.Section92ActualTerminalFourCertificateB
