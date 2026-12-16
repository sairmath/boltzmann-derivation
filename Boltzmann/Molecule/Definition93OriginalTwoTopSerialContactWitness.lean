module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialRawReadback

/-!
# One original contact witness at the serial two-top inner fiber



Locked arXiv:2408.07818v3, Proposition 9.3(1), printed pages 78--79.
The ORIGINAL fixed ends remain F.top0/G.top1, and the ORIGINAL bond is
F.bottom0=G.top0. The actual inner G backward kernel therefore sees the
dependent ordered pair (bottomF.1, supplied G.top1), without relabelling.

A nonzero lower integral under this exact kernel supplies one strict
contact time and one complete original decoded state on which the SAME
Q is nonzero. For C, the regular contact input reverses both velocities,
and the original G clock is minus the regular-contact time. For O,
neither the pair nor its clock is reversed. The actual original G clock
is used in the final contact equation, and the same state supplies both
F/G ordered phase pairs and both signed clocks.

No measurable contact choice, contact/alignment/source law, AE, support,
positive radius or dimension premise is supplied. Even Q measurability
is unnecessary for this necessary witness, because the actual fiber is
zero or a unit Dirac with measurable singletons. Both algebraic C/O laws
are retained; no physical regular serial-O case or analytic gain is
asserted, nor is the original time domain replaced by a reflected one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialContactWitness

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal OriginalTwoTopSerialRawReadback
open scoped ENNReal

noncomputable section

private theorem exists_backward_contact_witness
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ)
    (top : PhasePoint d × PhasePoint d)
    (test : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) :
    let contactPair := match kind with | .C => reversePair top | .O => top
    let source := match kind with
      | .C => reverseContactKernel d epsilon top
      | .O => definition73RegularContactKernel d .O (epsilon, top)
    (∫⁻ output, test output ∂source) ≠ 0 →
      ∃ time : ℝ,
        time ∈ definition73IncomingTimes
          (contactPair.1.1 - contactPair.2.1) (contactPair.1.2 - contactPair.2.2) ∧
        ‖contactPair.1.1 - contactPair.2.1 +
          time • (contactPair.1.2 - contactPair.2.2)‖ = epsilon ∧
        let output : ℝ × (PhasePoint d × PhasePoint d) := match kind with
          | .C => (-time, reversePair
              (definition73SerialOutput .C epsilon (time, reversePair top)))
          | .O => (time, definition73SerialOutput .O epsilon (time, top))
        test output ≠ 0 ∧
          ‖top.1.1 - top.2.1 + output.1 • (top.1.2 - top.2.2)‖ = epsilon := by
  dsimp only
  cases kind with
  | C =>
    intro nonzero
    change (∫⁻ output, test output ∂reverseContactKernel d epsilon top) ≠ 0 at nonzero
    have contact : ∃ time ∈ definition73IncomingTimes
        ((reversePair top).1.1 - (reversePair top).2.1)
        ((reversePair top).1.2 - (reversePair top).2.2),
        ‖(reversePair top).1.1 - (reversePair top).2.1 +
          time • ((reversePair top).1.2 - (reversePair top).2.2)‖ = epsilon := by
      by_contra absent
      apply nonzero
      rw [reverseContactKernel_apply,
        definition73RegularContactKernel_eq_zero .C epsilon (reversePair top) absent,
        Measure.map_zero, lintegral_zero_measure]
    obtain ⟨time, strict, radius⟩ := contact
    refine ⟨time, strict, radius, ?_⟩
    change test (-time, reversePair
        (definition73SerialOutput .C epsilon (time, reversePair top))) ≠ 0 ∧
      ‖top.1.1 - top.2.1 + (-time) • (top.1.2 - top.2.2)‖ = epsilon
    have evaluation : (∫⁻ output, test output ∂reverseContactKernel d epsilon top) =
        test (-time, reversePair
          (definition73SerialOutput .C epsilon (time, reversePair top))) := by
      rw [reverseContactKernel_apply,
        definition73RegularContactKernel_eq_dirac .C (reversePair top) strict radius,
        Measure.map_dirac' measurable_reverseOutput, lintegral_dirac]
      rfl
    refine ⟨fun zero => nonzero (evaluation.trans zero), ?_⟩
    have reversed : time • (-top.1.2 - -top.2.2) =
        (-time) • (top.1.2 - top.2.2) := by
      module
    simpa only [reversePair, reversed] using radius
  | O =>
    intro nonzero
    change (∫⁻ output, test output
      ∂definition73RegularContactKernel d .O (epsilon, top)) ≠ 0 at nonzero
    have contact : ∃ time ∈ definition73IncomingTimes
        (top.1.1 - top.2.1) (top.1.2 - top.2.2),
        ‖top.1.1 - top.2.1 + time • (top.1.2 - top.2.2)‖ = epsilon := by
      by_contra absent
      apply nonzero
      rw [definition73RegularContactKernel_eq_zero .O epsilon top absent,
        lintegral_zero_measure]
    obtain ⟨time, strict, radius⟩ := contact
    refine ⟨time, strict, radius, ?_⟩
    change test (time, definition73SerialOutput .O epsilon (time, top)) ≠ 0 ∧
      ‖top.1.1 - top.2.1 + time • (top.1.2 - top.2.2)‖ = epsilon
    have evaluation : (∫⁻ output, test output
        ∂definition73RegularContactKernel d .O (epsilon, top)) =
        test (time, definition73SerialOutput .O epsilon (time, top)) := by
      rw [definition73RegularContactKernel_eq_dirac .O top strict radius, lintegral_dirac]
    exact ⟨fun zero => nonzero (evaluation.trans zero), radius⟩

/-- At the literal serial F.bottom0/G.top0 bond, a nonzero ACTUAL inner
G lower integral gives one strict contact and one complete original
Q-support state. Both original phase pairs, both signed clocks and the
second-contact equation are read on that SAME state. -/
theorem exists_original_contact_witness_of_inner_integral_ne_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (fixed : FixedTopPhase d data.incidence) (phase : PhasePoint d)
    (bottomF : PhasePoint d × PhasePoint d) (timeF : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let top := (topSplit hp).symm (fixed, fun _ => phase)
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let sharedPair := (bottomF.1, fixed fixedG)
    let decode := fun backG : ℝ × (PhasePoint d × PhasePoint d) =>
      terminalRawChart schedule hp presentations last two.symm
        (definition73GrowingHistoryAppend 1
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hp
              (Function.update (Function.update previous firstOwners.1 backG.2.1)
                firstOwners.2 backG.2.2),
              (sharedPair, backG.1)),
            ((fixed fixedF, phase), timeF)))
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    let contactPair := match data.incidence.atomKind G with
      | .C => reversePair sharedPair | .O => sharedPair
    (∫⁻ backG, Q (decode backG)
      ∂backward (data.incidence.atomKind G) sharedPair) ≠ 0 →
      ∃ time : ℝ,
        time ∈ definition73IncomingTimes
          (contactPair.1.1 - contactPair.2.1) (contactPair.1.2 - contactPair.2.2) ∧
        ‖contactPair.1.1 - contactPair.2.1 +
          time • (contactPair.1.2 - contactPair.2.2)‖ = epsilon ∧
        let backG : ℝ × (PhasePoint d × PhasePoint d) := match data.incidence.atomKind G with
          | .C => (-time, reversePair
              (definition73SerialOutput .C epsilon (time, reversePair sharedPair)))
          | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
        let state := decode backG
        Q state ≠ 0 ∧
          (presentations F).incomingPhasePair state.1 = bottomF ∧
          (presentations F).outgoingPhasePair state.1 = (fixed fixedF, phase) ∧
          state.2 F = timeF ∧
          (presentations G).incomingPhasePair state.1 = backG.2 ∧
          (presentations G).outgoingPhasePair state.1 = sharedPair ∧
          state.2 G = (match data.incidence.atomKind G with | .C => -time | .O => time) ∧
          ‖sharedPair.1.1 - sharedPair.2.1 +
            state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let top := (topSplit hp).symm (fixed, fun _ => phase)
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let sharedPair := (bottomF.1, fixed fixedG)
  let decode := fun backG : ℝ × (PhasePoint d × PhasePoint d) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2),
            (sharedPair, backG.1)),
          ((fixed fixedF, phase), timeF)))
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  dsimp only
  intro nonzero
  have actualNonzero :
      (∫⁻ output, Q (decode output) ∂(match data.incidence.atomKind G with
        | .C => reverseContactKernel d epsilon sharedPair
        | .O => definition73RegularContactKernel d .O (epsilon, sharedPair))) ≠ 0 := by
    change (∫⁻ output, Q (decode output)
      ∂backward (data.incidence.atomKind G) sharedPair) ≠ 0 at nonzero
    cases kindEq : data.incidence.atomKind G with
    | C => simpa only [backward, kindEq] using nonzero
    | O => simpa only [backward, kindEq, Kernel.comap_apply] using nonzero
  obtain ⟨time, strict, radius, originalNonzero, contact⟩ :=
    exists_backward_contact_witness (data.incidence.atomKind G) epsilon sharedPair
      (fun output => Q (decode output)) actualNonzero
  refine ⟨time, strict, radius, ?_⟩
  let backG : ℝ × (PhasePoint d × PhasePoint d) :=
    match (generalizing := false) data.incidence.atomKind G with
    | .C => (-time, reversePair
        (definition73SerialOutput .C epsilon (time, reversePair sharedPair)))
    | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
  let state := decode backG
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule fixed phase bottomF backG.2 timeF backG.1
  change (presentations F).incomingPhasePair state.1 = bottomF ∧
    (presentations F).outgoingPhasePair state.1 = (fixed fixedF, phase) ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = backG.2 ∧
    (presentations G).outgoingPhasePair state.1 = sharedPair ∧
    state.2 G = backG.1 at reads
  have signedTime : backG.1 =
      (match data.incidence.atomKind G with | .C => -time | .O => time) := by
    cases kindEq : data.incidence.atomKind G <;> simp only [backG, kindEq]
  change Q state ≠ 0 ∧
    (presentations F).incomingPhasePair state.1 = bottomF ∧
    (presentations F).outgoingPhasePair state.1 = (fixed fixedF, phase) ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = backG.2 ∧
    (presentations G).outgoingPhasePair state.1 = sharedPair ∧
    state.2 G = (match data.incidence.atomKind G with | .C => -time | .O => time) ∧
    ‖sharedPair.1.1 - sharedPair.2.1 +
      state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon
  refine ⟨originalNonzero, reads.1, reads.2.1, reads.2.2.1, reads.2.2.2.1,
    reads.2.2.2.2.1, reads.2.2.2.2.2.trans signedTime, ?_⟩
  rw [reads.2.2.2.2.2]
  exact contact

end

end Boltzmann.Molecule.OriginalTwoTopSerialContactWitness
