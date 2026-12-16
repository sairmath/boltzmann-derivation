module

public import Boltzmann.Molecule.Definition93IncomingOMixedRawReadback

/-!
# One actual O contact and one original mixed-boundary support state



Locked arXiv:2408.07818v3, Definition7.3(4), printed64--65, and complete
Proposition9.3(1), printed78--79, especially (9.26)--(9.29).

The actual inner O regular-contact kernel sees the recovered F bottom
slot together with the supplied G phase. A nonzero lower integral forces
a strict incoming contact and its exact Dirac output. O preserves the
ordered pair and original signed time. C1126 then reads all original F/G
pairs and clocks on ONE complete state where the SAME Q is nonzero.
In particular the original F.top0 and G.bottom1 reads are derived on this
state, rather than obtained by retagging fixed flags or an ambient AE claim.

No measurable contact selector, Q measurability, supplied contact/source/
alignment/L1, radius positivity or dimension positivity is assumed.
This is a necessary witness for the actual regular inner fiber, not a
physical unrestricted Delta identity or an analytic bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedContactWitness

open Classical MeasureTheory
open IncomingOMixedTopChart IncomingOMixedRawReadback OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open scoped ENNReal

noncomputable section

/-- A nonzero actual inner O fiber supplies a strict original contact and
one SAMEQ-support state with both original mixed-boundary coordinates. -/
theorem exists_original_O_contact_witness_of_inner_integral_ne_zero
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (epsilon : ℝ)
    (phases : PhasePoint d × (PhasePoint d × PhasePoint d))
    (bottomF : PhasePoint d × PhasePoint d) (timeF : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    let hp := wellFormed.linePathWellFormed
    let two := atomCount_eq_two F G different exhaustive
    let first := Fin.cast two.symm (0 : Fin 2)
    let last := Fin.cast two.symm (1 : Fin 2)
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let top := (originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
    let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
      lastOwners.2 bottomF.2
    let sharedPair := (definition73PhasePairAtSlot bottomF slot, phases.2.2)
    let decode := fun backG : ℝ × (PhasePoint d × PhasePoint d) =>
      terminalRawChart schedule hp presentations last two.symm
        (definition73GrowingHistoryAppend 1
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hp
              (Function.update (Function.update previous firstOwners.1 backG.2.1)
                firstOwners.2 backG.2.2), (sharedPair, backG.1)),
            ((phases.1, phases.2.1), timeF)))
    (∫⁻ backG, Q (decode backG)
      ∂definition73RegularContactKernel d (data.incidence.atomKind G) (epsilon, sharedPair)) ≠ 0 →
      ∃ time : ℝ,
        time ∈ definition73IncomingTimes
          (sharedPair.1.1 - sharedPair.2.1) (sharedPair.1.2 - sharedPair.2.2) ∧
        ‖sharedPair.1.1 - sharedPair.2.1 +
          time • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon ∧
        let state := decode (time, sharedPair)
        Q state ≠ 0 ∧
          (presentations F).incomingPhasePair state.1 = bottomF ∧
          (presentations F).outgoingPhasePair state.1 = (phases.1, phases.2.1) ∧
          state.2 F = timeF ∧
          (presentations G).incomingPhasePair state.1 = sharedPair ∧
          (presentations G).outgoingPhasePair state.1 = sharedPair ∧
          state.2 G = time ∧
          state.1 ((presentations F).topEdgeAtSlot 0) = phases.1 ∧
          state.1 ((presentations G).bottomEdgeAtSlot 1) = phases.2.2 ∧
          ‖sharedPair.1.1 - sharedPair.2.1 +
            state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let top := (originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d).symm phases
  let previous := Function.update (Function.update top lastOwners.1 bottomF.1)
    lastOwners.2 bottomF.2
  let sharedPair := (definition73PhasePairAtSlot bottomF slot, phases.2.2)
  let decode := fun backG : ℝ × (PhasePoint d × PhasePoint d) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update previous firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2), (sharedPair, backG.1)),
          ((phases.1, phases.2.1), timeF)))
  dsimp only
  intro nonzero
  change (∫⁻ backG, Q (decode backG)
    ∂definition73RegularContactKernel d (data.incidence.atomKind G) (epsilon, sharedPair)) ≠ 0
      at nonzero
  rw [hO] at nonzero
  have contact : ∃ time ∈ definition73IncomingTimes
      (sharedPair.1.1 - sharedPair.2.1) (sharedPair.1.2 - sharedPair.2.2),
      ‖sharedPair.1.1 - sharedPair.2.1 +
        time • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon := by
    by_contra absent
    apply nonzero
    rw [definition73RegularContactKernel_eq_zero .O epsilon sharedPair absent,
      lintegral_zero_measure]
  obtain ⟨time, strict, radius⟩ := contact
  have evaluation : (∫⁻ backG, Q (decode backG)
      ∂definition73RegularContactKernel d .O (epsilon, sharedPair)) =
      Q (decode (time, sharedPair)) := by
    rw [definition73RegularContactKernel_eq_dirac .O sharedPair strict radius, lintegral_dirac]
    rfl
  have support : Q (decode (time, sharedPair)) ≠ 0 :=
    fun zero => nonzero (evaluation.trans zero)
  let state := decode (time, sharedPair)
  have reads := terminalRawChart_two_contact_readbacks data wellFormed F G different
    exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond noEmpty
    schedule phases bottomF sharedPair timeF time
  change (presentations F).incomingPhasePair state.1 = bottomF ∧
    (presentations F).outgoingPhasePair state.1 = (phases.1, phases.2.1) ∧
    state.2 F = timeF ∧
    (presentations G).incomingPhasePair state.1 = sharedPair ∧
    (presentations G).outgoingPhasePair state.1 = sharedPair ∧
    state.2 G = time at reads
  have fixedF : state.1 ((presentations F).topEdgeAtSlot 0) = phases.1 :=
    congrArg Prod.fst reads.2.1
  have fixedG : state.1 ((presentations G).bottomEdgeAtSlot 1) = phases.2.2 :=
    congrArg Prod.snd reads.2.2.2.1
  refine ⟨time, strict, radius, support, reads.1, reads.2.1, reads.2.2.1,
    reads.2.2.2.1, reads.2.2.2.2.1, reads.2.2.2.2.2, fixedF, fixedG, ?_⟩
  change ‖sharedPair.1.1 - sharedPair.2.1 +
    state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon
  rw [reads.2.2.2.2.2]
  exact radius

end

end Boltzmann.Molecule.IncomingOMixedContactWitness
