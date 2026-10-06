module

public import Boltzmann.Molecule.AssociatedReductionChronologicalCollisionWord
public import Boltzmann.Molecule.AssociatedReductionStrictPastFrontierReader
public import Boltzmann.Molecule.Definition73AssembledLocalDomain

/-!
# Genuine chronological collision subwords of each physical layer

Locked source: the middle layer dynamics in (5.94), printed pages 58--59
of arXiv:2408.07818v3. A single actual reduction supplies a chronological
schedule and both strict-past cuts. Its literal event interval constructs
a chronological collision branch between the two ACTUAL endpoint states.
Every pair is traced to its own C-atom and then to the original occurring
line carrier of the selected layer. O-events leave the same phase tuple
unchanged. All complementary lines and atom-free lines remain present.

The original absolute clock charts, actual contact selectors, and incoming
strict-past convention are retained. No subword, endpoint identity, layer
flow, or event correspondence is supplied. This constructs the physical
layer subword; identification with selected local prescribed dynamics and
the resulting full operator composition are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Classical Set
open scoped NNReal
noncomputable section

private theorem scheduledWindowWord
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d N}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (valid : data.incidence.Line → data.incidence.Line → Prop)
    (monotone : Monotone (fun index => r.absoluteClockAtomTimes (schedule.atomAt index)))
    (stop : ℝ) (endCount : ℕ) (endBound : endCount ≤ data.incidence.atomCount)
    (upper : ∀ index : Fin data.incidence.atomCount, index.val < endCount →
      r.absoluteClockAtomTimes (schedule.atomAt index) < stop)
    (remaining : ℕ) :
    ∀ (count : ℕ) (hcount : count ≤ data.incidence.atomCount)
      (_finish : count + remaining = endCount) (start : ℝ)
      (_lower : ∀ index : Fin data.incidence.atomCount, count ≤ index.val →
        start ≤ r.absoluteClockAtomTimes (schedule.atomAt index))
      (_allowed : ∀ index : Fin data.incidence.atomCount, count ≤ index.val →
        index.val < endCount → data.incidence.atomKind (schedule.atomAt index) = .C →
        valid (data.incidence.lineOfEdge (data.incidence.portEdge (presentations (schedule.atomAt index)).bottomFirst))
          (data.incidence.lineOfEdge (data.incidence.portEdge (presentations (schedule.atomAt index)).bottomSecond))),
      ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
        word.length ≤ remaining ∧
        definition73ActualCollisionWordChronologicalGate r.epsilon_pos word start stop
          (fun line => r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges
              r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) ∧
        (fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations endCount endBound line)) =
          definition73ActualCollisionWordBranch r.epsilon_pos word
            (fun line => r.absoluteClockEdgePhase
              (schedule.definition73ScheduledFrontierEdges
                r.moleculeWellFormed.linePathWellFormed presentations count hcount line)) ∧
        ∀ pair ∈ word, valid pair.1.1 pair.1.2 := by
  let hpath := r.moleculeWellFormed.linePathWellFormed
  let state (count : ℕ) (bounded : count ≤ data.incidence.atomCount) :
      Definition73LinePhaseConfiguration d data.incidence := fun line =>
    r.absoluteClockEdgePhase
      (schedule.definition73ScheduledFrontierEdges hpath presentations count bounded line)
  induction remaining with
  | zero =>
      intro count hcount finish start lower allowed
      have countEq : count = endCount := by omega
      subst count
      exact ⟨[], Nat.le_refl 0, trivial, rfl, by simp⟩
  | succ remaining ih =>
      intro count hcount finish start lower allowed
      have countBefore : count < endCount := by omega
      have nextBound : count + 1 ≤ data.incidence.atomCount := by omega
      have nextFinish : (count + 1) + remaining = endCount := by omega
      let index : Fin data.incidence.atomCount :=
        ⟨count, Nat.lt_of_lt_of_le countBefore endBound⟩
      let presentation := presentations (schedule.atomAt index)
      let first := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomFirst)
      let second := data.incidence.lineOfEdge (data.incidence.portEdge presentation.bottomSecond)
      let previous := state count hcount
      let next := state (count + 1) nextBound
      have different : first ≠ second := by
        let pair : data.incidence.BottomPortPair (schedule.atomAt index) :=
          ⟨presentation.bottomFirst, presentation.bottomSecond,
            presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
        exact pair.lineOfPortEdge_ne hpath
      have incoming : (previous first, previous second) =
          presentation.incomingPhasePair r.absoluteClockEdgePhase := by
        apply Prod.ext
        · exact congrArg r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
              presentation.bottomFirst presentation.bottomFirst_mem)
        · exact congrArg r.absoluteClockEdgePhase
            (schedule.definition73ScheduledFrontierEdges_bottomPort hpath presentations index
              presentation.bottomSecond presentation.bottomSecond_mem)
      have update : next = Function.update
          (Function.update previous first
            (presentation.outgoingPhasePair r.absoluteClockEdgePhase).1)
          second (presentation.outgoingPhasePair r.absoluteClockEdgePhase).2 := by
        change r.absoluteClockEdgePhase ∘
          (schedule.definition73ScheduledFrontierEdges hpath presentations (count + 1) nextBound) =
            Function.update
              (Function.update
                (r.absoluteClockEdgePhase ∘
                  schedule.definition73ScheduledFrontierEdges hpath presentations count hcount)
                first (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topFirst)))
              second (r.absoluteClockEdgePhase (data.incidence.portEdge presentation.topSecond))
        rw [schedule.definition73ScheduledFrontierEdges_succ,
          Function.comp_update, Function.comp_update]
      cases kind : data.incidence.atomKind (schedule.atomAt index) with
      | C =>
          have strict := r.absoluteClock_incomingTime_of_C presentation kind
          have contact := (r.absoluteClock_separationNorm_and_incomingCoefficient presentation).1
          have serial : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
              definition73SerialOutput .C epsilon
                (r.absoluteClockAtomTimes (schedule.atomAt index),
                  (previous first, previous second)) := by
            rw [incoming]
            simpa only [kind,
              RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
              RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
                r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
          rw [← incoming] at strict contact
          have selectedTime : definition73ActualCollisionContactTime epsilon
              (previous first, previous second) =
                r.absoluteClockAtomTimes (schedule.atomAt index) :=
            definition73ActualCollisionContactTime_eq_of_contact epsilon
              (previous first, previous second) strict contact
          have current : next =
              definition73ActualCollisionBranch r.epsilon_pos first second different previous := by
            change next = definition73ActualTwoLineCollisionMap epsilon first second previous
            unfold definition73ActualTwoLineCollisionMap
            rw [definition73ActualCollisionMap_eq_serialOutput epsilon
              (previous first, previous second) strict contact]
            rw [update, serial]
          have tailLower : ∀ later : Fin data.incidence.atomCount, count + 1 ≤ later.val →
              r.absoluteClockAtomTimes (schedule.atomAt index) ≤
                r.absoluteClockAtomTimes (schedule.atomAt later) := by
            intro later laterBound
            apply monotone
            change count ≤ later.val
            omega
          obtain ⟨word, lengthBound, gate, reader, wordValid⟩ :=
            ih (count + 1) nextBound nextFinish
              (r.absoluteClockAtomTimes (schedule.atomAt index)) tailLower
              (fun later after before kind => allowed later (by omega) before kind)
          change definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
            (r.absoluteClockAtomTimes (schedule.atomAt index)) stop next at gate
          change state endCount endBound =
            definition73ActualCollisionWordBranch r.epsilon_pos word next at reader
          let pair : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2} :=
            ⟨(first, second), different⟩
          refine ⟨pair :: word, Nat.succ_le_succ lengthBound, ?_, ?_, ?_⟩
          · change previous ∈
                (definition73ActualCollisionBranch r.epsilon_pos first second different).source ∧
              start ≤ definition73ActualCollisionContactTime epsilon (previous first, previous second) ∧
              definition73ActualCollisionContactTime epsilon (previous first, previous second) < stop ∧
              definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
                (definition73ActualCollisionContactTime epsilon (previous first, previous second))
                stop (definition73ActualCollisionBranch r.epsilon_pos first second different previous)
            rw [selectedTime]
            refine ⟨⟨r.absoluteClockAtomTimes (schedule.atomAt index), strict, contact⟩,
              lower index le_rfl, upper index countBefore, ?_⟩
            rw [← current]
            exact gate
          · change state endCount endBound =
              definition73ActualCollisionWordBranch r.epsilon_pos word
                (definition73ActualCollisionBranch r.epsilon_pos first second different previous)
            rw [← current]
            exact reader
          · intro current member
            rcases List.mem_cons.mp member with same | tail
            · subst current
              exact allowed index le_rfl countBefore kind
            · exact wordValid current tail
      | O =>
          have unchanged : presentation.outgoingPhasePair r.absoluteClockEdgePhase =
              presentation.incomingPhasePair r.absoluteClockEdgePhase := by
            simpa only [kind, definition73SerialOutput,
              RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
              RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using
              r.absoluteClockEdgePhase_topPair_eq_serialOutput presentation
          have same : next = previous := by
            rw [update, unchanged, ← incoming, Function.update_eq_self,
              Function.update_eq_self]
          have tailLower : ∀ later : Fin data.incidence.atomCount, count + 1 ≤ later.val →
              start ≤ r.absoluteClockAtomTimes (schedule.atomAt later) := by
            intro later laterBound
            exact lower later (Nat.le_trans (Nat.le_succ count) laterBound)
          obtain ⟨word, lengthBound, gate, reader, wordValid⟩ :=
            ih (count + 1) nextBound nextFinish start tailLower
              (fun later after before kind => allowed later (by omega) before kind)
          change definition73ActualCollisionWordChronologicalGate
            r.epsilon_pos word start stop next at gate
          change state endCount endBound =
            definition73ActualCollisionWordBranch r.epsilon_pos word next at reader
          rw [same] at gate reader
          exact ⟨word, Nat.le_trans lengthBound (Nat.le_succ remaining), gate, reader, wordValid⟩


private theorem actualWindowWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau)
    (start finish : ℝ≥0) (ordered : start ≤ finish)
    (finishBound : finish ≤ associatedTransportTime data tau)
    (valid : data.incidence.Line → data.incidence.Line → Prop)
    (allowed : ∀ atom, data.incidence.atomKind atom = .C →
      start ≤ r.events.eventTime atom → r.events.eventTime atom < finish →
      valid
        (data.incidence.lineOfEdge (data.incidence.portEdge
          (r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom).bottomFirst))
        (data.incidence.lineOfEdge (data.incidence.portEdge
          (r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom).bottomSecond))) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
        ((start : ℝ) + r.realClockOrigin) ((finish : ℝ) + r.realClockOrigin)
        (definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((start : ℝ) + r.realClockOrigin) (gamma start)) ∧
      definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((finish : ℝ) + r.realClockOrigin) (gamma finish) =
        definition73ActualCollisionWordBranch r.epsilon_pos word
          (definition73PhysicalLineClockMeasurableEquiv
            r.lineParticleEquiv ((start : ℝ) + r.realClockOrigin) (gamma start)) ∧
      ∀ pair ∈ word, valid pair.1.1 pair.1.2 := by
  let presentations := r.moleculeWellFormed.definition73AtomBranchPresentationFamily
  have order : ∀ parent child, data.incidence.Parent parent child →
      r.absoluteClockAtomTimes child < r.absoluteClockAtomTimes parent := by
    intro parent child relation
    exact r.absoluteClockAtomTimes_lt_of_parent relation
  obtain ⟨schedule, monotone, stopCount, stopBound, stopCut⟩ :=
    RawIncidence.exists_definition73ChronologicalStrictPastPrefix r.absoluteClockAtomTimes order
      ((finish : ℝ) + r.realClockOrigin)
  obtain ⟨startCount, startBound, startCutIndex⟩ :=
    RawIncidence.exists_definition73MonotoneRealStrictPastCut
      (fun index => r.absoluteClockAtomTimes (schedule.atomAt index)) monotone
      ((start : ℝ) + r.realClockOrigin)
  have startCut (atom : data.incidence.Atom) :
      (schedule.indexOf atom).val < startCount ↔
        r.absoluteClockAtomTimes atom < (start : ℝ) + r.realClockOrigin := by
    simpa only [schedule.atomAt_indexOf] using startCutIndex (schedule.indexOf atom)
  have counts : startCount ≤ stopCount := by
    by_contra notLe
    have less : stopCount < startCount := Nat.lt_of_not_ge notLe
    let index : Fin data.incidence.atomCount := ⟨stopCount, less.trans_le startBound⟩
    have before := (startCutIndex index).mp less
    have after := (stopCut (schedule.atomAt index)).mpr
      (before.trans_le (add_le_add (NNReal.coe_le_coe.mpr ordered) le_rfl))
    simp only [schedule.indexOf_atomAt] at after
    exact (Nat.lt_irrefl stopCount) after
  have lower : ∀ index : Fin data.incidence.atomCount, startCount ≤ index.val →
      (start : ℝ) + r.realClockOrigin ≤ r.absoluteClockAtomTimes (schedule.atomAt index) := by
    intro index after
    exact le_of_not_gt (fun before => (not_lt_of_ge after) ((startCutIndex index).mpr before))
  have upper : ∀ index : Fin data.incidence.atomCount, index.val < stopCount →
      r.absoluteClockAtomTimes (schedule.atomAt index) < (finish : ℝ) + r.realClockOrigin := by
    intro index before
    exact (stopCut (schedule.atomAt index)).mp
      (by simpa only [schedule.indexOf_atomAt] using before)
  have validRange : ∀ index : Fin data.incidence.atomCount, startCount ≤ index.val →
      index.val < stopCount → data.incidence.atomKind (schedule.atomAt index) = .C →
      valid (data.incidence.lineOfEdge (data.incidence.portEdge (presentations (schedule.atomAt index)).bottomFirst))
        (data.incidence.lineOfEdge (data.incidence.portEdge (presentations (schedule.atomAt index)).bottomSecond)) := by
    intro index after before kind
    apply allowed _ kind
    · exact NNReal.coe_le_coe.mp ((add_le_add_iff_right r.realClockOrigin).mp (lower index after))
    · exact NNReal.coe_lt_coe.mp ((add_lt_add_iff_right r.realClockOrigin).mp (upper index before))
  obtain ⟨word, length, gate, readback, wordValid⟩ :=
    scheduledWindowWord r schedule presentations valid monotone
      ((finish : ℝ) + r.realClockOrigin) stopCount stopBound upper (stopCount - startCount)
      startCount startBound (Nat.add_sub_of_le counts) ((start : ℝ) + r.realClockOrigin) lower validRange
  have chart (query : ℝ≥0) (queryBound : query ≤ associatedTransportTime data tau)
      (count : ℕ) (bounded : count ≤ data.incidence.atomCount)
      (cut : ∀ atom, (schedule.indexOf atom).val < count ↔
        r.absoluteClockAtomTimes atom < (query : ℝ) + r.realClockOrigin) :
      definition73PhysicalLineClockMeasurableEquiv r.lineParticleEquiv
          ((query : ℝ) + r.realClockOrigin) (gamma query) =
        fun line => r.absoluteClockEdgePhase
          (schedule.definition73ScheduledFrontierEdges
            r.moleculeWellFormed.linePathWellFormed presentations count bounded line) := by
    have localCut (atom : data.incidence.Atom) : (schedule.indexOf atom).val < count ↔
        (r.events.eventTime atom : ℝ) < (query : ℝ) := by
      rw [cut atom]
      exact add_lt_add_iff_right r.realClockOrigin
    funext line
    rw [definition73PhysicalLineClockMeasurableEquiv_apply,
      r.physicalQuery_eq_freeTransport_scheduledFrontier schedule presentations count bounded query
        ⟨zero_le, queryBound⟩ localCut line,
      ← Kinetic.freeTransport_add, neg_add_cancel, Kinetic.freeTransport_zero]
  rw [← chart start (ordered.trans finishBound) startCount startBound startCut] at gate readback
  rw [← chart finish finishBound stopCount stopBound stopCut] at readback
  exact ⟨word, length.trans ((Nat.sub_le stopCount startCount).trans stopBound), gate, readback, wordValid⟩

private theorem atomLayer_of_layerWindow
    {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : HardSphere.RawTrajectory d N}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (layer : AtomLayer data.layers.bounds) (atom : data.incidence.Atom)
    (after : (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1) ≤ r.events.eventTime atom)
    (before : r.events.eventTime atom <
      (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1)) :
    data.layers.atomLayer atom = layer := by
  rcases lt_trichotomy (data.layers.atomLayer atom).1 layer.1 with lower | same | upper
  · have strict := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau
        (r.absoluteClockEdgePhase, r.absoluteClockAtomTimes) domain atom).1.2
    change (r.events.eventTime atom : ℝ) + r.realClockOrigin - r.realClockOrigin < _ at strict
    simp only [add_sub_cancel_right] at strict
    have indices : (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 ≤
        layer.1 - data.layers.bounds.ellLo := by
      have := AtomLayer.lower_le (data.layers.atomLayer atom)
      omega
    have cap :
        (((data.layers.atomLayer atom).1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ) * (tau.1 : ℝ) ≤
        ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ) * (tau.1 : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast indices) (NNReal.coe_nonneg _)
    have earlier : r.events.eventTime atom <
        (((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1) := by
      exact_mod_cast strict.trans_le cap
    exact False.elim ((not_lt_of_ge after) earlier)
  · exact Subtype.ext same
  · have indices : layer.1 - data.layers.bounds.ellLo + 1 ≤
        (data.layers.atomLayer atom).1 - data.layers.bounds.ellLo := by
      have := AtomLayer.lower_le layer
      omega
    have beyond : (((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1) ≤
        r.events.eventTime atom :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast indices) zero_le).trans (r.layer_time atom).1
    exact False.elim ((not_lt_of_ge beyond) before)

/-- Each original physical layer has an ACTUAL chronological collision
subword reading its two real endpoint configurations. Every selected pair
belongs to that layer's full occurring-line carrier; no word or flow identity
is given as a premise, and the original clock origin remains explicit. -/
theorem actualReduction_layer_collisionWord
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {gamma : HardSphere.RawTrajectory d data.incidence.lineCount}
    (r : AssociatedTopologicalReduction data epsilon gamma tau.1)
    (domain : r.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (layer : AtomLayer data.layers.bounds) :
    let start : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo : ℕ) : ℝ≥0) * tau.1
    let finish : ℝ≥0 := ((layer.1 - data.layers.bounds.ellLo + 1 : ℕ) : ℝ≥0) * tau.1
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ data.incidence.atomCount ∧
      definition73ActualCollisionWordChronologicalGate r.epsilon_pos word
        ((start : ℝ) + r.realClockOrigin) ((finish : ℝ) + r.realClockOrigin)
        (definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((start : ℝ) + r.realClockOrigin) (gamma start)) ∧
      definition73PhysicalLineClockMeasurableEquiv
          r.lineParticleEquiv ((finish : ℝ) + r.realClockOrigin) (gamma finish) =
        definition73ActualCollisionWordBranch r.epsilon_pos word
          (definition73PhysicalLineClockMeasurableEquiv
            r.lineParticleEquiv ((start : ℝ) + r.realClockOrigin) (gamma start)) ∧
      ∀ pair ∈ word, pair.1.1 ∈ data.layers.linesOccurringAt layer ∧
        pair.1.2 ∈ data.layers.linesOccurringAt layer := by
  dsimp only
  refine actualWindowWord r _ _ ?_ ?_
    (fun first second => first ∈ data.layers.linesOccurringAt layer ∧
      second ∈ data.layers.linesOccurringAt layer) ?_
  · apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast Nat.le_succ (layer.1 - data.layers.bounds.ellLo)
  · apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast Nat.add_le_add_right
      (Nat.sub_le_sub_right (AtomLayer.le_upper layer) data.layers.bounds.ellLo) 1
  · intro atom _kind after before
    have current := atomLayer_of_layerWindow r domain layer atom after before
    let presentation := r.moleculeWellFormed.definition73AtomBranchPresentationFamily atom
    have occurs (port : data.incidence.Port) (member : port ∈ data.incidence.bottomPortsAt atom) :
        data.incidence.lineOfEdge (data.incidence.portEdge port) ∈ data.layers.linesOccurringAt layer := by
      have onLine : data.incidence.AtomOnLine atom
          (data.incidence.lineOfEdge (data.incidence.portEdge port)) :=
        ⟨port, ((data.incidence.mem_bottomPortsAt atom port).mp member).1, rfl⟩
      apply (data.layers.mem_linesOccurringAt layer _).mpr
      rw [← current]
      exact r.moleculeWellFormed.layerWellFormed.atomsWithinLifespans onLine
    exact ⟨occurs presentation.bottomFirst presentation.bottomFirst_mem,
      occurs presentation.bottomSecond presentation.bottomSecond_mem⟩

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
