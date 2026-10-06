module

public import Boltzmann.Molecule.Definition73ReverseLiveContactSupport
public import Boltzmann.Molecule.Definition73GrowingHistoryTruncation
public import Boltzmann.Molecule.Definition73RegularJointBackwardAssembly

/-!
# Every backward growing history satisfies all visited original contacts

The contact set uses the existing literal truncation and causal incoming
reader at each actual schedule index, together with that index's stored
ordered output and real time. No future completion is chosen in its
definition. It is measurable, and literal append preserves every earlier
contact while adding exactly the original next contact conjunction.

The constructed backward successor draws its entire previous history at
the actual recovered previous live state. Every-input previous live
readback identifies its causal incoming pair with the actual reverse
step's recovered ordered owners. C604 then supplies that same step's
strict/radial/serial contact, with the same signed clock. Finite recursion
proves the contact set for EVERY supplied top configuration, including the
zero-count case, arbitrary dimension, and fibers of zero or infinite mass.

The terminal pure coordinate bridge recovers the existing ORIGINAL
RegularContactStateSet at every actual atom through the two existing
inverse history charts. No native-volume almost-everywhere theorem is
restricted to a fixed fiber; no new kernel or support assumption is used.
Mixed fixed-bottom/top conditioning, unrestricted Delta and the complete
fixed-end/star operator of Proposition 8.14 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.BackwardPrefixContactSupport

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixSuccessor BackwardPrefixReadback BackwardPrefixJoint
open ReverseLiveContactSupport RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

local notation "Lines" => Definition73LinePhaseConfiguration d M

/-- The original strict/radial/serial contact at EVERY actually visited
schedule index, read from literal earlier truncations and stored outputs.
The prefix retains all original bottom phases and every previous time. -/
def prefixContactSet
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    Set (Definition73GrowingHistoryPrefix d M count) :=
  {history | ∀ visited : Fin count,
    let index : Fin M.atomCount :=
      ⟨visited.val, Nat.lt_of_lt_of_le visited.isLt hcount⟩
    let incoming := schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection visited.val
        (definition73GrowingHistoryTruncation (Nat.le_of_lt visited.isLt) history))
    let output := history.2 visited
    output.2 ∈ definition73IncomingTimes
        (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
      ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        output.1 = definition73SerialOutput (M.atomKind (schedule.atomAt index)) epsilon
          (output.2, incoming)}

/-- The finite conjunction is measurable through the actual causal
incoming, stored pair/time, and literal truncation readers. -/
theorem measurableSet_prefixContactSet
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    MeasurableSet (prefixContactSet (d := d) schedule hpath presentations epsilon count hcount) := by
  unfold prefixContactSet
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro visited
  let index : Fin M.atomCount := ⟨visited.val, Nat.lt_of_lt_of_le visited.isLt hcount⟩
  let incoming : Definition73GrowingHistoryPrefix d M count → PhasePoint d × PhasePoint d :=
    fun history => schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection visited.val
        (definition73GrowingHistoryTruncation (Nat.le_of_lt visited.isLt) history))
  have hincoming : Measurable incoming :=
    (schedule.measurable_definition73CausalHistoryIncomingPhasePair
      (d := d) hpath presentations index).comp
      ((measurable_definition73GrowingHistoryPhaseProjection visited.val).comp
        (measurable_definition73GrowingHistoryTruncation (Nat.le_of_lt visited.isLt)))
  have houtput : Measurable
      (fun history : Definition73GrowingHistoryPrefix d M count => history.2 visited) :=
    (measurable_pi_apply visited).comp measurable_snd
  have hposition := hincoming.fst.fst.sub hincoming.snd.fst
  have hvelocity := hincoming.fst.snd.sub hincoming.snd.snd
  have hseparation := hposition.add (houtput.snd.smul hvelocity)
  have hcoefficient : Measurable (fun history : Definition73GrowingHistoryPrefix d M count =>
      ⟪(incoming history).1.2 - (incoming history).2.2,
        (incoming history).1.1 - (incoming history).2.1 + (history.2 visited).2 •
          ((incoming history).1.2 - (incoming history).2.2)⟫_ℝ) :=
    hvelocity.inner hseparation
  have hserial := (continuous_definition73SerialOutput
    (M.atomKind (schedule.atomAt index)) epsilon).measurable.comp
      (houtput.snd.prodMk hincoming)
  exact (measurableSet_lt hcoefficient measurable_const).inter
    ((measurableSet_eq_fun hseparation.norm measurable_const).inter
      (measurableSet_eq_fun houtput.fst hserial))

/-- Literal append leaves every earlier contact unchanged and adds exactly
the actual next contact, with its original incoming reader, output and time. -/
theorem prefixContactSet_append_iff
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (index : Fin M.atomCount)
    (history : Definition73GrowingHistoryPrefix d M index.val)
    (output : Definition73LocalPhaseTimeOutput d) :
    definition73GrowingHistoryAppend index.val (history, output) ∈
        prefixContactSet schedule hpath presentations epsilon (index.val + 1)
          (Nat.succ_le_of_lt index.isLt) ↔
      history ∈ prefixContactSet schedule hpath presentations epsilon index.val
          (Nat.le_of_lt index.isLt) ∧
        (let incoming := schedule.definition73CausalHistoryIncomingPhasePair
          hpath presentations index (definition73GrowingHistoryPhaseProjection index.val history);
          output.2 ∈ definition73IncomingTimes
              (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2) ∧
            ‖incoming.1.1 - incoming.2.1 + output.2 • (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
              output.1 = definition73SerialOutput (M.atomKind (schedule.atomAt index)) epsilon
                (output.2, incoming)) := by
  simp only [prefixContactSet, Set.mem_ofPred_eq]
  constructor
  · intro hcontact
    refine ⟨?_, ?_⟩
    · intro earlier
      have h := hcontact earlier.castSucc
      simp only [Fin.val_castSucc,
        definition73GrowingHistoryTruncation_append (Nat.le_of_lt earlier.isLt)] at h
      simpa only [definition73GrowingHistoryAppend, Fin.snoc_castSucc] using h
    · have h := hcontact (Fin.last index.val)
      simp only [Fin.val_last,
        definition73GrowingHistoryTruncation_append (Nat.le_refl index.val),
        definition73GrowingHistoryTruncation_self, id_eq] at h
      simpa only [definition73GrowingHistoryAppend, Fin.snoc_last] using h
  · rintro ⟨hpast, hlast⟩ visited
    refine Fin.lastCases ?_ (fun earlier => ?_) visited
    · simp only [Fin.val_last,
        definition73GrowingHistoryTruncation_append (Nat.le_refl index.val),
        definition73GrowingHistoryTruncation_self, id_eq]
      simpa only [definition73GrowingHistoryAppend, Fin.snoc_last] using hlast
    · simp only [Fin.val_castSucc,
        definition73GrowingHistoryTruncation_append (Nat.le_of_lt earlier.isLt)]
      simpa only [definition73GrowingHistoryAppend, Fin.snoc_castSucc] using hpast earlier

/-- The actual successor propagates true visited contact support when its
actual previous fibers have contact and literal live readback at every
input. These are induction hypotheses, not assumptions of the final kernel. -/
theorem backwardPrefixSuccessor_ae_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (epsilon : ℝ) (hC : M.atomKind (schedule.atomAt index) = .C → 0 < epsilon)
    (previous : Kernel Lines (Definition73GrowingHistoryPrefix d M index.val))
    [IsSFiniteKernel previous]
    (previousContact : ∀ past : Lines, ∀ᵐ history ∂previous past,
      history ∈ prefixContactSet schedule hpath presentations epsilon index.val
        (Nat.le_of_lt index.isLt))
    (previousReadback : ∀ past : Lines, ∀ᵐ history ∂previous past,
      schedule.definition73GrowingLivePhaseReader hpath presentations index.val
        (Nat.le_of_lt index.isLt) history = past)
    (top : Lines) :
    ∀ᵐ history ∂backwardPrefixSuccessor schedule hpath presentations index epsilon previous top,
      history ∈ prefixContactSet schedule hpath presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt) := by
  letI := isSFiniteKernel_actualReverseLiveKernel (d := d)
    schedule hpath presentations index epsilon
  letI := isSFiniteKernel_predecessorHistoryKernel index previous
  have hsupport := measurableSet_prefixContactSet (d := d)
    schedule hpath presentations epsilon (index.val + 1) (Nat.succ_le_of_lt index.isLt)
  have hreader : Measurable (fun pair : (ℝ × Lines) ×
      Definition73GrowingHistoryPrefix d M index.val =>
        appendFromBackwardStep schedule presentations index (top, pair)) :=
    (measurable_appendFromBackwardStep schedule presentations index).comp measurable_prodMk_left
  rw [backwardPrefixSuccessor_apply]
  apply (ae_map_iff hreader.aemeasurable hsupport).mpr
  apply Kernel.ae_compProd_of_ae_ae (hsupport.preimage hreader)
  filter_upwards [ae_actualReverseLiveKernel_forward_support
    schedule hpath presentations index epsilon hC top] with step hstep
  change ∀ᵐ history ∂previous step.2,
    appendFromBackwardStep schedule presentations index (top, (step, history)) ∈
      prefixContactSet schedule hpath presentations epsilon (index.val + 1)
        (Nat.succ_le_of_lt index.isLt)
  filter_upwards [previousContact step.2, previousReadback step.2]
    with history hcontact hhistory
  change definition73GrowingHistoryAppend index.val
      (history, (actualTopOutputPair schedule presentations index top, step.1)) ∈ _
  apply (prefixContactSet_append_iff schedule hpath presentations epsilon index history _).mpr
  refine ⟨hcontact, ?_⟩
  have hinput : schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection index.val history) =
      actualTopOutputPair schedule presentations index step.2 := by
    rw [schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive
      hpath presentations index history, hhistory]
    rfl
  rw [hinput]
  exact hstep

/-- EVERY supplied top fiber of the actual finite backward recursion
satisfies every original visited atom contact. The empty prefix is included;
no positivity of dimension or native-volume exceptional set is required. -/
theorem backwardPrefixKernel_ae_contact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (count : ℕ) (hcount : count ≤ M.atomCount) (top : Lines) :
    ∀ᵐ history ∂backwardPrefixKernel schedule hpath presentations epsilon count hcount top,
      history ∈ prefixContactSet schedule hpath presentations epsilon count hcount := by
  revert hcount top
  induction count with
  | zero =>
    intro hcount top
    apply Filter.Eventually.of_forall
    intro history visited
    exact Fin.elim0 visited
  | succ count ih =>
    intro hcount top
    have hprevious : count ≤ M.atomCount := Nat.le_trans (Nat.le_succ count) hcount
    letI := isSFiniteKernel_backwardPrefixKernel (d := d)
      schedule hpath presentations epsilon count hprevious
    rw [backwardPrefixKernel_succ]
    exact backwardPrefixSuccessor_ae_contact schedule hpath presentations
      ⟨count, Nat.lt_of_lt_of_le (Nat.lt_succ_self count) hcount⟩ epsilon (fun _ => he) _
      (fun past => ih hprevious past)
      (fun past => backwardPrefixKernel_ae_live_readback
        schedule hpath presentations epsilon count hprevious past) top

/-- Pure coordinate equivalence: a projected full history has all visited
causal contacts exactly when its original decoded raw state has the existing
contact predicate at those same original scheduled atoms. No kernel or
contact premise is used to identify the carriers/readers. -/
theorem prefixProjection_mem_prefixContactSet_iff
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (count : ℕ) (hcount : count ≤ M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    schedule.definition73GrowingHistoryPrefixProjection hcount history ∈
        prefixContactSet schedule hpath presentations epsilon count hcount ↔
      ∀ visited : Fin count,
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history ∈
          (presentations (schedule.atomAt
            ⟨visited.val, Nat.lt_of_lt_of_le visited.isLt hcount⟩)).definition73RegularContactStateSet
            epsilon := by
  simp only [prefixContactSet, Set.mem_ofPred_eq]
  apply forall_congr'
  intro visited
  let index : Fin M.atomCount := ⟨visited.val, Nat.lt_of_lt_of_le visited.isLt hcount⟩
  let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history
  have hinput : schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (definition73GrowingHistoryPhaseProjection visited.val
        (definition73GrowingHistoryTruncation (Nat.le_of_lt visited.isLt)
          (schedule.definition73GrowingHistoryPrefixProjection hcount history))) =
      (presentations (schedule.atomAt index)).incomingPhasePair state.1 := by
    rw [definition73GrowingHistoryTruncation_prefixProjection]
    exact (schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
      hpath presentations index history).symm
  have houtput : (schedule.definition73GrowingHistoryPrefixProjection hcount history).2 visited =
      (presentations (schedule.atomAt index)).kernelOutputCoordinates state := by
    exact (congrFun (congrArg Prod.snd
      (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates hpath presentations history))
        (schedule.atomAt index)).symm
  rw [hinput, houtput]
  rfl

/-- At the terminal count the exact two inverse history charts recover
EVERY original atom's existing raw regular-contact predicate. This is a
pointwise implication for the complete history, including empty carriers. -/
theorem terminalState_mem_regularContactStateSet_of_prefixContact
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (history : Definition73GrowingHistoryPrefix d M M.atomCount)
    (hcontact : history ∈ prefixContactSet schedule hpath presentations epsilon
      M.atomCount le_rfl) :
    ∀ atom : M.Atom,
      terminalStateMeasurableEquiv schedule hpath presentations history ∈
        (presentations atom).definition73RegularContactStateSet epsilon := by
  let full := schedule.definition73GrowingHistoryTerminalMeasurableEquiv.symm history
  have hprojection : schedule.definition73GrowingHistoryPrefixProjection le_rfl full = history :=
    schedule.definition73GrowingHistoryTerminalMeasurableEquiv.apply_symm_apply history
  have hp : schedule.definition73GrowingHistoryPrefixProjection le_rfl full ∈
      prefixContactSet schedule hpath presentations epsilon M.atomCount le_rfl := by
    rw [hprojection]
    exact hcontact
  have hfull := (prefixProjection_mem_prefixContactSet_iff schedule hpath presentations
    epsilon M.atomCount le_rfl full).mp hp
  intro atom
  have hatom := hfull (schedule.indexOf atom)
  change (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm full ∈
    (presentations (schedule.atomAt (schedule.indexOf atom))).definition73RegularContactStateSet
      epsilon at hatom
  rw [schedule.atomAt_indexOf] at hatom
  exact hatom

end

end Boltzmann.Molecule.BackwardPrefixContactSupport
