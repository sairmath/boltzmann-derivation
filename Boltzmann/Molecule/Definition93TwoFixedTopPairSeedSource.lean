module

public import Boltzmann.Molecule.Definition91ActualTwoFixedTopSource
public import Boltzmann.Molecule.Definition93ActualReverseLivePairIntegral
public import Boltzmann.Molecule.Definition73TerminalRawAppendReadback
public import Boltzmann.Molecule.Definition73SingleAtomRawStateExt
public import Boltzmann.Molecule.Definition91ActualFullOneAtomSource
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance

/-!
# The actual singleton fixed-top source in native pair/seed coordinates

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the local two-fixed-top source used inside (9.26).

The existing retained-top source, at EVERY supplied fixed-top tuple, is
its genuine C reverse-contact or O regular-contact pair law. The full raw
output is the existing bottom-pair-chart seed followed by the original
outgoing-pair/time update. The supplied top tuple is read through its
actual original lines; neither its coordinates nor the signed clock are
replaced. The decoder identity is pointwise for arbitrary pair draws,
not merely on contact support or almost everywhere.

The explicit bottom-shape premise is exactly the existing bottomPairChart
antecedent. In the oriented actual cut it is already derived from the
original no-empty geometry. Every bottom coordinate, including the empty
coordinate obligation in raw-state extensionality, is addressed by this
shape rather than silently discarded. The all-top-fixed premise also
excludes empty top ends. No full-incidence, atom-kind, positive-dimension,
positive-radius, normalization, source-law or alignment premise is added.
This is a local retained-TOP identity, not a mixed-fixed cutting theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoFixedTopPairSeedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration ActualTwoFixedTopSource ActualReverseLivePairIntegral
open BackwardPrefixBase BackwardPrefixSuccessor LiveLineJointReversal CollisionJointReversal
open TerminalFixedTopRawSurface TerminalRawAppendReadback SingleAtomRawStateExt
open ActualFullOneAtomSource
open scoped ENNReal

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem singleton_decoder_eq_pair_seed
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (top : Definition73LinePhaseConfiguration d M)
    (pair : PhasePoint d × PhasePoint d) (time : ℝ) :
    let index := Fin.cast one.symm (0 : Fin 1)
    let atom := schedule.atomAt index
    let owners := actualBottomOwnerPair schedule presentations index
    let outgoing := actualTopOutputPair schedule presentations index top
    terminalRawChart schedule hpath presentations index one.symm
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hpath
            (Function.update (Function.update top owners.1 pair.1) owners.2 pair.2),
            (outgoing, time))) =
      (presentations atom).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((bottomPairChart d hpath (presentations atom) bottom_shape).symm pair))
        (outgoing, time) := by
  let index := Fin.cast one.symm (0 : Fin 1)
  let atom := schedule.atomAt index
  let presentation := presentations atom
  let owners := actualBottomOwnerPair schedule presentations index
  let outgoing := actualTopOutputPair schedule presentations index top
  let bottom := Function.update (Function.update top owners.1 pair.1) owners.2 pair.2
  let state := terminalRawChart schedule hpath presentations index one.symm
    (definition73GrowingHistoryAppend 0 (backwardZeroHistory hpath bottom, (outgoing, time)))
  let seed := definition73BottomSeed
    ((bottomPairChart d hpath presentation bottom_shape).symm pair)
  let target := presentation.updateAllEdgePhaseTimeState seed (outgoing, time)
  have inputRead := terminalRawChart_append_incoming schedule hpath presentations index
    one.symm (backwardZeroHistory hpath bottom) (outgoing, time)
  change presentation.incomingPhasePair state.1 =
    (schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath bottom) owners.1,
      schedule.definition73GrowingLivePhaseReader hpath presentations 0 (by omega)
        (backwardZeroHistory hpath bottom) owners.2) at inputRead
  rw [actualZeroLive_backwardZeroHistory] at inputRead
  have incoming : presentation.incomingPhasePair state.1 = pair :=
    inputRead.trans (update_pair owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule hpath presentations index) top pair)
  have outputRead : (presentation.outgoingPhasePair state.1, state.2 atom) =
      (outgoing, time) :=
    terminalRawChart_append_output schedule hpath presentations index one.symm
      (backwardZeroHistory hpath bottom) (outgoing, time)
  have targetIncoming : presentation.incomingPhasePair target.1 = pair := by
    calc
      _ = presentation.incomingPhasePair seed.1 := by
        apply Prod.ext
        · exact presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath seed.1 outgoing
            (presentation.bottomEdgeAtSlot 0) ((bottom_shape _).mpr (Or.inl rfl))
        · exact presentation.updateOutgoingAllEdgePhase_apply_bottomEnd hpath seed.1 outgoing
            (presentation.bottomEdgeAtSlot 1) ((bottom_shape _).mpr (Or.inr rfl))
      _ = _ := bottomPairChart_symm_incoming d hpath presentation bottom_shape pair
  have inputEquality : presentation.incomingPhasePair state.1 =
      presentation.incomingPhasePair target.1 := incoming.trans targetIncoming.symm
  have onlyAtom (other : M.Atom) : other = atom := by
    apply schedule.indexOf_injective
    change schedule.indexOf other = schedule.indexOf (schedule.atomAt index)
    rw [schedule.indexOf_atomAt]
    apply Fin.ext
    have bound := (schedule.indexOf other).isLt
    change (schedule.indexOf other).val = 0
    omega
  change state = target
  apply rawState_eq_of_singleAtom hpath presentations atom onlyAtom state target inputEquality
  · exact (congrArg Prod.fst outputRead).trans
      (presentation.updateAllEdgePhaseTimeState_outgoingPhasePair hpath seed (outgoing, time)).symm
  · exact (congrArg Prod.snd outputRead).trans
      (presentation.updateAllEdgePhaseTimeState_time_self seed (outgoing, time)).symm
  · intro edge _empty
    rcases (bottom_shape edge.val).mp edge.property with first | second
    · rw [first]
      exact congrArg Prod.fst inputEquality
    · rw [second]
      exact congrArg Prod.snd inputEquality

/-- Native pair/seed formula for the actual one-atom retained-top source
at every supplied fixed tuple, retaining the SAME arbitrary measurable Q.
Both kinds, arbitrary real epsilon, all dimensions and signed clocks are
allowed. Neither the pair kernel nor its complete raw decoder is assumed. -/
theorem lintegral_retainedFixedTopKernel_eq_pair_seed
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (epsilon : ℝ) (fixed : FixedTopPhase d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let index := Fin.cast one.symm (0 : Fin 1)
    let atom := schedule.atomAt index
    let top := originalTopFromFixed hpath allTopFixed fixed
    let outgoing := actualTopOutputPair schedule presentations index top
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
      ∫⁻ output, Q ((presentations atom).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((bottomPairChart d hpath (presentations atom) bottom_shape).symm output.2))
        (outgoing, output.1)) ∂backward (M.atomKind atom) outgoing := by
  let index := Fin.cast one.symm (0 : Fin 1)
  let atom := schedule.atomAt index
  let top := originalTopFromFixed hpath allTopFixed fixed
  let outgoing := actualTopOutputPair schedule presentations index top
  let owners := actualBottomOwnerPair schedule presentations index
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let decoder := fun step : ℝ × Definition73LinePhaseConfiguration d M =>
    terminalRawChart schedule hpath presentations index one.symm
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath step.2, (outgoing, step.1)))
  have decoderMeasurable : Measurable decoder :=
    (terminalRawChart schedule hpath presentations index one.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
        (((measurable_backwardZeroHistory (d := d) hpath).comp measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst)))
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule hpath presentations epsilon fixed) =
    ∫⁻ output, Q ((presentations atom).updateAllEdgePhaseTimeState
      (definition73BottomSeed
        ((bottomPairChart d hpath (presentations atom) bottom_shape).symm output.2))
      (outgoing, output.1)) ∂backward (M.atomKind atom) outgoing
  calc
    _ = ∫⁻ step, Q (decoder step)
        ∂actualReverseLiveKernel schedule hpath presentations index epsilon top :=
      lintegral_retainedFixedTopKernel_eq_local schedule hpath presentations one
        allTopFixed epsilon fixed hQ
    _ = ∫⁻ output, Q (decoder (output.1,
          Function.update (Function.update top owners.1 output.2.1) owners.2 output.2.2))
        ∂backward (M.atomKind atom) outgoing :=
      lintegral_actualReverseLiveKernel_pair schedule hpath presentations index epsilon top
        (hQ.comp decoderMeasurable)
    _ = _ := by
      apply lintegral_congr
      intro output
      exact congrArg Q (singleton_decoder_eq_pair_seed schedule hpath presentations one
        bottom_shape top output.2 output.1)

end

end Boltzmann.Molecule.TwoFixedTopPairSeedSource
