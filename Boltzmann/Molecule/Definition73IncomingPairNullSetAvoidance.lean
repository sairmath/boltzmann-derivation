module

public import Boltzmann.Molecule.Definition73RegularPrefixAvoidsLiveNullSet
public import Boltzmann.Molecule.Definition73TwoLinePhaseCoordinates

/-!
# Genuine incoming-pair null sets are avoided by every regular prefix

Locked source: arXiv:2408.07818v3, Definitions 3.1(2) and 7.3,
Remark 7.4(1), and the local calculation (7.15), printed pages 26 and
64--67. The exact two-line/complement chart lifts an ordinary pair-phase
null set to ordinary ALL-line volume. The complementary volume remains
in the product, including when it is infinite; zero times infinity is zero.
The selected-pair marginal is not identified with ordinary pair volume.

The actual scheduled incoming pair is then identified with the same two
coordinates in the actual stopped live reader. Its owners are distinct by
the genuine bottom-port pair and line-path laws. The proved regular-prefix
null avoidance therefore applies to EVERY compatible original state at
almost every original bottom, in that quantifier order. No alignment,
state measurability, existential projection, physical reduction, future
regularity, time injectivity or governing dynamics is supplied.

This theorem explicitly requires the input pair set to be measurable and
ordinary-volume null. It proves no particular grazing set null by itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Pair-volume nullity lifts through the actual two-line chart while
retaining the full, possibly infinite, complementary reference volume. -/
theorem volume_definition73TwoLinePhasePreimage_eq_zero_of_volume_null
    (first second : M.Line) (different : first ≠ second)
    (nullSet : Set (PhasePoint d × PhasePoint d)) (hmeas : MeasurableSet nullSet)
    (hnull : (volume : Measure (PhasePoint d × PhasePoint d)) nullSet = 0) :
    (volume : Measure (Definition73LinePhaseConfiguration d M))
      {phases | (phases first, phases second) ∈ nullSet} = 0 := by
  let complement := {line : M.Line // ¬ (line = first ∨ line = second)} → PhasePoint d
  let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) first second different
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure complement) := by
    dsimp only [complement]
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have image := congrArg
    (fun measure : Measure ((PhasePoint d × PhasePoint d) × complement) ↦
      measure (nullSet ×ˢ Set.univ))
    (measurePreserving_definition73TwoLinePhaseMeasurableEquiv
      (d := d) first second different).map_eq
  rw [Measure.map_apply chart.measurable (hmeas.prod MeasurableSet.univ),
    Measure.prod_prod, hnull, zero_mul] at image
  have preimage : chart ⁻¹' (nullSet ×ˢ Set.univ) =
      {phases | (phases first, phases second) ∈ nullSet} := by
    ext phases
    change ((phases first, phases second) ∈ nullSet ∧
      (fun line : {line : M.Line // ¬ (line = first ∨ line = second)} ↦ phases line.1) ∈
        (Set.univ : Set complement)) ↔ (phases first, phases second) ∈ nullSet
    simp only [Set.mem_univ, and_true]
  rw [preimage] at image
  exact image

namespace RawIncidence.Definition73AtomLinearization

/-- At almost every original bottom, EVERY state regular before this
actual atom has its genuine ordered incoming pair outside the supplied
measurable pair-volume null set. The AE exceptional set precedes all states. -/
theorem ae_definition73IncomingPhasePair_notMem_of_regularPrefix_of_volume_null
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (index : Fin M.atomCount)
    (nullSet : Set (PhasePoint d × PhasePoint d)) (hmeas : MeasurableSet nullSet)
    (hnull : (volume : Measure (PhasePoint d × PhasePoint d)) nullSet = 0) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom : M.Atom, (schedule.indexOf atom).val < index.val →
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        (presentations (schedule.atomAt index)).incomingPhasePair state.1 ∉ nullSet := by
  let presentation := presentations (schedule.atomAt index)
  let pair : M.BottomPortPair (schedule.atomAt index) :=
    ⟨presentation.bottomFirst, presentation.bottomSecond,
      presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
  let first := M.lineOfEdge (M.portEdge presentation.bottomFirst)
  let second := M.lineOfEdge (M.portEdge presentation.bottomSecond)
  have different : first ≠ second := pair.lineOfPortEdge_ne hpath
  let liveNull : Set (Definition73LinePhaseConfiguration d M) :=
    {phases | (phases first, phases second) ∈ nullSet}
  have liveMeasurable : MeasurableSet liveNull := hmeas.preimage
    (show Measurable (fun phases : Definition73LinePhaseConfiguration d M ↦
      (phases first, phases second)) from by fun_prop)
  have liveZero : (volume : Measure (Definition73LinePhaseConfiguration d M)) liveNull = 0 :=
    volume_definition73TwoLinePhasePreimage_eq_zero_of_volume_null
      first second different nullSet hmeas hnull
  have avoid := schedule.ae_definition73GrowingLivePhaseReader_notMem_of_volume_null
    hpath presentations hd he index.val (Nat.le_of_lt index.isLt) liveNull liveMeasurable liveZero
  filter_upwards [avoid] with bottom avoids
  intro state boundary regular member
  apply avoids state boundary regular
  let history := definition73AtomOutputHistoryMeasurableEquiv hpath presentations state
  let prefixData := schedule.definition73GrowingHistoryPrefixProjection
    (Nat.le_of_lt index.isLt) history
  let live := schedule.definition73GrowingLivePhaseReader hpath presentations index.val
    (Nat.le_of_lt index.isLt) prefixData
  change (live first, live second) ∈ nullSet
  have livePair := schedule.definition73CausalHistoryIncomingPhasePair_eq_growingLive
    hpath presentations index prefixData
  change schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
      (schedule.definition73CausalHistoryPrefixProjection index history) =
    (live first, live second) at livePair
  have sourcePair : presentation.incomingPhasePair state.1 =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (schedule.definition73CausalHistoryPrefixProjection index history) := by
    simpa only [history, MeasurableEquiv.symm_apply_apply] using
      schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix hpath presentations index history
  rw [← sourcePair.trans livePair]
  exact member

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
