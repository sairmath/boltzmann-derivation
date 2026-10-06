module

public import Boltzmann.Molecule.Definition73AlmostEverywhereRegularContactState
public import Boltzmann.Molecule.Definition73LiteralResidualInverseCoordinates

/-!
# Almost every bottom has no non-strict closure-zero residual state

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67; in particular the actual incoming geometry in (7.15).

The exceptional set is chosen in ORIGINAL bottom-phase volume BEFORE
quantifying over any output history. It is the finite conjunction of the
existing scheduled regular-prefix incoming-pair discriminant avoidance
sets. This argument never intersects exceptional sets indexed by states,
outputs or real contact times.

At an actual closure point of the strict stratum, continuity of every
literal shared-history incoming reader makes its incoming coefficient
nonpositive. Zero of the EXISTING literal residual gives the radius and
serial-output equations separately at every actual atom. Each atom is thus
regular or genuinely grazing, whether its kind is C or O. Schedule
induction proves the earlier prefix regular before applying its incoming
pair avoidance; a first grazing atom contradicts the same discriminant
null-set avoidance. The old O-only alternative is not imposed here.

The reconstructed all-edge state has exactly the supplied original bottom
tuple, as read by the actual history equivalence. Positive dimension and
epsilon are precisely the assumptions of the existing ordinary incoming
pair nullity theorem. Zero relative velocity is INCLUDED in that null set.
Empty atom/line carriers, all original real clocks and all C/O kinds remain.
No whole time domain, time order/injectivity, solution choice, state-dependent
AE premise, physical oracle or Remark 7.6 nullity conclusion is used. This
is a bottom-AE geometric theorem, not unrestricted paper Delta closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

private theorem ae_allKind_regular_of_regular_or_grazing
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom : M.Atom,
          let incoming := (presentations atom).incomingPhasePair state.1
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon ∨
            (‖incoming.1.1 - incoming.2.1 + state.2 atom •
                (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
              ⟪incoming.1.1 - incoming.2.1 + state.2 atom •
                  (incoming.1.2 - incoming.2.2),
                incoming.1.2 - incoming.2.2⟫_ℝ = 0)) →
        ∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  let bad : Set (PhasePoint d × PhasePoint d) :=
    {phases | ⟪phases.1.1 - phases.2.1, phases.1.2 - phases.2.2⟫_ℝ ^ 2 -
      (‖phases.1.1 - phases.2.1‖ ^ 2 - epsilon ^ 2) *
        ‖phases.1.2 - phases.2.2‖ ^ 2 = 0}
  have discriminantContinuous : Continuous (fun phases : PhasePoint d × PhasePoint d =>
      ⟪phases.1.1 - phases.2.1, phases.1.2 - phases.2.2⟫_ℝ ^ 2 -
        (‖phases.1.1 - phases.2.1‖ ^ 2 - epsilon ^ 2) *
          ‖phases.1.2 - phases.2.2‖ ^ 2) := by fun_prop
  have badMeasurable : MeasurableSet bad :=
    measurableSet_eq_fun discriminantContinuous.measurable measurable_const
  have badNull : (volume : Measure (PhasePoint d × PhasePoint d)) bad = 0 :=
    volume_definition73IncomingGrazingDiscriminant_zero hd hepsilon
  have eachIndex (index : Fin M.atomCount) :=
    schedule.ae_definition73IncomingPhasePair_notMem_of_regularPrefix_of_volume_null
      hpath presentations hd hepsilon index bad badMeasurable badNull
  have simultaneous := ae_all_iff.mpr eachIndex
  filter_upwards [simultaneous] with bottom avoids
  intro state boundary dichotomy
  have byIndex : ∀ count : ℕ, ∀ hcount : count < M.atomCount,
      state ∈ (presentations (schedule.atomAt ⟨count, hcount⟩)).definition73RegularContactStateSet
        epsilon := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, hcount⟩
      rcases dichotomy (schedule.atomAt index) with regular | grazing
      · exact regular
      · apply False.elim
        have earlierRegular : ∀ atom : M.Atom, (schedule.indexOf atom).val < index.val →
            state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
          intro atom before
          have earlier := ih (schedule.indexOf atom).val before (schedule.indexOf atom).isLt
          change state ∈ (presentations (schedule.atomAt (schedule.indexOf atom))).definition73RegularContactStateSet
            epsilon at earlier
          exact (congrArg (fun current : M.Atom =>
            state ∈ (presentations current).definition73RegularContactStateSet epsilon)
            (schedule.atomAt_indexOf atom)).mp earlier
        apply avoids index state boundary earlierRegular
        let incoming := (presentations (schedule.atomAt index)).incomingPhasePair state.1
        change ⟪incoming.1.1 - incoming.2.1, incoming.1.2 - incoming.2.2⟫_ℝ ^ 2 -
          (‖incoming.1.1 - incoming.2.1‖ ^ 2 - epsilon ^ 2) *
            ‖incoming.1.2 - incoming.2.2‖ ^ 2 = 0
        exact definition73AffineContactDiscriminant_eq_zero_of_grazing epsilon
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)
          (state.2 (schedule.atomAt index)) grazing.1 grazing.2
  intro atom
  have complete := byIndex (schedule.indexOf atom).val (schedule.indexOf atom).isLt
  change state ∈ (presentations (schedule.atomAt (schedule.indexOf atom))).definition73RegularContactStateSet
    epsilon at complete
  exact (congrArg (fun current : M.Atom =>
    state ∈ (presentations current).definition73RegularContactStateSet epsilon)
    (schedule.atomAt_indexOf atom)).mp complete

private theorem incomingCoefficient_nonpos_of_mem_closure
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (outputs : M.Atom → Definition73LocalPhaseTimeOutput d)
    (inClosure : outputs ∈ closure
      (definition73FixedBottomPrintedStrictStratum hpath presentations bottom))
    (atom : M.Atom) :
    let incoming := (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, outputs)).1
    ⟪incoming.1.2 - incoming.2.2,
      incoming.1.1 - incoming.2.1 + (outputs atom).2 •
        (incoming.1.2 - incoming.2.2)⟫_ℝ ≤ 0 := by
  let incoming := fun current : M.Atom → Definition73LocalPhaseTimeOutput d =>
    (presentations atom).incomingPhasePair
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (bottom, current)).1
  let coefficient := fun current : M.Atom → Definition73LocalPhaseTimeOutput d =>
    ⟪(incoming current).1.2 - (incoming current).2.2,
      (incoming current).1.1 - (incoming current).2.1 + (current atom).2 •
        ((incoming current).1.2 - (incoming current).2.2)⟫_ℝ
  have incomingContinuous : Continuous incoming :=
    (continuous_definition73HistoryIncoming (d := d) hpath presentations atom).comp
      (continuous_const.prodMk continuous_id)
  have timeContinuous : Continuous
      (fun current : M.Atom → Definition73LocalPhaseTimeOutput d => (current atom).2) :=
    (continuous_apply atom).snd
  have coefficientContinuous : Continuous coefficient :=
    (incomingContinuous.fst.snd.sub incomingContinuous.snd.snd).inner
      ((incomingContinuous.fst.fst.sub incomingContinuous.snd.fst).add
        (timeContinuous.smul (incomingContinuous.fst.snd.sub incomingContinuous.snd.snd)))
  have contains : definition73FixedBottomPrintedStrictStratum hpath presentations bottom ⊆
      {current | coefficient current ≤ 0} := by
    intro current strict
    change coefficient current ≤ 0
    exact (show coefficient current < 0 from strict atom).le
  exact (closure_minimal contains
    (isClosed_le coefficientContinuous continuous_const)) inClosure

/-- On ONE ordinary-bottom AE set, EVERY zero of the actual literal
residual in the closure of its strict stratum is already strict. The AE
exceptional set precedes all output histories and treats C/O grazing alike. -/
theorem ae_definition73LiteralResidual_zero_closure_strict
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ outputs ∈ closure (definition73FixedBottomPrintedStrictStratum hpath presentations bottom),
        definition73FixedBottomLiteralPrintedResidual
          hpath presentations epsilon bottom outputs = 0 →
        outputs ∈ definition73FixedBottomPrintedStrictStratum hpath presentations bottom := by
  filter_upwards [ae_allKind_regular_of_regular_or_grazing
    schedule hpath presentations hd hepsilon] with bottom regularOfDichotomy
  intro outputs inClosure residualZero
  let state := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
    (bottom, outputs)
  have coordinates : (definition73BottomEndPhaseRestriction state.1,
      fun atom => (presentations atom).kernelOutputCoordinates state) = (bottom, outputs) :=
    definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
      hpath presentations (bottom, outputs)
  have boundary : definition73BottomEndPhaseRestriction state.1 = bottom :=
    congrArg Prod.fst coordinates
  let translation := definition73PrintedHistoryRadiusResidualMeasurableEquiv
    (M := M) (d := d) epsilon
  have translatedTarget : translation
      (fun _ : M.Atom => ((0 : PhasePoint d × PhasePoint d), epsilon)) = 0 := by
    funext atom
    change ((0 : PhasePoint d × PhasePoint d), epsilon - epsilon) =
      (0 : Definition73LocalPhaseTimeOutput d)
    exact Prod.ext rfl (sub_self epsilon)
  have radiusResidual : definition73FixedBottomPrintedResidual
      hpath presentations epsilon bottom outputs =
        fun _ : M.Atom => ((0 : PhasePoint d × PhasePoint d), epsilon) := by
    apply translation.injective
    exact residualZero.trans translatedTarget.symm
  have allRegular : ∀ atom : M.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    apply regularOfDichotomy state boundary
    intro atom
    let incoming := (presentations atom).incomingPhasePair state.1
    have localResidual : definition73PrintedPhaseRadiusCoordinates (M.atomKind atom) epsilon
        incoming (outputs atom) = (0, epsilon) := congrFun radiusResidual atom
    have geometry := (definition73PrintedPhaseRadiusCoordinates_eq_zero_radius_iff
      (M.atomKind atom) epsilon incoming (outputs atom)).mp localResidual
    have localCoordinates := congrFun (congrArg Prod.snd coordinates) atom
    have phases : (presentations atom).outgoingPhasePair state.1 = (outputs atom).1 :=
      congrArg Prod.fst localCoordinates
    have time : state.2 atom = (outputs atom).2 := by
      have reader := congrArg
        (fun output : Definition73LocalPhaseTimeOutput d => output.2) localCoordinates
      exact reader
    have nonpos : ⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + (outputs atom).2 •
          (incoming.1.2 - incoming.2.2)⟫_ℝ ≤ 0 :=
      incomingCoefficient_nonpos_of_mem_closure hpath presentations bottom outputs inClosure atom
    by_cases strict : ⟪incoming.1.2 - incoming.2.2,
        incoming.1.1 - incoming.2.1 + (outputs atom).2 •
          (incoming.1.2 - incoming.2.2)⟫_ℝ < 0
    · left
      change (state.2 atom ∈ definition73IncomingTimes
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)) ∧
        ‖incoming.1.1 - incoming.2.1 + state.2 atom •
          (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        (presentations atom).outgoingPhasePair state.1 =
          definition73SerialOutput (M.atomKind atom) epsilon (state.2 atom, incoming)
      rw [time, phases]
      exact ⟨strict, geometry.2, geometry.1⟩
    · right
      change ‖incoming.1.1 - incoming.2.1 + state.2 atom •
          (incoming.1.2 - incoming.2.2)‖ = epsilon ∧
        ⟪incoming.1.1 - incoming.2.1 + state.2 atom •
          (incoming.1.2 - incoming.2.2), incoming.1.2 - incoming.2.2⟫_ℝ = 0
      rw [time]
      refine ⟨geometry.2, ?_⟩
      rw [real_inner_comm]
      exact le_antisymm nonpos (le_of_not_gt strict)
  exact ((definition73FixedBottomPrintedResidual_eq_zero_radius_iff_regularContact
    hpath presentations epsilon bottom outputs).mpr allRegular).1

end

end Boltzmann.Molecule
