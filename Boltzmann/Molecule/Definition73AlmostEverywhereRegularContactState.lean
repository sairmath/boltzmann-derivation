module

public import Boltzmann.Molecule.Definition73IncomingGrazingNullity
public import Boltzmann.Molecule.Definition73IncomingPairNullSetAvoidance

/-!
# Almost every original bottom admits only regular-or-grazing states that are regular

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8,
Definition 7.3 and Proposition 7.5, printed pages 27--28 and 64--67.
The ordinary incoming grazing discriminant is a CLOSED volume-null set.
The actual regular-prefix incoming reader avoids it at almost every
original bottom. A single finite conjunction over the actual schedule
indices is taken BEFORE considering any original all-edge/time state.

Induction on that genuine schedule proves regularity at every atom of
every compatible state satisfying the original regular-or-O-grazing
dichotomy. Earlier atoms are proved regular before the next incoming
null-set avoidance theorem is applied. A grazing alternative contradicts
the discriminant avoidance at its own literal real atom time.

No state-dependent exceptional set, measurable existential projection,
uncountable intersection over states or time-indexed null-set union is
used. All original bottom ends, shared phases and complete real times
remain. Empty atom and line carriers are included. No whole domain D,
time injectivity or ordering, physical reduction or history oracle is
assumed. The supplied state dichotomy is pointwise geometry, not a
regularity or kernel-mass premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- A single ordinary-bottom AE set controls EVERY original state whose
atoms are regular or actual O-type grazing contacts at their own times.
Regularity of each earlier prefix is derived by schedule induction. -/
theorem ae_all_regularContactState_of_regular_or_grazing
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ bottom : Definition73BottomEndPhaseConfiguration d M ∂volume,
      ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = bottom →
        (∀ atom : M.Atom,
          let incoming := (presentations atom).incomingPhasePair state.1
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon ∨
            (M.atomKind atom = .O ∧
              ‖incoming.1.1 - incoming.2.1 + state.2 atom •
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
  have discriminantContinuous : Continuous (fun phases : PhasePoint d × PhasePoint d ↦
      ⟪phases.1.1 - phases.2.1, phases.1.2 - phases.2.2⟫_ℝ ^ 2 -
        (‖phases.1.1 - phases.2.1‖ ^ 2 - epsilon ^ 2) *
          ‖phases.1.2 - phases.2.2‖ ^ 2) := by fun_prop
  have badMeasurable : MeasurableSet bad :=
    measurableSet_eq_fun discriminantContinuous.measurable measurable_const
  have badNull : (volume : Measure (PhasePoint d × PhasePoint d)) bad = 0 :=
    volume_definition73IncomingGrazingDiscriminant_zero hd he
  have eachIndex (index : Fin M.atomCount) :=
    schedule.ae_definition73IncomingPhasePair_notMem_of_regularPrefix_of_volume_null
      hpath presentations hd he index bad badMeasurable badNull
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
          exact (congrArg (fun current : M.Atom ↦
            state ∈ (presentations current).definition73RegularContactStateSet epsilon)
            (schedule.atomAt_indexOf atom)).mp earlier
        apply avoids index state boundary earlierRegular
        let incoming := (presentations (schedule.atomAt index)).incomingPhasePair state.1
        change ⟪incoming.1.1 - incoming.2.1, incoming.1.2 - incoming.2.2⟫_ℝ ^ 2 -
          (‖incoming.1.1 - incoming.2.1‖ ^ 2 - epsilon ^ 2) *
            ‖incoming.1.2 - incoming.2.2‖ ^ 2 = 0
        exact definition73AffineContactDiscriminant_eq_zero_of_grazing epsilon
          (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2)
          (state.2 (schedule.atomAt index)) grazing.2.1 grazing.2.2
  intro atom
  have complete := byIndex (schedule.indexOf atom).val (schedule.indexOf atom).isLt
  change state ∈ (presentations (schedule.atomAt (schedule.indexOf atom))).definition73RegularContactStateSet
    epsilon at complete
  exact (congrArg (fun current : M.Atom ↦
    state ∈ (presentations current).definition73RegularContactStateSet epsilon)
    (schedule.atomAt_indexOf atom)).mp complete

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
