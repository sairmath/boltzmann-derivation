module

public import Boltzmann.Molecule.Definition93OutgoingOMixedBottomChart
public import Boltzmann.Molecule.Definition73ScheduledOriginalOSerialReadback
public import Boltzmann.Molecule.Definition93OutgoingTwoAtomForwardSource

/-!
# Original mixed-fixed O boundary with both native forward contacts

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original bond is F.top(slot) = G.bottom0, G is O, and the ORIGINAL
fixed ends remain F.bottom0 and G.top1. On the actual original joint
source only, G.top1 equals G.bottom1. The exact three-bottom chart then
exposes native phases z1, z2, z7, and the two actual forward kernels retain
the SAME complete original state after both updates, including both signed
clocks. The boundary passed to an arbitrary joint test is the existing
original fixedPairChart inverse at (z1,z7), not a retagged bottom boundary.

The test may depend jointly on every original fixed coordinate and the
whole original raw state. No factorization, finite mass, integrability,
positive radius, contact-support or source-law premise is assumed. This
is a joint-measure formula, not an every-mixed-fixed-fiber assertion or an
unrestricted Delta/physical identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedJointBoundary

open Classical MeasureTheory ProbabilityTheory
open OutgoingOMixedBottomChart OrientedOriginalFixedPairVolume
open OutgoingTwoAtomForwardSource ScheduledOriginalOSerialReadback
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The SAME arbitrary original ALL-fixed/state test, under the actual
original joint source, is three native bottom phases and the two actual
dependent forward contacts. The original mixed fixed flags are unchanged. -/
theorem lintegral_joint_allFixed_test_eq_three_bottom_two_forward
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (epsilon : ℝ)
    {T : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hT : Measurable T) :
    let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    let seed := fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
      definition73BottomSeed (bottomChart.symm phases)
    (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
          ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
            T (fixedChart.symm (phases.1, phases.2.2),
              (presentations G).updateAllEdgePhaseTimeState
                ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF) outputG)
            ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
              (epsilon, (definition73PhasePairAtSlot outputF.1 slot, phases.2.2))
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
            (epsilon, (phases.1, phases.2.1))
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) := by
  let hp := wellFormed.linePathWellFormed
  let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let first : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 0,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩
  let second : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩
  let last : data.incidence.BottomEnd :=
    ⟨(presentations G).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩
  let seed := fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
    definition73BottomSeed (bottomChart.symm phases)
  let test : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
    fun state => T (fixedChart.symm (state.1 first.val, state.1 last.val), state)
  have htest : Measurable test :=
    hT.comp ((fixedChart.symm.measurable.comp
      (((measurable_pi_apply first.val).comp measurable_fst).prodMk
        ((measurable_pi_apply last.val).comp measurable_fst))).prodMk measurable_id)
  have fixedReader (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      definition73RestrictFixedPhase d data.incidence state.1 =
        fixedChart.symm (state.1 ((presentations F).bottomEdgeAtSlot 0),
          state.1 ((presentations G).topEdgeAtSlot 1)) := by
    apply fixedChart.injective
    rw [fixedChart.apply_symm_apply]
    exact fixedPairChart_restrict data wellFormed F G presentations 1 fixed_shape d state.1
  have nativeVolume : MeasurePreserving bottomChart
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      ((volume : Measure (PhasePoint d)).prod
        ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) := by
    convert measurePreserving_originalBottomTripleChart data wellFormed F G different
      exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d using 1 <;> congr 2
    exact Subsingleton.elim _ _
  have reads (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      ((bottomChart.symm phases) first,
        ((bottomChart.symm phases) second, (bottomChart.symm phases) last)) = phases :=
    originalBottomTripleChart_symm_apply data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d phases
  have seedFirst (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      (seed phases).1 first.val = phases.1 := by
    exact (definition73BottomSeed_bottom (bottomChart.symm phases) first).trans
      (congrArg Prod.fst (reads phases))
  have seedSecond (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      (seed phases).1 second.val = phases.2.1 := by
    exact (definition73BottomSeed_bottom (bottomChart.symm phases) second).trans
      (congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) => triple.2.1)
        (reads phases))
  have seedLast (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      (seed phases).1 last.val = phases.2.2 := by
    exact (definition73BottomSeed_bottom (bottomChart.symm phases) last).trans
      (congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) => triple.2.2)
        (reads phases))
  have incomingF (phases : PhasePoint d × (PhasePoint d × PhasePoint d)) :
      (presentations F).incomingPhasePair (seed phases).1 = (phases.1, phases.2.1) := by
    exact Prod.ext (seedFirst phases) (seedSecond phases)
  have incomingG (phases : PhasePoint d × (PhasePoint d × PhasePoint d))
      (outputF : Definition73LocalPhaseTimeOutput d) :
      (presentations G).incomingPhasePair
        ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF).1 =
          (definition73PhasePairAtSlot outputF.1 slot, phases.2.2) := by
    apply Prod.ext
    · change ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF).1
        ((presentations G).bottomEdgeAtSlot 0) = _
      rw [secondBond, ← firstBond]
      exact (presentations F).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
        hp (seed phases) outputF slot
    · change (presentations F).updateOutgoingAllEdgePhase (seed phases).1 outputF.1
        last.val = phases.2.2
      rw [(presentations F).updateOutgoingAllEdgePhase_apply_bottomEnd hp
        (seed phases).1 outputF.1 last.val last.property]
      exact seedLast phases
  change (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
    ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
      ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
          T (fixedChart.symm (phases.1, phases.2.2),
            (presentations G).updateAllEdgePhaseTimeState
              ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF) outputG)
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
            (epsilon, (definition73PhasePairAtSlot outputF.1 slot, phases.2.2))
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (phases.1, phases.2.1))
      ∂((volume : Measure (PhasePoint d)).prod
        ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))))
  calc
    _ = ∫⁻ state, test state
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
      apply lintegral_congr_ae
      filter_upwards [ae_top_phase_eq_bottom_of_O schedule hp presentations epsilon G hO]
        with state serial
      change T (definition73RestrictFixedPhase d data.incidence state.1, state) =
        T (fixedChart.symm (state.1 first.val, state.1 last.val), state)
      rw [fixedReader state, serial 1]
    _ = ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
        ∫⁻ state, test state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
        ∂volume :=
      schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon htest
    _ = ∫⁻ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
        ∫⁻ state, T (fixedChart.symm (bottom first, bottom last), state)
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
        ∂volume := by
      apply lintegral_congr
      intro bottom
      apply lintegral_congr_ae
      filter_upwards [schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
        hp presentations epsilon bottom] with state readback
      have firstRead : state.1 first.val = bottom first := congrFun readback first
      have lastRead : state.1 last.val = bottom last := congrFun readback last
      change T (fixedChart.symm (state.1 first.val, state.1 last.val), state) = _
      rw [firstRead, lastRead]
    _ = ∫⁻ phases : PhasePoint d × (PhasePoint d × PhasePoint d),
        ∫⁻ state, T (fixedChart.symm
          ((bottomChart.symm phases) first, (bottomChart.symm phases) last), state)
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
            (bottomChart.symm phases)
        ∂((volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))) :=
      MeasurePreserving.lintegral_map_equiv
        (fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
          ∫⁻ state, T (fixedChart.symm (bottom first, bottom last), state)
            ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom)
        bottomChart.symm (nativeVolume.symm bottomChart)
    _ = _ := by
      apply lintegral_congr
      intro phases
      have boundaryRead :
          ((bottomChart.symm phases) first, (bottomChart.symm phases) last) =
            (phases.1, phases.2.2) :=
        congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) =>
          (triple.1, triple.2.2)) (reads phases)
      rw [boundaryRead]
      have hsection : Measurable
          (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
            T (fixedChart.symm (phases.1, phases.2.2), state)) :=
        hT.comp (measurable_const.prodMk measurable_id)
      have expanded := lintegral_rawBottomBoundaryKernel_two_forward hp schedule F G
        different exhaustive presentations slot (firstBond.trans secondBond.symm) epsilon
        (bottomChart.symm phases) hsection
      calc
        _ = ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
            ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
              T (fixedChart.symm (phases.1, phases.2.2),
                (presentations G).updateAllEdgePhaseTimeState
                  ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF) outputG)
              ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
                (epsilon, (presentations G).incomingPhasePair
                  ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF).1)
            ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
              (epsilon, (presentations F).incomingPhasePair (seed phases).1) := expanded
        _ = _ := by
          rw [incomingF phases]
          apply lintegral_congr
          intro outputF
          rw [incomingG phases outputF]

end

end Boltzmann.Molecule.OutgoingOMixedJointBoundary
