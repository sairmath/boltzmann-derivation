module

public import Boltzmann.Molecule.Definition93OutgoingOMixedJointBoundary

/-!
# Native original ALL-fixed disintegration in the outgoing mixed-fixed O case

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The proved joint-test formula uses original bottom phases z1,(z2,z7).
Their ordinary product measure is regrouped as (z1,z7),z2, and the existing
scalar-one original fixedPairChart identifies the outer pair with the
ORIGINAL ALL-fixed tuple. The original fixed labels remain F.bottom0 and
G.top1; no fixed flag is moved to G.bottom1.

The resulting inner formula retains a native free bottom phase, both
actual forward contact kernels, the SAME arbitrary boundary/state test,
and the original double-update state with both signed clocks. Required
joint measurability is derived from those actual s-finite kernels and
measurable state updates. No profile-measurability, source-law, finite-mass,
integrability or positive-radius premise is supplied. This is a genuine
joint-test identity, not an asserted pointwise physical conditional law
or an unrestricted Delta identification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedNativeFixedDisintegration

open Classical MeasureTheory ProbabilityTheory
open OutgoingOMixedBottomChart OrientedOriginalFixedPairVolume OutgoingOMixedJointBoundary
open scoped ENNReal ProbabilityTheory

noncomputable section

private def regroup {A : Type*} [MeasurableSpace A] :
    (A × (A × A)) ≃ᵐ ((A × A) × A) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) MeasurableEquiv.prodComm).trans
    MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_regroup {A : Type*} [MeasurableSpace A]
    (mu : Measure A) [SigmaFinite mu] :
    MeasurePreserving (regroup : (A × (A × A)) ≃ᵐ ((A × A) × A))
      (mu.prod (mu.prod mu)) ((mu.prod mu).prod mu) := by
  have swap : MeasurePreserving (MeasurableEquiv.prodComm : A × A ≃ᵐ A × A)
      (mu.prod mu) (mu.prod mu) := Measure.measurePreserving_swap
  have associate : MeasurePreserving
      ((MeasurableEquiv.prodAssoc : (A × A) × A ≃ᵐ A × (A × A)).symm)
      (mu.prod (mu.prod mu)) ((mu.prod mu).prod mu) :=
    (measurePreserving_prodAssoc mu mu mu).symm MeasurableEquiv.prodAssoc
  exact associate.comp ((MeasurePreserving.id mu).prod swap)

/-- Arbitrary original ALL-fixed/state tests disintegrate over native
original ALL-fixed volume, one free phase and the two actual forward
contacts, without changing the mixed fixed designation or the raw state. -/
theorem lintegral_joint_allFixed_test_eq_native_fixed_two_forward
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
    let seed := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
      fun free : PhasePoint d => definition73BottomSeed
        (bottomChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2)))
    (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
      ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d,
          ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
            ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
              T (fixed, (presentations G).updateAllEdgePhaseTimeState
                ((presentations F).updateAllEdgePhaseTimeState (seed fixed free) outputF) outputG)
              ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
                (epsilon, (definition73PhasePairAtSlot outputF.1 slot, (fixedChart fixed).2))
            ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
              (epsilon, ((fixedChart fixed).1, free))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
  let bottomChart := originalBottomTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let seed := fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) =>
    definition73BottomSeed (bottomChart.symm phases)
  let profile : PhasePoint d × (PhasePoint d × PhasePoint d) → ℝ≥0∞ := fun phases =>
    ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
      ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
        T (fixedChart.symm (phases.1, phases.2.2),
          (presentations G).updateAllEdgePhaseTimeState
            ((presentations F).updateAllEdgePhaseTimeState (seed phases) outputF) outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot outputF.1 slot, phases.2.2))
      ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
        (epsilon, (phases.1, phases.2.1))
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hprofile : Measurable profile := by
    let inputF : PhasePoint d × (PhasePoint d × PhasePoint d) →
        ℝ × (PhasePoint d × PhasePoint d) :=
      fun phases => (epsilon, (phases.1, phases.2.1))
    have hinputF : Measurable inputF := by fun_prop
    let inputG : (PhasePoint d × (PhasePoint d × PhasePoint d)) ×
        Definition73LocalPhaseTimeOutput d → ℝ × (PhasePoint d × PhasePoint d) :=
      fun pair => (epsilon, (definition73PhasePairAtSlot pair.2.1 slot, pair.1.2.2))
    have hinputG : Measurable inputG := by
      dsimp [inputG]
      unfold definition73PhasePairAtSlot
      split_ifs <;> fun_prop
    let kernelF := (definition73PhaseTimeRegularContactKernel d
      (data.incidence.atomKind F)).comap inputF hinputF
    let kernelG := (definition73PhaseTimeRegularContactKernel d
      (data.incidence.atomKind G)).comap inputG hinputG
    letI := isSFiniteKernel_definition73PhaseTimeRegularContactKernel d
      (data.incidence.atomKind F)
    letI := isSFiniteKernel_definition73PhaseTimeRegularContactKernel d
      (data.incidence.atomKind G)
    letI : IsSFiniteKernel kernelF := by dsimp [kernelF]; infer_instance
    letI : IsSFiniteKernel kernelG := by dsimp [kernelG]; infer_instance
    have hseed : Measurable seed :=
      measurable_definition73BottomSeed.comp bottomChart.symm.measurable
    let middle : (PhasePoint d × (PhasePoint d × PhasePoint d)) ×
        Definition73LocalPhaseTimeOutput d →
        Definition73AllEdgeRealAssociatedVariables d data.incidence :=
      fun pair => (presentations F).updateAllEdgePhaseTimeState (seed pair.1) pair.2
    have hmiddle : Measurable middle :=
      (presentations F).measurable_updateAllEdgePhaseTimeState.comp
        ((hseed.comp measurable_fst).prodMk measurable_snd)
    have hboundary : Measurable (fun pair :
        ((PhasePoint d × (PhasePoint d × PhasePoint d)) ×
          Definition73LocalPhaseTimeOutput d) × Definition73LocalPhaseTimeOutput d =>
        fixedChart.symm (pair.1.1.1, pair.1.1.2.2)) :=
      fixedChart.symm.measurable.comp (by fun_prop)
    have hfinal : Measurable (fun pair :
        ((PhasePoint d × (PhasePoint d × PhasePoint d)) ×
          Definition73LocalPhaseTimeOutput d) × Definition73LocalPhaseTimeOutput d =>
        (presentations G).updateAllEdgePhaseTimeState (middle pair.1) pair.2) :=
      (presentations G).measurable_updateAllEdgePhaseTimeState.comp
        ((hmiddle.comp measurable_fst).prodMk measurable_snd)
    have hinner : Measurable (fun pair :
        (PhasePoint d × (PhasePoint d × PhasePoint d)) × Definition73LocalPhaseTimeOutput d =>
        ∫⁻ outputG, T (fixedChart.symm (pair.1.1, pair.1.2.2),
          (presentations G).updateAllEdgePhaseTimeState (middle pair) outputG)
          ∂kernelG pair) :=
      (hT.comp (hboundary.prodMk hfinal)).lintegral_kernel_prod_right' (κ := kernelG)
    exact hinner.lintegral_kernel_prod_right' (κ := kernelF)
  have source := lintegral_joint_allFixed_test_eq_three_bottom_two_forward
    data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
    firstBond secondBond fixed_shape noEmpty schedule hO epsilon hT
  calc
    _ = ∫⁻ phases, profile phases
        ∂(volume : Measure (PhasePoint d)).prod
          ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := source
    _ = ∫⁻ pair : (PhasePoint d × PhasePoint d) × PhasePoint d,
        profile (regroup.symm pair)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))).prod
          (volume : Measure (PhasePoint d)) :=
      MeasurePreserving.lintegral_map_equiv profile regroup.symm
        ((measurePreserving_regroup (volume : Measure (PhasePoint d))).symm regroup)
    _ = ∫⁻ boundary : PhasePoint d × PhasePoint d,
        ∫⁻ free : PhasePoint d, profile (boundary.1, (free, boundary.2))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)) :=
      lintegral_prod _ (hprofile.comp regroup.symm.measurable).aemeasurable
    _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        ∫⁻ free : PhasePoint d,
          profile ((fixedChart fixed).1, (free, (fixedChart fixed).2))
          ∂(volume : Measure (PhasePoint d))
        ∂(volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) :=
      MeasurePreserving.lintegral_map_equiv
        (fun boundary : PhasePoint d × PhasePoint d =>
          ∫⁻ free : PhasePoint d, profile (boundary.1, (free, boundary.2))
            ∂(volume : Measure (PhasePoint d))) fixedChart
        (measurePreserving_fixedPairChart data wellFormed F G presentations 1 fixed_shape d)
    _ = _ := by
      apply lintegral_congr
      intro fixed
      apply lintegral_congr
      intro free
      dsimp only [profile]
      rw [fixedChart.symm_apply_apply]

end

end Boltzmann.Molecule.OutgoingOMixedNativeFixedDisintegration
