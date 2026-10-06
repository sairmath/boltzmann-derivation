module

public import Boltzmann.Molecule.Definition93OutgoingOMixedJointActualFreeSource
public import Boltzmann.Molecule.Definition93OutgoingOMixedSignedSource

/-!
# Explicit outgoing mixed kernel from the actual free source

Compose the actual free retained-bottom kernel with the original raw G
kernel at the SAME full free-state middle lift. This one s-finite kernel
is chosen before every test and has the entire original fixed/state joint
law. At EVERY fixed input it also equals the independently constructed
original raw-bottom/native-phase slice, without changing F.bottom0/G.top1.

The measure equality follows from the existing absolute-test identities
and actual cutoff readback, tested on measurable indicators. It does not
restrict any outer null set to a fiber or identify an arbitrary ancestor
with an independent tail law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OrientedTwoAtomCutCarriers OutgoingOMixedOriginalMiddleLift OutgoingOMixedBottomChart
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem measure_eq_of_absolute_tests
    {Y : Type*} [MeasurableSpace Y] (mu nu : Measure Y)
    (tests : ∀ Q : Y → ℝ, Measurable Q →
      (∫⁻ y, ENNReal.ofReal |Q y| ∂mu) = ∫⁻ y, ENNReal.ofReal |Q y| ∂nu) : mu = nu := by
  ext s hs
  let Q : Y → ℝ := s.indicator (fun _ => 1)
  have hQ : Measurable Q := measurable_const.indicator hs
  have indicator : (fun y => ENNReal.ofReal |Q y|) = s.indicator (fun _ => 1) := by
    funext y
    by_cases belongs : y ∈ s <;> simp [Q, belongs]
  have law := tests Q hQ
  rw [indicator, lintegral_indicator hs, lintegral_indicator hs] at law
  simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ] using law

/-- One explicit actual-free/raw-G kernel gives the original joint law,
the genuine iterated formula and the independent native slice at every input. -/
theorem q1217_actual_outgoing_mixed_native_joint_kernel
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
    (hO : data.incidence.atomKind G = .O) (epsilon : ℝ) :
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations : free.Definition73AtomBranchPresentationFamily := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let freeSchedule : free.Definition73AtomLinearization := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let one := actual_output_atomCount data wellFormed F G different exhaustive true
    let freeAtom : free.Atom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d data.incidence)
        (Definition73AllEdgeRealAssociatedVariables d data.incidence),
      IsSFiniteKernel K ∧
      (∀ fixed, K fixed =
        schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
          (volume : Measure (PhasePoint d)).map (fun second =>
            (originalBottomTripleChart data wellFormed F G different exhaustive presentations
              bond bondForm uniqueBond secondBond noEmpty d).symm
              ((fixedChart fixed).1, (second, (fixedChart fixed).2)))) ∧
      (∀ Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable Q → ∀ fixed,
          (∫⁻ state, Q state ∂K fixed) =
            ∫⁻ freeState, ∫⁻ state, Q state
              ∂(presentations G).definition73RawAtomStateKernel epsilon
                (originalMiddleLift data wellFormed F G different exhaustive presentations
                  bond bondForm uniqueBond secondBond noEmpty
                  (freePresentations freeAtom) (fixedChart fixed) freeState)
              ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
                (fun _ : FixedBottomEdge free => (fixedChart fixed).1)) ∧
      (∀ T : Definition73FixedPhaseConfiguration d data.incidence ×
          Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d data.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) := by
  intro free wholePresentations freePresentations freeSchedule one freeAtom fixedChart
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let FreeState := Definition73AllEdgeRealAssociatedVariables d free
  let State := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let freeKernel := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
  letI : IsSFiniteKernel freeKernel :=
    isSFiniteKernel_retainedFixedBottomKernel freeSchedule freePresentations epsilon
  let bottom := fun (fixed : Boundary) (_ : FixedBottomEdge free) => (fixedChart fixed).1
  have hbottom : Measurable bottom := by
    apply measurable_pi_lambda
    intro _
    exact fixedChart.measurable.fst
  let freeSource := freeKernel.comap bottom hbottom
  letI : IsSFiniteKernel freeSource := by dsimp only [freeSource]; infer_instance
  let lift := fun input : Boundary × FreeState =>
    originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty
      (N := free) (d := d) (freeAtom := freeAtom)
      (freePresentations freeAtom) (fixedChart input.1) input.2
  have hChartInput : Measurable (fun input : Boundary × FreeState =>
      (fixedChart input.1, input.2)) :=
    (fixedChart.measurable.comp measurable_fst).prodMk measurable_snd
  have hMiddle : Measurable (fun input : (PhasePoint d × PhasePoint d) × FreeState =>
      originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty
        (freePresentations freeAtom) input.1 input.2) :=
    measurable_originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty
      (N := free) (d := d) (freeAtom := freeAtom) (freePresentations freeAtom)
  have hlift : Measurable lift := by
    simpa only [lift, Function.comp_def] using hMiddle.comp hChartInput
  let rawG := (presentations G).definition73RawAtomStateKernel (d := d) epsilon
  letI : IsSFiniteKernel rawG := (presentations G).isSFiniteKernel_definition73RawAtomStateKernel epsilon
  let stateSource := rawG.comap lift hlift
  letI : IsSFiniteKernel stateSource := by dsimp only [stateSource]; infer_instance
  let K : Kernel Boundary State := (freeSource ⊗ₖ stateSource).map Prod.snd
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  have formula (Q : State → ℝ≥0∞) (hQ : Measurable Q) (fixed : Boundary) :
      (∫⁻ state, Q state ∂K fixed) = ∫⁻ freeState, ∫⁻ state, Q state
        ∂rawG (lift (fixed, freeState)) ∂freeSource fixed := by
    dsimp only [K]
    rw [Kernel.lintegral_map _ measurable_snd _ hQ]
    exact Kernel.lintegral_compProd freeSource stateSource fixed (hQ.comp measurable_snd)
  refine ⟨K, inferInstance, ?_, formula, ?_⟩
  · intro fixed
    apply measure_eq_of_absolute_tests
    intro Q hQ
    have original := OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon (fixedChart fixed) Q hQ
    have cutoff := OutgoingOMixedCutoffProfile.signedProfile_ae_eq_actualFree
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
      fixed_shape noEmpty schedule epsilon (fixedChart fixed) Q hQ
    exact ((original.2.2.trans (lintegral_congr_ae cutoff.2)).trans
      (formula _ hQ.abs.ennreal_ofReal fixed).symm).symm
  · intro T hT
    have joint := OutgoingOMixedJointActualFreeSource.lintegral_joint_allFixed_test_eq_actualFree_rawG
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO epsilon hT
    refine joint.trans ?_
    apply lintegral_congr
    intro fixed
    exact (formula (fun state => T (fixed, state))
      (hT.comp (measurable_const.prodMk measurable_id)) fixed).symm

end

end Boltzmann.HardSphere
