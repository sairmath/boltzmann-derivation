module

public import Boltzmann.Molecule.Definition93OutgoingOMixedJointActualFreeSource
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# The native original mixed-fixed weighted marginal and its density

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The arbitrary original joint-test law identifies the actual original
weighted ALL-fixed marginal, without replacing the original G.top1 flag.
Its density is the SAME original Q integrated against the actual free-F
source and original raw-G kernel at the literal middle lift. Measurability
is proved from the actual kernels and jointly measurable lift. The native
fixed volume is sigma-finite; the target need not be finite or sigma-finite.
The RN conclusion is only native-volume AE, not an every-physical-fiber
law, unrestricted Delta, or a transfer of ambient essential bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedBoundaryDensity

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OrientedTwoAtomCutCarriers OutgoingOMixedOriginalMiddleLift
open OutgoingOMixedJointActualFreeSource
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The actual original weighted marginal has a measurable actual-free/raw-G
density and its native-volume RN derivative equals that density AE. -/
theorem measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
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
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let one := actual_output_atomCount data wellFormed F G different exhaustive true
    let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
    let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
      ∫⁻ freeState, ∫⁻ originalState, Q originalState
        ∂(presentations G).definition73RawAtomStateKernel epsilon
          (originalMiddleLift data wellFormed F G different exhaustive presentations
            bond bondForm uniqueBond secondBond noEmpty
            (freePresentations freeAtom) (fixedChart fixed) freeState)
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
          (fun _ : FixedBottomEdge free => (fixedChart fixed).1)
    let marginal :=
      ((schedule.definition73ScheduledRegularJointMeasure presentations epsilon).withDensity Q).map
        (fun state => definition73RestrictFixedPhase d data.incidence state.1)
    Measurable density ∧
      marginal = (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)).withDensity
        density ∧
      marginal.rnDeriv volume =ᵐ[volume] density := by
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let fixedChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let lift := fun input : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d free =>
    originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty
      (freePresentations freeAtom) (fixedChart input.1) input.2
  have hChartInput : Measurable (fun input :
      Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d free =>
      (fixedChart input.1, input.2)) :=
    (fixedChart.measurable.comp measurable_fst).prodMk measurable_snd
  have hMiddle : Measurable (fun input : (PhasePoint d × PhasePoint d) ×
      Definition73AllEdgeRealAssociatedVariables d free =>
      originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty
        (freePresentations freeAtom) input.1 input.2) :=
    measurable_originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty (freePresentations freeAtom)
  have hlift := hMiddle.comp hChartInput
  change Measurable lift at hlift
  let inner := fun input : Definition73FixedPhaseConfiguration d data.incidence ×
      Definition73AllEdgeRealAssociatedVariables d free =>
    ∫⁻ original, Q original ∂(presentations G).definition73RawAtomStateKernel epsilon (lift input)
  have hRaw : Measurable (fun middle : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      ∫⁻ original, Q original ∂(presentations G).definition73RawAtomStateKernel epsilon middle) :=
    hQ.lintegral_kernel
  have hInner := hRaw.comp hlift
  change Measurable inner at hInner
  let freeKernel := retainedFixedBottomKernel (d := d) freeSchedule freePresentations epsilon
  letI : IsSFiniteKernel freeKernel :=
    isSFiniteKernel_retainedFixedBottomKernel freeSchedule freePresentations epsilon
  let bottom := fun (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (_ : FixedBottomEdge free) => (fixedChart fixed).1
  have hBottom : Measurable bottom := by
    apply measurable_pi_lambda
    intro _edge
    exact fixedChart.measurable.fst
  let conditionalFree := freeKernel.comap bottom hBottom
  letI : IsSFiniteKernel conditionalFree := by
    dsimp only [conditionalFree]
    infer_instance
  let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState, inner (fixed, freeState)
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
        (fun _ : FixedBottomEdge free => (fixedChart fixed).1)
  have hDensity := hInner.lintegral_kernel_prod_right' (κ := conditionalFree)
  change Measurable density at hDensity
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have hReader : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  change Measurable density ∧ (source.withDensity Q).map reader = volume.withDensity density ∧
    ((source.withDensity Q).map reader).rnDeriv volume =ᵐ[volume] density
  have marginalLaw : (source.withDensity Q).map reader = volume.withDensity density := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hReader hs, withDensity_apply _ (hs.preimage hReader),
      withDensity_apply _ hs]
    let weight := s.indicator (fun _ => (1 : ℝ≥0∞))
    have hWeight : Measurable weight := measurable_const.indicator hs
    have hTest : Measurable (fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        weight input.1 * Q input.2) :=
      (hWeight.comp measurable_fst).mul (hQ.comp measurable_snd)
    have test := lintegral_joint_allFixed_test_eq_actualFree_rawG data wellFormed
      F G different exhaustive presentations slot bond bondForm uniqueBond firstBond secondBond
      fixed_shape noEmpty schedule hO epsilon hTest
    change (∫⁻ state, weight (reader state) * Q state ∂source) =
      ∫⁻ fixed, ∫⁻ freeState, ∫⁻ original, weight fixed * Q original
        ∂(presentations G).definition73RawAtomStateKernel epsilon (lift (fixed, freeState))
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon
          (fun _ : FixedBottomEdge free => (fixedChart fixed).1) ∂volume at test
    calc
      (∫⁻ state in reader ⁻¹' s, Q state ∂source) =
          ∫⁻ state, weight (reader state) * Q state ∂source := by
        rw [← lintegral_indicator (hs.preimage hReader)]
        apply lintegral_congr
        intro state
        by_cases belongs : reader state ∈ s <;> simp [weight, belongs]
      _ = _ := test
      _ = ∫⁻ fixed in s, density fixed ∂volume := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro fixed
        by_cases belongs : fixed ∈ s
        · simp only [weight, Set.indicator_of_mem belongs, one_mul]
          rfl
        · simp only [weight, Set.indicator_of_notMem belongs, zero_mul, lintegral_zero]
  exact ⟨hDensity, marginalLaw, by
    rw [marginalLaw]
    exact Measure.rnDeriv_withDensity volume hDensity⟩

end

end Boltzmann.Molecule.OutgoingOMixedBoundaryDensity
