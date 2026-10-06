module

public import Boltzmann.Molecule.Definition93OutgoingOMixedActualFreeSource
public import Boltzmann.Molecule.Definition93OutgoingOMixedCutoffProfile
public import Boltzmann.Molecule.Definition93OutgoingTwoAtomForwardSource
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Signed transport for the literal mixed-boundary native slice

Locked arXiv:2408.07818v3, Definition 7.3
and Proposition 9.3(1), printed pages 64--65 and 78--79.

The original slice is constructed independently: the native free second
bottom phase is inserted into the original three-bottom chart, and the
original scheduled raw-bottom kernel follows. Its equality with the actual
free-F source followed by the original raw G kernel is proved from the
two-forward formulas. It is not defined by the target free source.

The exact zero-or-unit-Dirac original G law prevents hidden signed
cancellation. Original Q is integrable on this slice if and only if the
mixed equality-cutoff profile is integrable on the actual free source.
Both the signed integral and the possibly infinite lower absolute integral
are transported exactly. Outer integrability is not asserted without this
equivalent condition, and no global native-fixed-volume L1 is assumed.

The phase pair, original fixed flags F.bottom0/G.top1, all original raw
coordinates and signed clocks are retained. These literal slice identities
allow either G kind; their original mixed-fixed joint interpretation uses
the separately proved G=O joint law. No every-physical-fiber or unrestricted
Delta identity, source-law premise, positivity or analytic gain is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedSignedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OrientedTwoAtomCutCarriers OutgoingOMixedOriginalMiddleLift
open OutgoingOMixedActualFreeSource OutgoingOMixedCutoffProfile OutgoingTwoAtomForwardSource
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem rawAtom_comap_integrable_iff_and_integral_eq
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {α : Type*} [MeasurableSpace α] (mu : Measure α)
    (lift : α → Definition73AllEdgeRealAssociatedVariables d M)
    (hlift : Measurable lift) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q) :
    let kernel := (presentation.definition73RawAtomStateKernel epsilon).comap lift hlift
    (Integrable Q (kernel ∘ₘ mu) ↔ Integrable (fun x => ∫ y, Q y ∂kernel x) mu) ∧
      (∫ y, Q y ∂(kernel ∘ₘ mu)) = ∫ x, ∫ y, Q y ∂kernel x ∂mu := by
  let kernel := (presentation.definition73RawAtomStateKernel epsilon).comap lift hlift
  have fiber (x : α) : Integrable Q (kernel x) ∧
      (∫ y, |Q y| ∂kernel x) = |∫ y, Q y ∂kernel x| :=
    OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      presentation epsilon (lift x) Q hQ
  have profileMeasurable : StronglyMeasurable (fun x => ∫ y, Q y ∂kernel x) :=
    hQ.stronglyMeasurable.integral_kernel
  have absoluteProfile : (fun x => ∫ y, ‖Q y‖ ∂kernel x) =
      (fun x => ‖∫ y, Q y ∂kernel x‖) := by
    funext x
    simpa only [Real.norm_eq_abs] using (fiber x).2
  have criterion := Measure.integrable_comp_iff
    (κ := kernel) (μ := mu) hQ.aestronglyMeasurable
  rw [absoluteProfile, integrable_norm_iff profileMeasurable.aestronglyMeasurable]
    at criterion
  have fibers : ∀ᵐ x ∂mu, Integrable Q (kernel x) :=
    Filter.Eventually.of_forall (fun x => (fiber x).1)
  have equivalence : Integrable Q (kernel ∘ₘ mu) ↔
      Integrable (fun x => ∫ y, Q y ∂kernel x) mu :=
    criterion.trans (and_iff_right fibers)
  refine ⟨equivalence, ?_⟩
  by_cases integrable : Integrable Q (kernel ∘ₘ mu)
  · rw [Measure.comp_eq_comp_const_apply] at integrable ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp integrable
  · rw [integral_undef integrable, integral_undef (mt equivalence.mpr integrable)]

set_option maxHeartbeats 1600000 in
/-- Genuine L1 equivalence, signed equality and exact lower absolute
equality between the original native phase-pair slice and the actual free
cutoff profile. The no-cancellation step uses the actual raw G law. -/
theorem integrable_iff_and_integral_eq_actualFree_profile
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
    (epsilon : ℝ) (boundary : PhasePoint d × PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) :
    let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
    let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
    let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map bottom
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let one := actual_output_atomCount data wellFormed F G different exhaustive true
    let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon
      (fun _ : FixedBottomEdge free => boundary.1)
    let profile := signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty
      (freePresentations freeAtom) boundary epsilon Q
    (Integrable Q originalSlice ↔ Integrable profile mu) ∧
      (∫ originalState, Q originalState ∂originalSlice) = ∫ freeState, profile freeState ∂mu ∧
      (∫⁻ originalState, ENNReal.ofReal |Q originalState| ∂originalSlice) =
        ∫⁻ freeState, ENNReal.ofReal |profile freeState| ∂mu := by
  let hp := wellFormed.linePathWellFormed
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
  let seed := fun second : PhasePoint d => definition73BottomSeed (bottom second)
  let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
    (volume : Measure (PhasePoint d)).map bottom
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    hp wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let freePresentation := freePresentations freeAtom
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon
    (fun _ : FixedBottomEdge free => boundary.1)
  let profile := signedProfile data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q
  let lift := originalMiddleLift data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
  have hlift : Measurable lift :=
    (measurable_originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation).comp
      (measurable_const.prodMk measurable_id)
  let kernel := ((presentations G).definition73RawAtomStateKernel epsilon).comap lift hlift
  have hbottom : Measurable bottom := chart.symm.measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  let firstEdge : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 0,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inl rfl)⟩
  let secondEdge : data.incidence.BottomEnd :=
    ⟨(presentations F).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inl rfl))⟩
  let lastEdge : data.incidence.BottomEnd :=
    ⟨(presentations G).bottomEdgeAtSlot 1,
      (bottom_end_iff data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))⟩
  have incomingF (second : PhasePoint d) :
      (presentations F).incomingPhasePair (seed second).1 = (boundary.1, second) := by
    have read := originalBottomTripleChart_symm_apply data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d (boundary.1, (second, boundary.2))
    apply Prod.ext
    · exact (definition73BottomSeed_bottom (bottom second) firstEdge).trans
        (congrArg (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) => phases.1) read)
    · exact (definition73BottomSeed_bottom (bottom second) secondEdge).trans
        (congrArg (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) => phases.2.1) read)
  have seedLast (second : PhasePoint d) :
      (seed second).1 ((presentations G).bottomEdgeAtSlot 1) = boundary.2 :=
    (definition73BottomSeed_bottom (bottom second) lastEdge).trans
      (congrArg (fun phases : PhasePoint d × (PhasePoint d × PhasePoint d) => phases.2.2)
        (originalBottomTripleChart_symm_apply data wellFormed F G different exhaustive
          presentations bond bondForm uniqueBond secondBond noEmpty d
          (boundary.1, (second, boundary.2))))
  have incomingG (second : PhasePoint d) (outputF : Definition73LocalPhaseTimeOutput d) :
      (presentations G).incomingPhasePair
        ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1 =
          (definition73PhasePairAtSlot outputF.1 slot, boundary.2) := by
    apply Prod.ext
    · change ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1
        ((presentations G).bottomEdgeAtSlot 0) = _
      rw [secondBond, ← firstBond]
      exact (presentations F).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
        hp (seed second) outputF slot
    · exact ((presentations F).updateOutgoingAllEdgePhase_apply_bottomEnd hp
        (seed second).1 outputF.1 lastEdge.val lastEdge.property).trans (seedLast second)
  have sourceEq : originalSlice = kernel ∘ₘ mu := by
    refine Measure.ext_of_lintegral _ fun T hT => ?_
    have rawTest : Measurable (fun suppliedBottom :
        Definition73BottomEndPhaseConfiguration d data.incidence =>
        ∫⁻ state, T state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon suppliedBottom) :=
      hT.lintegral_kernel
    have native : (∫⁻ state, T state ∂originalSlice) =
        ∫⁻ second : PhasePoint d, ∫⁻ state, T state
          ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon (bottom second)
          ∂volume := by
      change (∫⁻ state, T state
        ∂(schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
          (volume : Measure (PhasePoint d)).map bottom)) = _
      rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ hT, Kernel.const_apply]
      exact lintegral_map rawTest hbottom
    have forward : (∫⁻ state, T state ∂originalSlice) =
        ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
          ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
            T ((presentations G).updateAllEdgePhaseTimeState
              ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
            ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
              (epsilon, (definition73PhasePairAtSlot outputF.1 slot, boundary.2))
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
            (epsilon, (boundary.1, second)) ∂volume := by
      refine native.trans ?_
      apply lintegral_congr
      intro second
      rw [lintegral_rawBottomBoundaryKernel_two_forward hp schedule F G different exhaustive
        presentations slot (firstBond.trans secondBond.symm) epsilon (bottom second) hT]
      change (∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
          T ((presentations G).updateAllEdgePhaseTimeState
            ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
            (epsilon, (presentations G).incomingPhasePair
              ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (presentations F).incomingPhasePair (seed second).1)) = _
      rw [incomingF second]
      apply lintegral_congr
      intro outputF
      rw [incomingG second outputF]
    have freeLaw := lintegral_actualFree_rawG_eq_two_forward
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon boundary hT
    calc
      _ = ∫⁻ freeState, ∫⁻ originalState, T originalState ∂kernel freeState ∂mu :=
        forward.trans freeLaw.symm
      _ = _ := by
        rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ hT, Kernel.const_apply]
  have cutoffAE := signedProfile_ae_eq_actualFree
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond secondBond
    fixed_shape noEmpty schedule epsilon boundary Q hQ
  change profile =ᵐ[mu] (fun state => ∫ original, Q original ∂kernel state) ∧
    (fun state => ENNReal.ofReal |profile state|) =ᵐ[mu]
      (fun state => ∫⁻ original, ENNReal.ofReal |Q original| ∂kernel state) at cutoffAE
  have transported := rawAtom_comap_integrable_iff_and_integral_eq
    (presentations G) mu lift hlift epsilon Q hQ
  change (Integrable Q (kernel ∘ₘ mu) ↔
      Integrable (fun state => ∫ original, Q original ∂kernel state) mu) ∧
    (∫ original, Q original ∂(kernel ∘ₘ mu)) =
      ∫ state, ∫ original, Q original ∂kernel state ∂mu at transported
  rw [← sourceEq] at transported
  change (Integrable Q originalSlice ↔ Integrable profile mu) ∧
    (∫ originalState, Q originalState ∂originalSlice) = ∫ freeState, profile freeState ∂mu ∧
    (∫⁻ originalState, ENNReal.ofReal |Q originalState| ∂originalSlice) =
      ∫⁻ freeState, ENNReal.ofReal |profile freeState| ∂mu
  refine ⟨transported.1.trans (integrable_congr cutoffAE.1).symm,
    transported.2.trans (integral_congr_ae cutoffAE.1).symm, ?_⟩
  calc
    _ = ∫⁻ state, ∫⁻ original, ENNReal.ofReal |Q original| ∂kernel state ∂mu := by
      rw [sourceEq, Measure.comp_eq_comp_const_apply,
        Kernel.lintegral_comp _ _ _ hQ.abs.ennreal_ofReal, Kernel.const_apply]
    _ = _ := (lintegral_congr_ae cutoffAE.2).symm

end

end Boltzmann.Molecule.OutgoingOMixedSignedSource
