module

public import Boltzmann.Molecule.Definition93OutgoingOMixedOriginalMiddleLift
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomSource
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# The original mixed-fixed slice through the actual free component

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79. The literal original boundary pair supplies z1,z7;
original fixed flags remain F.bottom0/G.top1. The original two-forward
formula equals the actual cut free-F source followed by the original raw
G kernel at the same original-middle lift. All original coordinates,
signed clocks and the SAME measurable nonnegative Q are retained.

The actual free carrier, inherited kind and sole fixed bottom are derived.
No original fixed-bottom tuple, alignment, source-law or L1 assumption is
introduced. The equality is between explicitly constructed slices; the
original joint/native boundary law is provided separately by C1050.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedActualFreeSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OutgoingOMixedOriginalMiddleLift
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem lintegral_rawAtom_local
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ final, Q final ∂presentation.definition73RawAtomStateKernel epsilon state) =
      ∫⁻ output, Q (presentation.updateAllEdgePhaseTimeState state output)
        ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
          (epsilon, presentation.incomingPhasePair state.1) := by
  have update : Measurable (fun output : Definition73LocalPhaseTimeOutput d =>
      presentation.updateAllEdgePhaseTimeState state output) :=
    presentation.measurable_updateAllEdgePhaseTimeState.comp
      (measurable_const.prodMk measurable_id)
  rw [presentation.definition73RawAtomStateKernel_apply,
    lintegral_map hQ update, presentation.definition73RawAtomPhaseTimeKernel_apply]

set_option maxHeartbeats 1600000 in
/-- The SAME original two-forward slice is the genuine actual free F
source and the original raw G source. The phase pair does not retag flags. -/
theorem lintegral_actualFree_rawG_eq_two_forward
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
    let freeFixed : FixedBottomPhase d free := fun _ => boundary.1
    let seed := fun second : PhasePoint d => definition73BottomSeed
      ((originalBottomTripleChart data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty d).symm
          (boundary.1, (second, boundary.2)))
    (∫⁻ freeState, ∫⁻ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty
          (freePresentations freeAtom) boundary freeState)
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed) =
      ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
          Q ((presentations G).updateAllEdgePhaseTimeState
            ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
          ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
            (epsilon, (definition73PhasePairAtSlot outputF.1 slot, boundary.2))
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (boundary.1, second)) ∂volume := by
  let hp := wellFormed.linePathWellFormed
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let freeWF := generalCutOutputData_wellFormed data wellFormed {F} true
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    hp wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let freePresentation := freePresentations freeAtom
  let freeFixed : FixedBottomPhase d free := fun _ => boundary.1
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let seed := fun second : PhasePoint d => definition73BottomSeed
    (chart.symm (boundary.1, (second, boundary.2)))
  let freeSeed := fun second : PhasePoint d => definition73BottomSeed
    ((bottomSplit d free).symm (freeFixed, fun _ : ComplementBottomEdge free => second))
  let lift := originalMiddleLift data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ≥0∞ := fun freeState =>
    ∫⁻ state, Q state ∂(presentations G).definition73RawAtomStateKernel epsilon (lift freeState)
  have hlift : Measurable lift :=
    (measurable_originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation).comp
      (measurable_const.prodMk measurable_id)
  have innerMeasurable : Measurable
      (fun middle : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        ∫⁻ state, Q state ∂(presentations G).definition73RawAtomStateKernel epsilon middle) :=
    hQ.lintegral_kernel
  have hH : Measurable H := innerMeasurable.comp hlift
  have freeBottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have freeFixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations 1 fixed_shape freeAtom
  have kindF : free.atomKind freeAtom = data.incidence.atomKind F := by
    rw [generalCutOutput_atomKind]
    have original :
        (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).val = F :=
      Finset.mem_singleton.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wellFormed {F} true freeAtom).property)
    exact congrArg data.incidence.atomKind original
  have freeLaw := ActualOneFixedBottomSource.lintegral_retainedFixedBottomKernel_eq_local
    freeSchedule freeWF.linePathWellFormed freePresentations one
    freeBottomShape freeFixedShape epsilon freeFixed (Q := H) hH
  change (∫⁻ freeState, H freeState
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed) =
    ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
      H (freePresentation.updateAllEdgePhaseTimeState (freeSeed second) outputF)
      ∂definition73PhaseTimeRegularContactKernel d (free.atomKind freeAtom)
        (epsilon, (boundary.1, second)) ∂volume at freeLaw
  rw [kindF] at freeLaw
  have bottomG1 : data.incidence.IsBottomEnd ((presentations G).bottomEdgeAtSlot 1) :=
    (bottom_end_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty _).mpr (Or.inr (Or.inr rfl))
  have seedLast (second : PhasePoint d) :
      (seed second).1 ((presentations G).bottomEdgeAtSlot 1) = boundary.2 := by
    let last : data.incidence.BottomEnd := ⟨(presentations G).bottomEdgeAtSlot 1, bottomG1⟩
    exact (definition73BottomSeed_bottom (chart.symm (boundary.1, (second, boundary.2)))
      last).trans (congrArg (fun triple : PhasePoint d × (PhasePoint d × PhasePoint d) =>
        triple.2.2) (originalBottomTripleChart_symm_apply data wellFormed F G different
          exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d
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
        (seed second).1 outputF.1 ((presentations G).bottomEdgeAtSlot 1) bottomG1).trans
        (seedLast second)
  have liftRead (second : PhasePoint d) (outputF : Definition73LocalPhaseTimeOutput d) :
      lift (freePresentation.updateAllEdgePhaseTimeState (freeSeed second) outputF) =
        (presentations F).updateAllEdgePhaseTimeState (seed second) outputF :=
    originalMiddleLift_actual_free_seed_update data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty fixed_shape
      freeAtom boundary freeFixed second outputF
  change (∫⁻ freeState, H freeState
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed) =
    ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
      ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
        Q ((presentations G).updateAllEdgePhaseTimeState
          ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot outputF.1 slot, boundary.2))
      ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
        (epsilon, (boundary.1, second)) ∂volume
  refine freeLaw.trans ?_
  apply lintegral_congr
  intro second
  apply lintegral_congr
  intro outputF
  change (∫⁻ state, Q state
    ∂(presentations G).definition73RawAtomStateKernel epsilon
      (lift (freePresentation.updateAllEdgePhaseTimeState (freeSeed second) outputF))) = _
  rw [liftRead, lintegral_rawAtom_local (presentations G) epsilon _ hQ, incomingG]

end

end Boltzmann.Molecule.OutgoingOMixedActualFreeSource
