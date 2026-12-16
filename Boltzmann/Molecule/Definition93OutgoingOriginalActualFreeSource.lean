module

public import Boltzmann.Molecule.Definition93OutgoingOriginalMiddleLift
public import Boltzmann.Molecule.Definition93OutgoingOriginalSingletonSource
public import Boltzmann.Molecule.Definition91ActualOneFixedBottomSource
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# Original outgoing source through the actual free F source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the explicit outgoing F.top(slot)=G.bottom0 geometry.

For every supplied original fixed-bottom tuple, the original retained
source is exactly the ACTUAL free F retained-bottom source followed by
the ORIGINAL raw G kernel at the literal original middle-state lift.
F's schedule is the existing actual restriction of the original-rank
whole-cut schedule. Its sole atom, genuine bottom/fixed carriers and
inherited C/O kind are derived, not supplied as compatibility premises.

The arbitrary measurable nonnegative test remains the SAME Q on the full
original all-edge/signed-time carrier. Original fixed data are retained
inside the middle lift. No positivity, dimension bound, contact, L1,
source equality, first-phase alignment, product test or atom-kind premise
is added. This unscaled identity does not assert a physical indicator,
every arbitrary cut pair's original image, or a general P9.3 gain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalActualFreeSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OrientedTwoAtomCutCarriers OutgoingActualFreeFixedEnd OutgoingOriginalMiddleLift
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

/-- Every supplied ORIGINAL fixed-bottom tuple gives the actual free F
retained source followed by the original G fiber at the same middle lift.
Neither source law nor an arbitrary-state fixed-phase alignment is assumed. -/
theorem lintegral_retainedOriginal_eq_actualFree_rawG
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
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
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
    let first : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations F).bottomEdgeAtSlot 0,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let freeFixed : FixedBottomPhase d free := fun _ => fixed first
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ freeState, ∫⁻ originalState, Q originalState
        ∂(presentations G).definition73RawAtomStateKernel epsilon
          (originalMiddleLift (presentations F) (freePresentations freeAtom) fixed freeState)
        ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed := by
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
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let last : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations G).bottomEdgeAtSlot 1,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let freeFixed : FixedBottomPhase d free := fun _ => fixed first
  let seed := fun second : PhasePoint d => definition73BottomSeed
    ((bottomSplit d data.incidence).symm
      (fixed, fun _ : ComplementBottomEdge data.incidence => second))
  let freeSeed := fun second : PhasePoint d => definition73BottomSeed
    ((bottomSplit d free).symm (freeFixed, fun _ : ComplementBottomEdge free => second))
  let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ≥0∞ := fun freeState =>
    ∫⁻ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift (presentations F) freePresentation fixed freeState)
  have innerMeasurable : Measurable
      (fun middle : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        ∫⁻ state, Q state ∂(presentations G).definition73RawAtomStateKernel epsilon middle) :=
    hQ.lintegral_kernel
  have hH : Measurable H := innerMeasurable.comp
    (measurable_originalMiddleLift (presentations F) freePresentation fixed)
  have freeBottomShape : ∀ edge : free.Edge, free.IsBottomEnd edge ↔
      edge = freePresentation.bottomEdgeAtSlot 0 ∨
        edge = freePresentation.bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
      freeAtom freePresentation
  have freeFixedShape : ∀ edge : free.Edge, edge ∈ free.fixedEndEdges ↔
      edge = freePresentation.bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different
      presentations fixed_shape freeAtom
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
        (epsilon, (fixed first, second)) ∂volume at freeLaw
  rw [kindF] at freeLaw
  have fixedRead (second : PhasePoint d) :
      (seed second).1 ((presentations G).bottomEdgeAtSlot 1) = fixed last := by
    change (definition73BottomSeed
      ((bottomSplit d data.incidence).symm
        (fixed, fun _ : ComplementBottomEdge data.incidence => second))).1 last.val.val = _
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun pair : FixedBottomPhase d data.incidence ×
      ComplementBottomPhase d data.incidence => pair.1 last)
      ((bottomSplit d data.incidence).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge data.incidence => second))
  have incomingG (second : PhasePoint d) (outputF : Definition73LocalPhaseTimeOutput d) :
      (presentations G).incomingPhasePair
        ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1 =
          (definition73PhasePairAtSlot outputF.1 slot, fixed last) := by
    apply Prod.ext
    · change ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF).1
        ((presentations G).bottomEdgeAtSlot 0) = _
      rw [secondBond, ← firstBond]
      exact (presentations F).updateAllEdgePhaseTimeState_phase_apply_topEdgeAtSlot
        hp (seed second) outputF slot
    · change (presentations F).updateOutgoingAllEdgePhase (seed second).1 outputF.1
        last.val.val = fixed last
      rw [(presentations F).updateOutgoingAllEdgePhase_apply_bottomEnd hp
        (seed second).1 outputF.1 last.val.val last.val.property]
      exact fixedRead second
  have liftRead (second : PhasePoint d) (outputF : Definition73LocalPhaseTimeOutput d) :
      originalMiddleLift (presentations F) freePresentation fixed
        (freePresentation.updateAllEdgePhaseTimeState (freeSeed second) outputF) =
        (presentations F).updateAllEdgePhaseTimeState (seed second) outputF :=
    originalMiddleLift_actual_free_seed_update data wellFormed F G different exhaustive
      presentations fixed_shape noEmpty freeAtom fixed freeFixed second outputF
  have originalLaw :=
    OutgoingOriginalSingletonSource.lintegral_retainedFixedBottomKernel_eq_two_local
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon fixed hQ
  change (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
    ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
      ∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
        Q ((presentations G).updateAllEdgePhaseTimeState
          ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot outputF.1 slot, fixed last))
      ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
        (epsilon, (fixed first, second)) ∂volume at originalLaw
  change (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
    ∫⁻ freeState, H freeState
      ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  refine originalLaw.trans ?_
  calc
    _ = ∫⁻ second : PhasePoint d, ∫⁻ outputF : Definition73LocalPhaseTimeOutput d,
        H (freePresentation.updateAllEdgePhaseTimeState (freeSeed second) outputF)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind F)
          (epsilon, (fixed first, second)) ∂volume := by
      apply lintegral_congr
      intro second
      apply lintegral_congr
      intro outputF
      change (∫⁻ outputG : Definition73LocalPhaseTimeOutput d,
        Q ((presentations G).updateAllEdgePhaseTimeState
          ((presentations F).updateAllEdgePhaseTimeState (seed second) outputF) outputG)
        ∂definition73PhaseTimeRegularContactKernel d (data.incidence.atomKind G)
          (epsilon, (definition73PhasePairAtSlot outputF.1 slot, fixed last))) =
        ∫⁻ originalState, Q originalState
          ∂(presentations G).definition73RawAtomStateKernel epsilon
            (originalMiddleLift (presentations F) freePresentation fixed
              (freePresentation.updateAllEdgePhaseTimeState (freeSeed second) outputF))
      rw [liftRead, lintegral_rawAtom_local (presentations G) epsilon _ hQ, incomingG]
    _ = _ := freeLaw.symm

end

end Boltzmann.Molecule.OutgoingOriginalActualFreeSource
