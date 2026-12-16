module

public import Boltzmann.Molecule.Definition93OrientedActualCutPairIntegral
public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# Actual free-output source in the oriented dependent cut integral

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the literal j=2 step toward (9.26).

The native bottom-F / forward-F integral is replaced by the independently
defined scheduledRegularJointMeasure of the ACTUAL free output. Its sole
atom and inherited kind are proved to be the literal F atom. The inner
backward-G law is conditioned on the SAME state's second incoming phase
and the unchanged supplied original G.top1. Joint measurability follows
from the actual s-finite backward kernel and the complete G seed/update
decoder; the arbitrary measurable Q need not be a product.

This source integrates BOTH bottom phases of F, including its original
fixed bottom0. It is not the mixed fixed-bottom source at every bottom0.
The inner law remains the native backward pair law, not an asserted G
source identity. No source/alignment, contact, AE or L1 premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFreeSourceFactorization

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedActualCutPairIntegral OrientedTwoAtomCutCarriers
open ActualFullOneAtomSource CollisionJointReversal
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputKernelComposition
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem lintegral_singleton_schedule_pair
    {d : ℕ} {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1) (atom : M.Atom)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations atom).bottomEdgeAtSlot 0 ∨
      edge = (presentations atom).bottomEdgeAtSlot 1)
    (epsilon : ℝ) {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
      ∫⁻ bottom : PhasePoint d × PhasePoint d, ∫⁻ output,
        Q ((presentations atom).updateAllEdgePhaseTimeState
          (definition73BottomSeed
            ((bottomPairChart d hpath (presentations atom) bottom_shape).symm bottom))
          (output.2, output.1))
        ∂definition73RegularContactKernel d (M.atomKind atom) (epsilon, bottom)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  have atomEq : schedule.atomAt (Fin.cast one.symm (0 : Fin 1)) = atom := by
    apply schedule.indexOf_injective
    rw [schedule.indexOf_atomAt]
    apply Fin.ext
    have bound := (schedule.indexOf atom).isLt
    change 0 = (schedule.indexOf atom).val
    omega
  have source :
      (∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
        ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, ∫⁻ output,
          Q ((presentations atom).updateAllEdgePhaseTimeState
            (definition73BottomSeed
              ((bottomPairChart d hpath (presentations atom) bottom_shape).symm (first, second)))
            output)
          ∂definition73PhaseTimeRegularContactKernel d (M.atomKind atom)
            (epsilon, (first, second)) ∂volume ∂volume := by
    subst atom
    exact lintegral_scheduledRegularJointMeasure_eq_local schedule hpath presentations
      one bottom_shape epsilon hQ
  let seed := fun bottom : PhasePoint d × PhasePoint d =>
    definition73BottomSeed ((bottomPairChart d hpath (presentations atom) bottom_shape).symm bottom)
  have seedMeasurable : Measurable seed := measurable_definition73BottomSeed.comp
    (bottomPairChart d hpath (presentations atom) bottom_shape).symm.measurable
  let localKernel := (definition73RegularContactKernel d (M.atomKind atom)).comap
    (fun bottom : PhasePoint d × PhasePoint d => (epsilon, bottom))
    (measurable_const.prodMk measurable_id)
  letI : IsSFiniteKernel (definition73RegularContactKernel d (M.atomKind atom)) :=
    isSFiniteKernel_definition73RegularContactKernel d (M.atomKind atom)
  letI : IsSFiniteKernel localKernel := by dsimp only [localKernel]; infer_instance
  have testMeasurable : Measurable
      (fun input : (PhasePoint d × PhasePoint d) × (ℝ × (PhasePoint d × PhasePoint d)) =>
        Q ((presentations atom).updateAllEdgePhaseTimeState
          (seed input.1) (input.2.2, input.2.1))) :=
    hQ.comp ((presentations atom).measurable_updateAllEdgePhaseTimeState.comp
      ((seedMeasurable.comp measurable_fst).prodMk
        (measurable_snd.snd.prodMk measurable_snd.fst)))
  have innerMeasurable : Measurable
      (fun bottom : PhasePoint d × PhasePoint d => ∫⁻ output,
        Q ((presentations atom).updateAllEdgePhaseTimeState (seed bottom) (output.2, output.1))
        ∂definition73RegularContactKernel d (M.atomKind atom) (epsilon, bottom)) :=
    testMeasurable.lintegral_kernel_prod_right' (κ := localKernel)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  refine source.trans ?_
  calc
    _ = ∫⁻ first : PhasePoint d, ∫⁻ second : PhasePoint d, ∫⁻ output,
        Q ((presentations atom).updateAllEdgePhaseTimeState
          (seed (first, second)) (output.2, output.1))
        ∂definition73RegularContactKernel d (M.atomKind atom) (epsilon, (first, second))
        ∂volume ∂volume := by
      apply lintegral_congr
      intro first
      apply lintegral_congr
      intro second
      exact lintegral_definition73PhaseTimeRegularContactKernel (M.atomKind atom)
        (epsilon, (first, second)) _
    _ = _ := (lintegral_prod _ innerMeasurable.aemeasurable).symm

/-- Factor the original retained-TOP joint cut test through the ACTUAL
free-output scheduled source and the SAME dependent backward-G pair law.
All free-state coordinates remain available to Q, and the actual second
incoming reader supplies the shared fixed G phase. -/
theorem lintegral_retainedFixedTop_actualCutPair_actualFreeSource
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : FixedTopPhase d data.incidence)
    {Q : (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} true).incidence) ×
      (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence) → ℝ≥0∞}
    (hQ : Measurable Q) :
    let hp := wellFormed.linePathWellFormed
    let wholePresentations := generalCutOriginalBranchPresentationFamily hp
      wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
      ⟨F, by simp⟩
    let fixedAtom := (generalCutOutputAtomEquiv data wellFormed {F} false).symm
      ⟨G, by simp [Ne.symm different]⟩
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
      fixedAtom (fixedPresentations fixedAtom)
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
        ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q (generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState hp wellFormed.parentAcyclic {F} state))
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
      ∫⁻ stateF, ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
        Q (stateF,
          (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
            (definition73BottomSeed
              ((bottomPairChart d
                (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
                (fixedPresentations fixedAtom) fixedShape).symm backG.2))
            ((((freePresentations freeAtom).incomingPhasePair stateF.1).2, fixed fixedG), backG.1))
        ∂backward (data.incidence.atomKind G)
          (((freePresentations freeAtom).incomingPhasePair stateF.1).2, fixed fixedG)
        ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon := by
  let hp := wellFormed.linePathWellFormed
  let freeWF := generalCutOutputData_wellFormed data wellFormed {F} true
  let fixedWF := generalCutOutputData_wellFormed data wellFormed {F} false
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp
    wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  let fixedAtom := (generalCutOutputAtomEquiv data wellFormed {F} false).symm
    ⟨G, by simp [Ne.symm different]⟩
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let freeShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true
    freeAtom (freePresentations freeAtom)
  let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
    fixedAtom (fixedPresentations fixedAtom)
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  letI : IsSFiniteKernel (backward (data.incidence.atomKind G)) := by
    cases kind : data.incidence.atomKind G with
    | C => simpa only [backward, kind] using isSFiniteKernel_reverseContactKernel d epsilon
    | O =>
      letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
        isSFiniteKernel_definition73RegularContactKernel d .O
      simpa only [backward, kind] using
        (inferInstance : IsSFiniteKernel ((definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)))
  let incoming := fun stateF : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence =>
    (freePresentations freeAtom).incomingPhasePair stateF.1
  have incomingMeasurable : Measurable incoming :=
    (freePresentations freeAtom).measurable_incomingPhasePair.comp measurable_fst
  let boundary := fun stateF => ((incoming stateF).2, fixed fixedG)
  have boundaryMeasurable : Measurable boundary := incomingMeasurable.snd.prodMk measurable_const
  let conditional := (backward (data.incidence.atomKind G)).comap boundary boundaryMeasurable
  letI : IsSFiniteKernel conditional := by dsimp only [conditional]; infer_instance
  let seedG := fun pair : PhasePoint d × PhasePoint d => definition73BottomSeed
    ((bottomPairChart d fixedWF.linePathWellFormed (fixedPresentations fixedAtom) fixedShape).symm pair)
  have seedGMeasurable : Measurable seedG := measurable_definition73BottomSeed.comp
    (bottomPairChart d fixedWF.linePathWellFormed (fixedPresentations fixedAtom) fixedShape).symm.measurable
  let H := fun stateF => ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d),
    Q (stateF, (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
      (seedG backG.2) (boundary stateF, backG.1)) ∂conditional stateF
  have testMeasurable : Measurable
      (fun input : (Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData data wellFormed {F} true).incidence) ×
          (ℝ × (PhasePoint d × PhasePoint d)) =>
        Q (input.1, (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
          (seedG input.2.2) (boundary input.1, input.2.1))) :=
    hQ.comp (measurable_fst.prodMk
      ((fixedPresentations fixedAtom).measurable_updateAllEdgePhaseTimeState.comp
        ((seedGMeasurable.comp measurable_snd.snd).prodMk
          ((boundaryMeasurable.comp measurable_fst).prodMk measurable_snd.fst))))
  have hH : Measurable H := testMeasurable.lintegral_kernel_prod_right' (κ := conditional)
  let seedF := fun pair : PhasePoint d × PhasePoint d => definition73BottomSeed
    ((bottomPairChart d freeWF.linePathWellFormed (freePresentations freeAtom) freeShape).symm pair)
  have inputRead (bottom : PhasePoint d × PhasePoint d)
      (output : ℝ × (PhasePoint d × PhasePoint d)) :
      incoming ((freePresentations freeAtom).updateAllEdgePhaseTimeState
        (seedF bottom) (output.2, output.1)) = bottom := by
    calc
      _ = (freePresentations freeAtom).incomingPhasePair (seedF bottom).1 := by
        apply Prod.ext
        · exact (freePresentations freeAtom).updateOutgoingAllEdgePhase_apply_bottomEnd
            freeWF.linePathWellFormed (seedF bottom).1 output.2
            ((freePresentations freeAtom).bottomEdgeAtSlot 0) ((freeShape _).mpr (Or.inl rfl))
        · exact (freePresentations freeAtom).updateOutgoingAllEdgePhase_apply_bottomEnd
            freeWF.linePathWellFormed (seedF bottom).1 output.2
            ((freePresentations freeAtom).bottomEdgeAtSlot 1) ((freeShape _).mpr (Or.inr rfl))
      _ = _ := bottomPairChart_symm_incoming d freeWF.linePathWellFormed
        (freePresentations freeAtom) freeShape bottom
  have kindF : (generalCutOutputData data wellFormed {F} true).incidence.atomKind freeAtom =
      data.incidence.atomKind F := by
    rw [generalCutOutput_atomKind]
    have decode := (generalCutOutputAtomEquiv data wellFormed {F} true).apply_symm_apply
      (⟨F, by simp⟩ : {atom : data.incidence.Atom // decide (atom ∈ ({F} : Finset _)) = true})
    exact congrArg data.incidence.atomKind (congrArg Subtype.val decode)
  have freeLaw := lintegral_singleton_schedule_pair freeSchedule freeWF.linePathWellFormed
    freePresentations (actual_output_atomCount data wellFormed F G different exhaustive true)
    freeAtom freeShape epsilon hH
  rw [kindF] at freeLaw
  have source := lintegral_retainedFixedTop_actualCutPair_forward data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hd he fixed hQ
  change (∫⁻ state, Q (generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState hp wellFormed.parentAcyclic {F} state))
      ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ stateF, H stateF ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon
  refine source.trans ?_
  calc
    _ = ∫⁻ bottom : PhasePoint d × PhasePoint d, ∫⁻ output,
        H ((freePresentations freeAtom).updateAllEdgePhaseTimeState
          (seedF bottom) (output.2, output.1))
        ∂definition73RegularContactKernel d (data.incidence.atomKind F) (epsilon, bottom)
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
      apply lintegral_congr
      intro bottom
      apply lintegral_congr
      intro output
      dsimp only [H, conditional, Kernel.comap_apply, boundary]
      rw [inputRead]
      rfl
    _ = _ := freeLaw.symm

end

end Boltzmann.Molecule.OrientedActualFreeSourceFactorization
