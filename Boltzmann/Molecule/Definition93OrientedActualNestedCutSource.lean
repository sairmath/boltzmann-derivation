module

public import Boltzmann.Molecule.Definition93OrientedActualFreeSourceFactorization
public import Boltzmann.Molecule.Definition93OrientedActualFixedSourcePair

/-!
# The actual nested output sources in the oriented two-atom cut

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the literal oriented j=2 source step toward (9.26).

The original retained-TOP source, tested on its actual cut states, is the
actual free-output scheduled source followed by the actual fixed-output
retained-TOP source. The latter uses the EXISTING orientation-neutral
anchored fixed tuple from the SAME free state and the supplied original
all-fixed tuple. The original source conditions only the TOP restriction
of that supplied tuple. BOTH free-output bottom phases are integrated;
this does not identify every original mixed fixed-bottom fiber.

The sole fixed-output atom is identified between the canonical carrier
and the inherited schedule. The original G.top1 fixed-subtype conversion
is proved explicitly. No product-test restriction, source/alignment law,
contact support, AE transfer, mass normalization or all-C premise occurs.
All original and actual-output phases and signed clocks remain in Q.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualNestedCutSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OrientedOriginalTopComplement
open OrientedActualFreeSourceFactorization OrientedActualFixedSourcePair
open OrientedTwoAtomCutCarriers ActualFullOneAtomSource CollisionJointReversal
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open GeneralCutOutputKernelComposition GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- For every supplied original all-fixed tuple, the original TOP-retained
cut test is the ordered integral against the two actual output sources.
The free source still integrates both incoming phases, and the inner
source is conditioned on the literal anchored tuple of that free state. -/
theorem lintegral_retainedFixedTop_actual_nested_cut_sources
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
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
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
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
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let originalTop : FixedTopPhase d data.incidence :=
      fun edge => originalFixed ⟨edge.1.1, edge.2⟩
    (∫⁻ state, Q (generalCutJointOutputState data wellFormed {F}
      (generalCutOriginalState hp wellFormed.parentAcyclic {F} state))
      ∂retainedFixedTopKernel schedule hp presentations epsilon originalTop) =
      ∫⁻ freeState,
        let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
          (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
            (definition73RestrictStarPhase d
              (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
        let fixedTop : FixedTopPhase d
            (generalCutOutputData data wellFormed {F} false).incidence :=
          fun edge => parameters ⟨edge.1.1, edge.2⟩
        ∫⁻ fixedState, Q (freeState, fixedState)
          ∂retainedFixedTopKernel fixedSchedule
            (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
            fixedPresentations epsilon fixedTop
        ∂freeSchedule.definition73ScheduledRegularJointMeasure freePresentations epsilon := by
  let hp := wellFormed.linePathWellFormed
  let wholePresentations := generalCutOriginalBranchPresentationFamily hp
    wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm ⟨F, by simp⟩
  let fixedAtom := (generalCutOutputAtomEquiv data wellFormed {F} false).symm
    ⟨G, by simp [Ne.symm different]⟩
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  have one : (generalCutOutputData data wellFormed {F} false).incidence.atomCount = 1 :=
    actual_output_atomCount data wellFormed F G different exhaustive false
  let scheduledAtom := fixedSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  have atomEq : scheduledAtom = fixedAtom := by
    apply fixedSchedule.indexOf_injective
    change fixedSchedule.indexOf
      (fixedSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))) =
        fixedSchedule.indexOf fixedAtom
    rw [fixedSchedule.indexOf_atomAt]
    apply Fin.ext
    have bound := (fixedSchedule.indexOf fixedAtom).isLt
    change 0 = (fixedSchedule.indexOf fixedAtom).val
    omega
  let originalTop : FixedTopPhase d data.incidence :=
    fun edge => originalFixed ⟨edge.1.1, edge.2⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).1⟩,
      ((fixed_top_iff data wellFormed F G presentations 1 fixed_shape _).mpr rfl).2⟩
  let originalRetained : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  have originalRead : originalTop fixedG = originalFixed originalRetained := by
    apply congrArg originalFixed
    apply Subtype.ext
    rfl
  let seedG := fun (atom : (generalCutOutputData data wellFormed {F} false).incidence.Atom)
      (bottom : PhasePoint d × PhasePoint d) =>
    definition73BottomSeed
      ((bottomPairChart d fixedPath (fixedPresentations atom)
        (actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
          atom (fixedPresentations atom))).symm bottom)
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let fixedTop := fun freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence =>
    (fun edge : FixedTopEdge (generalCutOutputData data wellFormed {F} false).incidence =>
      generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d
            (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
        ⟨edge.1.1, edge.2⟩)
  have source := lintegral_retainedFixedTop_actualCutPair_actualFreeSource data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hd he originalTop hQ
  refine source.trans ?_
  apply lintegral_congr
  intro freeState
  have sectionMeasurable : Measurable
      (fun fixedState : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData data wellFormed {F} false).incidence => Q (freeState, fixedState)) :=
    hQ.comp (measurable_prodMk_left (x := freeState))
  have inner := lintegral_actual_fixed_output_retainedTop_eq_pair_seed data wellFormed
    F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule epsilon originalFixed freeState sectionMeasurable
  change (∫⁻ fixedState, Q (freeState, fixedState)
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
        (fixedTop freeState)) =
    ∫⁻ output, Q (freeState,
      (fixedPresentations scheduledAtom).updateAllEdgePhaseTimeState
        (seedG scheduledAtom output.2)
        ((freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 1),
          originalFixed originalRetained), output.1))
      ∂backward (data.incidence.atomKind G)
        (freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 1),
          originalFixed originalRetained) at inner
  rw [atomEq] at inner
  change (∫⁻ output, Q (freeState,
      (fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
        (seedG fixedAtom output.2)
        ((freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 1),
          originalTop fixedG), output.1))
      ∂backward (data.incidence.atomKind G)
        (freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 1), originalTop fixedG)) =
    ∫⁻ fixedState, Q (freeState, fixedState)
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon
        (fixedTop freeState)
  rw [originalRead]
  exact inner.symm

end

end Boltzmann.Molecule.OrientedActualNestedCutSource
