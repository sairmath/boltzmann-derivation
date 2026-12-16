module

public import Boltzmann.Molecule.Definition93TwoFixedTopPairSeedSource
public import Boltzmann.Molecule.Definition93OrientedSharedFixedTupleReadback
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# The actual anchored fixed-output source in its native pair coordinates

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the dependent two-fixed-top output in the literal
oriented j=2 cut toward (9.26).

The actual fixed output G has its own inherited schedule, presentation,
singleton bottom chart and retained-top kernel. Its fixed tuple is the
restriction of the EXISTING orientation-neutral anchored parameters. The
ordered input of its native C reverse or O regular pair law is proved to
be the SAME arbitrary free state's F.bottom1 and the supplied original
fixed G.top1. The original fixed tuple includes fixed bottoms; no original
fixedAreTop premise or agreement with the free state's bottom0 is used.

The output remains G's complete actual bottom seed followed by its literal
outgoing-pair/time update. Every signed time, every fixed parameter and the
arbitrary measurable test remain unchanged. The actual singleton count,
fixed-top classification, ordered top reader and original G kind are all
derived, not supplied as source or alignment premises. The explicit
original no-empty geometry supplies the existing bottom-pair chart.
No positivity, normalization, contact support, AE transfer, independent G
sampling or original mixed-fixed source identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedActualFixedSourcePair

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration ActualTwoFixedTopSource TwoFixedTopPairSeedSource
open BackwardPrefixSuccessor CollisionJointReversal ActualFullOneAtomSource
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OrientedTwoAtomBondFixed
open OrientedSharedFixedTupleReadback TerminalCutSchedule GeneralCutOutputScheduleAlignment
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open scoped ENNReal

noncomputable section

private theorem actualTopOutputPair_from_fixed_top_slots
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    (allTopFixed : ∀ edge : M.TopEnd, edge.1 ∈ M.fixedEndEdges)
    (fixed : FixedTopPhase d M)
    (firstTop : M.IsTopEnd ((presentations (schedule.atomAt index)).topEdgeAtSlot 0))
    (secondTop : M.IsTopEnd ((presentations (schedule.atomAt index)).topEdgeAtSlot 1)) :
    actualTopOutputPair schedule presentations index
        (originalTopFromFixed hpath allTopFixed fixed) =
      (fixed ⟨⟨(presentations (schedule.atomAt index)).topEdgeAtSlot 0, firstTop⟩,
          allTopFixed _⟩,
        fixed ⟨⟨(presentations (schedule.atomAt index)).topEdgeAtSlot 1, secondTop⟩,
          allTopFixed _⟩) := by
  let presentation := presentations (schedule.atomAt index)
  let firstEnd : M.TopEnd := ⟨presentation.topEdgeAtSlot 0, firstTop⟩
  let secondEnd : M.TopEnd := ⟨presentation.topEdgeAtSlot 1, secondTop⟩
  have firstOwner : (actualBottomOwnerPair schedule presentations index).1 =
      M.lineOfEdge firstEnd.val := presentation.first_serial.2.2
  have secondOwner : (actualBottomOwnerPair schedule presentations index).2 =
      M.lineOfEdge secondEnd.val := presentation.second_serial.2.2
  change (fixed ⟨hpath.lineEnds.topEndOf
        (actualBottomOwnerPair schedule presentations index).1, allTopFixed _⟩,
      fixed ⟨hpath.lineEnds.topEndOf
        (actualBottomOwnerPair schedule presentations index).2, allTopFixed _⟩) =
    (fixed ⟨firstEnd, allTopFixed firstEnd⟩, fixed ⟨secondEnd, allTopFixed secondEnd⟩)
  rw [firstOwner, secondOwner]
  apply Prod.ext
  · apply congrArg fixed
    apply Subtype.ext
    exact hpath.lineEnds.topEndOf_lineOfEdge firstEnd
  · apply congrArg fixed
    apply Subtype.ext
    exact hpath.lineEnds.topEndOf_lineOfEdge secondEnd

/-- The actual fixed output's retained-top source at the actual anchored
tuple is its native ordered pair law with the SAME shared free phase.
This holds for every original all-fixed tuple and every free raw state;
the sole G output atom, kind and boundary readers are derived literally. -/
theorem lintegral_actual_fixed_output_retainedTop_eq_pair_seed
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
    (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (freeState : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} true).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wellFormed {F} false).incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
      ⟨F, by simp⟩
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let one := actual_output_atomCount data wellFormed F G different exhaustive false
    let index := Fin.cast one.symm (0 : Fin 1)
    let fixedAtom := fixedSchedule.atomAt index
    let fixedPath :=
      (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
    let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
      fixedAtom (fixedPresentations fixedAtom)
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d
          (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
    let fixedTop : FixedTopPhase d
        (generalCutOutputData data wellFormed {F} false).incidence :=
      fun edge => parameters ⟨edge.1.1, edge.2⟩
    let originalRetained : Definition73FixedEdge data.incidence :=
      ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
    let sharedPair :=
      (freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 1),
        originalFixed originalRetained)
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q state
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop) =
      ∫⁻ output, Q ((fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
        (definition73BottomSeed
          ((bottomPairChart d fixedPath (fixedPresentations fixedAtom) fixedShape).symm output.2))
        (sharedPair, output.1)) ∂backward (data.incidence.atomKind G) sharedPair := by
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
    ⟨F, by simp⟩
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive false
  let index := Fin.cast one.symm (0 : Fin 1)
  let fixedAtom := fixedSchedule.atomAt index
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let fixedShape := actual_output_bottom_shape data wellFormed F G exhaustive noEmpty false
    fixedAtom (fixedPresentations fixedAtom)
  let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
    (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
      (definition73RestrictStarPhase d
        (generalCutOutputData data wellFormed {F} true).incidence freeState.1))
  let fixedTop : FixedTopPhase d
      (generalCutOutputData data wellFormed {F} false).incidence :=
    fun edge => parameters ⟨edge.1.1, edge.2⟩
  let originalRetained : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let sharedPair :=
    (freeState.1 ((freePresentations freeAtom).bottomEdgeAtSlot 1),
      originalFixed originalRetained)
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  have fixedIff := fixed_output_fixed_iff_top data wellFormed F G different exhaustive
    presentations 0 1 bond bondForm uniqueBond firstBond secondBond fixed_shape
  have allTopFixed (edge : (generalCutOutputData data wellFormed {F} false).incidence.TopEnd) :
      edge.1 ∈ (generalCutOutputData data wellFormed {F} false).incidence.fixedEndEdges :=
    (fixedIff edge.1).mpr edge.2
  have firstFixed := fixed_output_bond_top_fixed data wellFormed F G different exhaustive
    presentations 0 bond bondForm uniqueBond firstBond secondBond fixedAtom
  have secondFixed := fixed_output_inherited_top_fixed data wellFormed F G exhaustive
    presentations 1 originalRetained.property fixedAtom
  have firstTop := (fixedIff _).mp firstFixed
  have secondTop := (fixedIff _).mp secondFixed
  have pairRead := actualTopOutputPair_from_fixed_top_slots fixedSchedule fixedPath
    fixedPresentations index allTopFixed fixedTop firstTop secondTop
  have sharedRead := actual_fixed_top_pair_from_free_state data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond firstBond secondBond fixed_shape
    originalFixed freeState freeAtom fixedAtom
  have inputRead : actualTopOutputPair fixedSchedule fixedPresentations index
      (originalTopFromFixed fixedPath allTopFixed fixedTop) = sharedPair :=
    pairRead.trans sharedRead
  have originalAtom :
      (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val = G := by
    have absent := of_decide_eq_false
      (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val
        with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have kind : (generalCutOutputData data wellFormed {F} false).incidence.atomKind fixedAtom =
      data.incidence.atomKind G := by
    rw [generalCutOutput_atomKind]
    change data.incidence.atomKind
      (generalCutOutputAtomEquiv data wellFormed {F} false fixedAtom).val =
      data.incidence.atomKind G
    rw [originalAtom]
  have source := lintegral_retainedFixedTopKernel_eq_pair_seed fixedSchedule fixedPath
    fixedPresentations one fixedShape allTopFixed epsilon fixedTop hQ
  change (∫⁻ state, Q state
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop) =
    ∫⁻ output, Q ((fixedPresentations fixedAtom).updateAllEdgePhaseTimeState
      (definition73BottomSeed
        ((bottomPairChart d fixedPath (fixedPresentations fixedAtom) fixedShape).symm output.2))
      (sharedPair, output.1)) ∂backward (data.incidence.atomKind G) sharedPair
  dsimp only at source
  rw [inputRead, kind] at source
  exact source

end

end Boltzmann.Molecule.OrientedActualFixedSourcePair
