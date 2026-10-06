module

public import Boltzmann.Estimates.Section14OutgoingMixedCopiedBoundary
public import Boltzmann.Estimates.Prop1217ActualOutgoingMixedFixedTailSource
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction

/-!
# The genuine outgoing mixed fixed tail at the SAME copied boundary

The independently constructed actual fixed-output kernel is chosen before
all tests and free states. At each original supplied parameter and each
free state satisfying its own fixed-bottom readback, the original raw G
law has exactly the complete free/fixed joint image of this genuine tail
at the standard actual copied tuple. No fixed-volume null set is used.
Consumer: the mixed33A native word and SAME-Q estimate in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open Section14OutgoingMixedNativeSeam Section14OutgoingMixedCopiedBoundary
open OutgoingOMixedBottomChart OutgoingOMixedOriginalMiddleLift OutgoingUnfixedDoubleUpdateReadback
open OrientedTwoAtomCutCarriers OrientedOriginalFixedPairVolume ActualFullOneAtomSource
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutAnchorFree
open MoleculeData.GeneralCutOrderedCoordinates
open RawIncidence.OvSegment.GeneralCutOriginalFactors GeneralCutOutputKernelComposition
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open scoped ENNReal ProbabilityTheory
noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem middle_incoming
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    {N : RawIncidence} {atom : N.Atom} (freeP : N.Definition73AtomBranchPresentation atom)
    (boundary : PhasePoint d × PhasePoint d)
    (state : Definition73AllEdgeRealAssociatedVariables d N) :
    (p G).incomingPhasePair
      (originalMiddleLift data wf F G different exhaustive p bond bondForm uniqueBond secondBond noEmpty
        freeP boundary state).1 =
      (definition73PhasePairAtSlot (freeP.outgoingPhasePair state.1) slot, boundary.2) := by
  let bottom := (originalBottomTripleChart data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty d).symm (boundary.1, (state.1 (freeP.bottomEdgeAtSlot 1), boundary.2))
  have reads := double_update_readbacks_without_fixed_shape data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond noEmpty bottom (freeP.kernelOutputCoordinates state) (0, 0)
  have triple := originalBottomTripleChart_symm_apply data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty d (boundary.1, (state.1 (freeP.bottomEdgeAtSlot 1), boundary.2))
  have lastBottom := (bottom_end_iff data wf F G different exhaustive p
    bond bondForm uniqueBond secondBond noEmpty ((p G).bottomEdgeAtSlot 1)).mpr (Or.inr (Or.inr rfl))
  have lastRead : (definition73BottomSeed bottom).1 ((p G).bottomEdgeAtSlot 1) = boundary.2 :=
    (definition73BottomSeed_bottom bottom ⟨_, lastBottom⟩).trans (congrArg (fun z => z.2.2) triple)
  exact reads.2.2.1.trans (Prod.ext rfl lastRead)

/-- The original raw-G joint cut image is the actual free state together
with its independently defined actual fixed-tail law at the SAME copied
tuple. Both complete raw states and signed clocks stay in this equality. -/
theorem section14_outgoing_mixed_actual_fixed_tail_joint
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (p F).topEdgeAtSlot slot = bond)
    (secondBond : (p G).bottomEdgeAtSlot 0 = bond)
    (fixedShape : ∀ edge, edge ∈ data.incidence.fixedEndEdges ↔
      edge = (p F).bottomEdgeAtSlot 0 ∨ edge = (p G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (kind : data.incidence.atomKind G = .O)
    (freeAtom : (generalCutOutputData data wf {F} true).incidence.Atom)
    (schedule : (generalCutOutputData data wf {F} false).incidence.Definition73AtomLinearization)
    (epsilon : ℝ) :
    let target := generalCutOutputData data wf {F} false
    let wholeP := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic {F} p
    let freeP := generalCutOutputBranchPresentationFamily data wf {F} true wholeP
    let fixedP := generalCutOutputBranchPresentationFamily data wf {F} false wholeP
    let chart := fixedPairChart data wf F G p 1 fixedShape d
    let reader := generalCutJointOutputState (d := d) data wf {F} ∘
      generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F}
    let copied := fun originalFixed freeState => generalCutOutputFixedParameters data wf {F} d false
      (generalCutFixedPhaseFromFree data wf {F} d originalFixed
        (definition73RestrictStarPhase d (generalCutOutputData data wf {F} true).incidence freeState.1))
    ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
        (Definition73AllEdgeRealAssociatedVariables d target.incidence),
      IsSFiniteKernel K ∧
      (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
          Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
        Measurable T →
        (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure fixedP epsilon) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
      ∀ (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
        (freeState : Definition73AllEdgeRealAssociatedVariables d (generalCutOutputData data wf {F} true).incidence),
        freeState.1 ((freeP freeAtom).bottomEdgeAtSlot 0) = (chart originalFixed).1 →
        ((p G).definition73RawAtomStateKernel epsilon
          (originalMiddleLift data wf F G different exhaustive p bond bondForm uniqueBond secondBond noEmpty
            (freeP freeAtom) (chart originalFixed) freeState)).map reader =
          (K (copied originalFixed freeState)).map (fun fixedState => (freeState, fixedState)) := by
  intro target wholeP freeP fixedP chart reader copied
  obtain ⟨firstFixed, secondFixed, K, finite, fiber, source⟩ :=
    q1217_actual_outgoing_mixed_fixed_tail_source data wf F G different exhaustive p slot bond
      bondForm uniqueBond firstBond secondBond fixedShape noEmpty kind schedule epsilon
  refine ⟨K, finite, source, ?_⟩
  intro originalFixed freeState cutoff
  let one := actual_output_atomCount data wf F G different exhaustive false
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let path := (generalCutOutputData_wellFormed data wf {F} false).linePathWellFormed
  let bottomShape := actual_output_bottom_shape data wf F G exhaustive noEmpty false atom (fixedP atom)
  let pair := fun fixed : Definition73FixedPhaseConfiguration d target.incidence =>
    (fixed ⟨(fixedP atom).bottomEdgeAtSlot 0, firstFixed⟩,
      fixed ⟨(fixedP atom).topEdgeAtSlot 1, secondFixed⟩)
  let seed := definition73BottomSeed ((bottomPairChart d path (fixedP atom) bottomShape).symm
    (pair (copied originalFixed freeState)))
  let middle := originalMiddleLift data wf F G different exhaustive p bond bondForm uniqueBond secondBond noEmpty
    (freeP freeAtom) (chart originalFixed) freeState
  obtain ⟨first, second, read⟩ := actual_outgoing_copied_pair data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond fixedShape noEmpty freeAtom atom
  have samePair : pair (copied originalFixed freeState) =
      (definition73PhasePairAtSlot ((freeP freeAtom).outgoingPhasePair freeState.1) slot,
        (chart originalFixed).2) := read originalFixed freeState cutoff
  have atG : (generalCutOutputAtomEquiv data wf {F} false atom).val = G := by
    have absent := of_decide_eq_false (generalCutOutputAtomEquiv data wf {F} false atom).property
    rcases exhaustive (generalCutOutputAtomEquiv data wf {F} false atom).val with first | second
    · exact False.elim (absent (Finset.mem_singleton.mpr first))
    · exact second
  have nativeKind : target.incidence.atomKind atom = data.incidence.atomKind G := by
    rw [generalCutOutput_atomKind]
    change data.incidence.atomKind (generalCutOutputAtomEquiv data wf {F} false atom).val = _
    rw [atG]
  have sameInput : (p G).incomingPhasePair middle.1 = (fixedP atom).incomingPhasePair seed.1 := by
    rw [bottomPairChart_symm_incoming]
    exact (middle_incoming data wf F G different exhaustive p slot bond bondForm uniqueBond
      firstBond secondBond noEmpty (freeP freeAtom) (chart originalFixed) freeState).trans samePair.symm
  have sameLocal : (p G).definition73RawAtomPhaseTimeKernel epsilon middle =
      (fixedP atom).definition73RawAtomPhaseTimeKernel epsilon seed := by
    rw [(p G).definition73RawAtomPhaseTimeKernel_apply,
      (fixedP atom).definition73RawAtomPhaseTimeKernel_apply, nativeKind, sameInput]
  have hreader : Measurable reader :=
    (measurable_generalCutJointOutputState data wf {F}).comp
      (measurable_generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic {F} d)
  have hupdate : Measurable (fun output => (p G).updateAllEdgePhaseTimeState middle output) :=
    (p G).measurable_updateAllEdgePhaseTimeState.comp (measurable_const.prodMk measurable_id)
  have hnative : Measurable (fun output => (fixedP atom).updateAllEdgePhaseTimeState seed output) :=
    (fixedP atom).measurable_updateAllEdgePhaseTimeState.comp (measurable_const.prodMk measurable_id)
  rw [fiber (copied originalFixed freeState), (p G).definition73RawAtomStateKernel_apply,
    (fixedP atom).definition73RawAtomStateKernel_apply,
    Measure.map_map hreader hupdate, Measure.map_map measurable_prodMk_left hnative, sameLocal]
  congr 1
  funext output
  have decode := outgoing_mixed_joint_middle_update data wf F G different exhaustive p slot bond
    bondForm uniqueBond firstBond secondBond noEmpty freeAtom atom (chart originalFixed) freeState cutoff output
  change reader ((p G).updateAllEdgePhaseTimeState middle output) = _ at decode
  rw [← samePair] at decode
  exact decode

end
end Boltzmann.HardSphere
