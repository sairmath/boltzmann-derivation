module

public import Boltzmann.Molecule.MixedFixedRootCompositionDisjoint
public import Boltzmann.Molecule.MixedFixedRootCompositionTwoC
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBReadback
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges
public import Boltzmann.Estimates.TwoParticle

/-!
# The terminal product mass: the first block times the empty ends

Locked arXiv:2408.07818v3, Proposition 9.1(3)–(4), (9.6)–(9.9) (printed
pp. 75–77), the per-molecule bounds (9.78) (p. 89), Definition 9.4(2b)
(p. 83) and the normalization (7.6) (p. 65).

The terminal remainder of the extended fold carries the first block of the
plan and every empty end of the leaf target. This module splits its
normalized actual source along the cut that SELECTS NO ATOM: every atom (and
every non-empty edge) goes to the fixed output, every empty edge to the
free output.

* `empty_selection_unaffected`: the cut selecting no atom meets no maximal
  ov-segment on both sides, so `lintegral_actualSource_unaffected`
  applies to it.
* `normalized_actualSource_cut_event` (any unaffected cut of a full
  molecule): the normalized source mass of the event "fixed reading in
  `E_fixed` and free reading in `E_free`" is the product of the two normalized
  output masses. The epsilon factor splits by
  `generalCutOutput_associatedEpsilonFactor_mul`.
* Molecules without atoms: every edge is an empty end
  (`emptyEnd_of_isEmpty_atom`), the actual source is the bottom volume
  pushed to the seed, and the normalized mass of a phase box is exactly
  `(ε^{-(d-1)} · |B_X| · |B_V|) ^ #edges`
  (`normalized_actualSource_emptyBox_of_isEmpty_atom`): the literal (9.8)
  of each empty end, with its own `ε^{-(d-1)}` (Definition 9.4(2b)).
* `empty_selection_free_edgeCount`: the free output of the empty selection
  has exactly `#ee` edges, the empty ends of the cut molecule.
* `normalized_empty_selection_event_le`: for a full molecule, the normalized
  source mass of "fixed reading in `E_piece`, every empty edge in the
  logarithmic phase box" is at most
  `m · (ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1}) ^ #ee` when the normalized fixed
  mass of `E_piece` is at most `m`. The fixed output keeps its collision
  constraints: `E_piece` is measured by its OWN actual source.

Nonclaims: no prefix, no fold, no goodness classification and no rate. The
gain of an initially linked empty end (Proposition 9.2(3)) is not produced:
it needs the initial-link factor (9.18) as a weight.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualTerminalEmptyEndMassB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualNativeFreeSpine GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open scoped ENNReal

noncomputable section

/-! ## The cut that selects no atom -/

section EmptySelection

/-- **The cut selecting no atom is unaffected**: an affected maximal class
needs a selected incident atom. -/
theorem empty_selection_unaffected (data : MoleculeData) (wf : data.WellFormed) :
    IsEmpty (AffectedOriginalClass wf.linePathWellFormed (∅ : Finset data.incidence.Atom)) :=
  ⟨fun edgeClass => by
    obtain ⟨⟨_, _, selected⟩, _⟩ := edgeClass.property
    exact Finset.notMem_empty _ selected⟩

/-- The free output of the empty selection has no atom. -/
theorem empty_selection_free_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed) :
    IsEmpty (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence.Atom :=
  ⟨fun atom => by
    have selected := (generalCutOutputAtomEquiv data wf ∅ true atom).property
    simp at selected⟩

/-- The fixed output of the empty selection has all the atoms. -/
theorem empty_selection_fixed_atomCount (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence.atomCount =
      data.incidence.atomCount := by
  have total := MoleculeData.GeneralCutOutputNormalization.generalCutOutput_atomCount_add
    data wf (∅ : Finset data.incidence.Atom)
  have zero : (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
      true).incidence.atomCount = 0 := by
    letI := empty_selection_free_isEmpty_atom data wf
    simpa only [Identity.card] using (Fintype.card_eq_zero (α :=
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence.Atom))
  omega

end EmptySelection

/-! ## Molecules without atoms -/

section NoAtom

/-- **Without atoms every edge is an empty end**: a bond has two ports and a
nonempty end one, and there is no port without an atom. -/
theorem emptyEnd_of_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed)
    [IsEmpty data.incidence.Atom] (edge : data.incidence.Edge) :
    data.incidence.edgeForm edge = .emptyEnd := by
  have noPorts : data.incidence.portsOfEdge edge = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro port _
    exact isEmptyElim (data.incidence.portAtom port)
  cases form : data.incidence.edgeForm edge with
  | bond =>
      have twoPorts := wf.bondsHaveTwoPorts edge form
      rw [noPorts, Finset.card_empty] at twoPorts
      omega
  | nonemptyEnd status =>
      have onePort := wf.nonemptyEndsHaveOnePort edge status form
      rw [noPorts, Finset.card_empty] at onePort
      omega
  | emptyEnd => rfl

/-- Without atoms every edge is a bottom end. -/
theorem isBottomEnd_of_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed)
    [IsEmpty data.incidence.Atom] (edge : data.incidence.Edge) :
    data.incidence.IsBottomEnd edge :=
  data.incidence.isBottomEnd_of_emptyEnd (emptyEnd_of_isEmpty_atom data wf edge)

/-- Without atoms the empty-end count is the edge count. -/
theorem emptyEndCount_of_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed)
    [IsEmpty data.incidence.Atom] :
    RawIncidence.GoodnessContext.emptyEndCount data.incidence = data.incidence.edgeCount := by
  unfold RawIncidence.GoodnessContext.emptyEndCount
  rw [Finset.filter_true_of_mem (fun edge _ => emptyEnd_of_isEmpty_atom data wf edge)]
  change (Finset.univ : Finset data.incidence.Edge).card = _
  rw [Finset.card_univ, Identity.card]

-- copy of the private rawBottomBoundaryKernel_eq_dirac in Definition91ActualEmptyEndSource
private theorem rawBottomBoundaryKernel_eq_dirac {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (zero : M.atomCount = 0) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      Measure.dirac (definition73BottomSeed bottom) := by
  have atoms : List.ofFn schedule.atomAt = [] := by
    calc
      _ = List.ofFn (fun index : Fin 0 =>
          schedule.atomAt (Fin.cast zero.symm index)) :=
        List.ofFn_congr zero schedule.atomAt
      _ = [] := by simp only [List.ofFn_zero]
  rw [schedule.definition73RawBottomBoundaryKernel_apply, atoms]
  simp only [List.map_nil, definition73ForwardKernelComposition_nil, Kernel.id_apply]

/-- The phase box of all edges: position within `rX` of the center and
speed at most `rV`. -/
def emptyBoxEvent {d : ℕ} {M : RawIncidence} (center : M.Edge → Position d) (rX rV : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d M) :=
  {state | ∀ edge : M.Edge, ‖(state.1 edge).1 - center edge‖ ≤ rX ∧ ‖(state.1 edge).2‖ ≤ rV}

theorem measurableSet_emptyBoxEvent {d : ℕ} {M : RawIncidence} (center : M.Edge → Position d)
    (rX rV : ℝ) : MeasurableSet (emptyBoxEvent center rX rV) := by
  show MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
    ∀ edge : M.Edge, ‖(state.1 edge).1 - center edge‖ ≤ rX ∧ ‖(state.1 edge).2‖ ≤ rV}
  rw [← Set.iInter_ofPred]
  refine MeasurableSet.iInter fun edge => ?_
  refine MeasurableSet.inter ?_ ?_
  · show MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 edge).1 - center edge‖ ≤ rX}
    exact measurableSet_le (by fun_prop) measurable_const
  · show MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M |
      ‖(state.1 edge).2‖ ≤ rV}
    exact measurableSet_le (by fun_prop) measurable_const

/-- **The source of a molecule without atoms** gives a phase box the product
of its edge volumes: the raw kernel is the Dirac mass at the seed of the
bottom tuple, and every edge is a bottom end. -/
theorem actualSource_emptyBox_of_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed)
    [IsEmpty data.incidence.Atom] (d : ℕ) (epsilon : ℝ)
    (center : data.incidence.Edge → Position d) (rX rV : ℝ) :
    actualSource data wf d epsilon (emptyBoxEvent center rX rV) =
      ∏ edge : data.incidence.Edge,
        (volume : Measure (Position d)) (Metric.closedBall (center edge) rX) *
          (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV) := by
  have zero : data.incidence.atomCount = 0 := by
    simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Atom))
  have allBottom := isBottomEnd_of_isEmpty_atom data wf
  let box : data.incidence.BottomEnd → Set (PhasePoint d) := fun bottom =>
    Metric.closedBall (center bottom.1) rX ×ˢ Metric.closedBall (0 : Velocity d) rV
  have measurableBox : ∀ bottom, MeasurableSet (box bottom) := fun _ =>
    measurableSet_closedBall.prod measurableSet_closedBall
  have hS := measurableSet_emptyBoxEvent (d := d) center rX rV
  have seedRead (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
      (emptyBoxEvent center rX rV).indicator 1 (definition73BottomSeed bottom) =
        (Set.univ.pi box).indicator (1 : Definition73BottomEndPhaseConfiguration d
          data.incidence → ℝ≥0∞) bottom := by
    have member : definition73BottomSeed bottom ∈ emptyBoxEvent center rX rV ↔
        bottom ∈ Set.univ.pi box := by
      simp only [emptyBoxEvent, Set.mem_ofPred_eq, Set.mem_univ_pi, box, Set.mem_prod,
        Metric.mem_closedBall, dist_eq_norm, sub_zero]
      constructor
      · intro inside edge
        have read := definition73BottomSeed_bottom bottom edge
        rw [← read]
        exact inside edge.1
      · intro inside edge
        have read := definition73BottomSeed_bottom bottom ⟨edge, allBottom edge⟩
        rw [read]
        exact inside ⟨edge, allBottom edge⟩
    by_cases inside : bottom ∈ Set.univ.pi box
    · rw [Set.indicator_of_mem inside, Set.indicator_of_mem (member.mpr inside)]
      rfl
    · rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem (fun h => inside (member.mp h))]
  rw [← lintegral_indicator_one hS]
  unfold actualSource
  rw [(canonicalSchedule wf).lintegral_definition73ScheduledRegularJointMeasure (canonicalFamily wf)
    epsilon (measurable_one.indicator hS)]
  have fiber : ∀ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
      (∫⁻ state, (emptyBoxEvent center rX rV).indicator 1 state
        ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel (canonicalFamily wf) epsilon
          bottom) =
        (Set.univ.pi box).indicator (1 : Definition73BottomEndPhaseConfiguration d
          data.incidence → ℝ≥0∞) bottom := by
    intro bottom
    rw [rawBottomBoundaryKernel_eq_dirac (canonicalSchedule wf) (canonicalFamily wf) zero epsilon
      bottom, lintegral_dirac' _ (measurable_one.indicator hS)]
    exact seedRead bottom
  have sameFintype : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [lintegral_congr fiber, lintegral_indicator_one (MeasurableSet.univ_pi measurableBox),
    sameFintype, MeasureTheory.volume_pi, Measure.pi_pi]
  refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv allBottom) _ _ fun bottom => ?_
  rw [phasePoint_volume_eq_prod, Measure.prod_prod]
  rfl

/-- **The epsilon factor of a molecule without atoms** is `ε^{-(d-1)}` per
edge: every edge is an empty end, hence a star edge, and there is no atom. -/
theorem associatedEpsilonFactor_of_isEmpty_atom (data : MoleculeData) (wf : data.WellFormed)
    [IsEmpty data.incidence.Atom] (d : ℕ) (hd : 1 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    definition73AssociatedEpsilonFactor d data.incidence epsilon =
      (epsilon ^ (-((d : ℝ) - 1))) ^ data.incidence.edgeCount := by
  have stars : data.incidence.starEdges = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro edge
    rw [RawIncidence.mem_starEdges]
    exact Or.inr (Or.inr (emptyEnd_of_isEmpty_atom data wf edge))
  have atoms : data.incidence.atomNumber = 0 := by
    rw [RawIncidence.atomNumber_eq_atomCount]
    simpa only [Identity.card] using (Fintype.card_eq_zero (α := data.incidence.Atom))
  unfold definition73AssociatedEpsilonFactor definition73AssociatedEpsilonExponent
  rw [stars, atoms, Finset.card_univ, Identity.card, ← Real.rpow_intCast,
    ← Real.rpow_natCast, ← Real.rpow_mul he.le]
  congr 1
  push_cast [Nat.cast_sub hd]
  ring

/-- **The normalized phase-box mass of a molecule without atoms**: the
literal (9.8) of each empty end, `ε^{-(d-1)}` times the two ball volumes,
once per edge. -/
theorem normalized_actualSource_emptyBox_of_isEmpty_atom (data : MoleculeData)
    (wf : data.WellFormed) [IsEmpty data.incidence.Atom] (d : ℕ) (hd : 1 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (center : data.incidence.Edge → Position d) (rX rV : ℝ) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        actualSource data wf d epsilon (emptyBoxEvent center rX rV) =
      (ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1))) *
        ((volume : Measure (Position d)) (Metric.closedBall (0 : Position d) rX) *
          (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) rV))) ^
        data.incidence.edgeCount := by
  rw [associatedEpsilonFactor_of_isEmpty_atom data wf d hd he,
    actualSource_emptyBox_of_isEmpty_atom data wf d epsilon center rX rV,
    ENNReal.ofReal_pow (Real.rpow_nonneg he.le _)]
  simp_rw [Measure.addHaar_closedBall_center]
  rw [Finset.prod_const, Finset.card_univ, Identity.card, ← mul_pow]

end NoAtom

/-! ## The edges of the free output of the empty selection -/

section FreeEdges

/-- **The free output of the empty selection has exactly the empty ends of
the cut molecule as edges.** -/
theorem empty_selection_free_edgeCount (data : MoleculeData) (wf : data.WellFormed) :
    (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true).incidence.edgeCount =
      RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  letI := empty_selection_free_isEmpty_atom data wf
  have card (M : RawIncidence) : RawIncidence.GoodnessContext.emptyEndCount M =
      Fintype.card {edge : M.Edge // M.edgeForm edge = .emptyEnd} := by
    unfold RawIncidence.GoodnessContext.emptyEndCount
    rw [Fintype.card_subtype]
    rfl
  rw [← emptyEndCount_of_isEmpty_atom (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
    true) (generalCutOutputData_wellFormed data wf ∅ true), card, card]
  exact Fintype.card_congr (ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf ∅)

end FreeEdges

/-! ## The product of the two normalized output masses -/

section Product

-- copy of the private isolated_output_readback in Section92ActualCanonicalCThreeNativeEvent
private theorem isolated_output_readback
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (AffectedOriginalClass path.linePathWellFormed selection))
    (dimension : ℕ)
    (pair : Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection true).incidence ×
      Definition73AllEdgeRealAssociatedVariables dimension
        (generalCutOutputData M path selection false).incidence) :
    generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection
        (recoverOriginalCutPair M path selection dimension pair)) = pair := by
  let whole := MixedFixedRootComposition.wholeOf M path selection pair
  let original := MixedFixedRootComposition.unaffectedInverseState M path selection
    unaffected dimension whole
  have inverse := MixedFixedRootComposition.originalState_unaffectedInverseState M path
    selection unaffected dimension whole
  have outputs : generalCutJointOutputState M path selection
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection original) =
        pair := by
    rw [inverse]
    exact Prod.ext (MixedFixedRootComposition.outputState_wholeOf_true M path selection pair)
      (MixedFixedRootComposition.outputState_wholeOf_false M path selection pair)
  have recover := recoverOriginalCutPair_read M path selection dimension original
  rw [outputs] at recover
  rw [recover]
  exact outputs

/-- **The normalized source mass of a product event of an unaffected cut** of
a full molecule is the product of the two normalized output masses: the
parent's source is the free output's source followed by the fixed output's
own source (`lintegral_actualSource_unaffected`), the recovered state reads
back both outputs, and the epsilon factor splits. -/
theorem normalized_actualSource_cut_event (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (selection : Finset data.incidence.Atom)
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (Efixed : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection false).incidence))
    (Efree : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence))
    (measurableFixed : MeasurableSet Efixed) (measurableFree : MeasurableSet Efree) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        actualSource data wf d epsilon
          (MixedFixedRootComposition.ThirtyThreeB.leafReader data wf selection d ⁻¹' Efixed ∩
            ActualNativeKeptFreeReadback.freeReader data wf selection d ⁻¹' Efree) =
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf selection true).incidence epsilon) *
        actualSource (generalCutOutputData data wf selection true)
          (generalCutOutputData_wellFormed data wf selection true) d epsilon Efree) *
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData data wf selection false).incidence epsilon) *
        actualSource (generalCutOutputData data wf selection false)
          (generalCutOutputData_wellFormed data wf selection false) d epsilon Efixed) := by
  let E := MixedFixedRootComposition.ThirtyThreeB.leafReader data wf selection d ⁻¹' Efixed ∩
    ActualNativeKeptFreeReadback.freeReader data wf selection d ⁻¹' Efree
  have measurableE : MeasurableSet E :=
    ((MixedFixedRootComposition.ThirtyThreeB.measurable_leafReader data wf selection d)
      measurableFixed).inter
      ((ActualNativeKeptFreeReadback.measurable_freeReader data wf selection d) measurableFree)
  let freeSource := actualSource (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true) d epsilon
  let fixedSource := actualSource (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false) d epsilon
  have point : ∀ free child,
      E.indicator (1 : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
          (recoverOriginalCutPair data wf selection d (free, child)) =
        Efree.indicator 1 free * Efixed.indicator 1 child := by
    intro free child
    have fixedRead : MixedFixedRootComposition.ThirtyThreeB.leafReader data wf selection d
        (recoverOriginalCutPair data wf selection d (free, child)) = child :=
      congrArg Prod.snd (isolated_output_readback data wf selection unaffected d (free, child))
    have freeRead : ActualNativeKeptFreeReadback.freeReader data wf selection d
        (recoverOriginalCutPair data wf selection d (free, child)) = free :=
      ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf selection d full (free, child)
    by_cases inFree : free ∈ Efree <;> by_cases inFixed : child ∈ Efixed
    · have member : recoverOriginalCutPair data wf selection d (free, child) ∈ E :=
        ⟨by simpa only [Set.mem_preimage, fixedRead] using inFixed,
          by simpa only [Set.mem_preimage, freeRead] using inFree⟩
      rw [Set.indicator_of_mem member, Set.indicator_of_mem inFree, Set.indicator_of_mem inFixed]
      simp
    · have outside : recoverOriginalCutPair data wf selection d (free, child) ∉ E := by
        rintro ⟨inside, -⟩
        exact inFixed (by simpa only [Set.mem_preimage, fixedRead] using inside)
      rw [Set.indicator_of_notMem outside, Set.indicator_of_notMem inFixed, mul_zero]
    · have outside : recoverOriginalCutPair data wf selection d (free, child) ∉ E := by
        rintro ⟨-, inside⟩
        exact inFree (by simpa only [Set.mem_preimage, freeRead] using inside)
      rw [Set.indicator_of_notMem outside, Set.indicator_of_notMem inFree, zero_mul]
    · have outside : recoverOriginalCutPair data wf selection d (free, child) ∉ E := by
        rintro ⟨-, inside⟩
        exact inFree (by simpa only [Set.mem_preimage, freeRead] using inside)
      rw [Set.indicator_of_notMem outside, Set.indicator_of_notMem inFree, zero_mul]
  have mass : actualSource data wf d epsilon E = freeSource Efree * fixedSource Efixed := by
    rw [← lintegral_indicator_one measurableE,
      MixedFixedRootComposition.lintegral_actualSource_unaffected data wf selection unaffected d
        epsilon (measurable_one.indicator measurableE)]
    simp_rw [point]
    calc
      (∫⁻ free, ∫⁻ child, Efree.indicator 1 free * Efixed.indicator 1 child ∂fixedSource
          ∂freeSource) =
          ∫⁻ free, Efree.indicator 1 free * fixedSource Efixed ∂freeSource := by
        apply lintegral_congr
        intro free
        rw [lintegral_const_mul _ (measurable_one.indicator measurableFixed),
          lintegral_indicator_one measurableFixed]
      _ = freeSource Efree * fixedSource Efixed := by
        rw [lintegral_mul_const _ (measurable_one.indicator measurableFree),
          lintegral_indicator_one measurableFree]
  have factor := MoleculeData.GeneralCutOutputNormalization.generalCutOutput_associatedEpsilonFactor_mul
    data wf selection d he.ne'
  have freeNonnegative : 0 ≤ definition73AssociatedEpsilonFactor d
      (generalCutOutputData data wf selection true).incidence epsilon :=
    zpow_nonneg he.le _
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
    actualSource data wf d epsilon E = _
  rw [mass, ← factor, ENNReal.ofReal_mul freeNonnegative]
  ring

end Product

/-! ## The empty-selection event of a full molecule -/

section Terminal

/-- The threshold of the empty-end box, fixed by `d`. -/
def emptyThreshold (d : ℕ) : ℝ :=
  max 1 ((Estimates.euclideanBallVolumeConstant d).toReal ^ 2)

/-- The logarithmic exponent of one empty end. -/
def emptyEndLogExponent (d : ℕ) (Cx Cv : ℝ) : ℝ :=
  (d : ℝ) * (Cx + Cv) + 1

/-- The (9.78) bound of one empty end on the logarithmic box:
`ε^{-(d-1)} · |log ε|^{d(Cx+Cv)+1}`. -/
def emptyEndMass (d : ℕ) (epsilon Cx Cv : ℝ) : ℝ :=
  epsilon ^ (-((d : ℝ) - 1)) * |Real.log epsilon| ^ emptyEndLogExponent d Cx Cv

theorem emptyEndMass_nonneg (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon) (Cx Cv : ℝ) :
    0 ≤ emptyEndMass d epsilon Cx Cv :=
  mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Below the threshold, `|log ε|` dominates the threshold. -/
theorem le_abs_log_of_le_exp {epsilon C : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-C)) : C ≤ |Real.log epsilon| := by
  have logarithm : Real.log epsilon ≤ -C := (Real.log_le_iff_le_exp he).mpr small
  exact (by linarith : C ≤ -Real.log epsilon).trans (neg_le_abs _)

/-- **One empty end on the logarithmic box** costs at most
`ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1}`: the two ball volumes are
`c_d^2 |log ε|^{d(Cx+Cv)}` and `c_d^2 ≤ |log ε|` below the threshold. -/
theorem empty_end_box_le (d : ℕ) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-(emptyThreshold d))) (Cx Cv : ℝ) :
    ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1))) *
        ((volume : Measure (Position d))
            (Metric.closedBall (0 : Position d) (|Real.log epsilon| ^ Cx)) *
          (volume : Measure (Velocity d))
            (Metric.closedBall (0 : Velocity d) (|Real.log epsilon| ^ Cv))) ≤
      ENNReal.ofReal (emptyEndMass d epsilon Cx Cv) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  set L := |Real.log epsilon| with LDef
  have thresholdLe : emptyThreshold d ≤ L := le_abs_log_of_le_exp he small
  have oneLeL : (1 : ℝ) ≤ L := (le_max_left _ _).trans thresholdLe
  have positiveL : 0 < L := zero_lt_one.trans_le oneLeL
  set b := (Estimates.euclideanBallVolumeConstant d).toReal with bDef
  have bNonnegative : 0 ≤ b := ENNReal.toReal_nonneg
  have bSquare : b ^ 2 ≤ L := (le_max_right _ _).trans thresholdLe
  have constant : Estimates.euclideanBallVolumeConstant d = ENNReal.ofReal b := by
    rw [bDef, ENNReal.ofReal_toReal]
    unfold Estimates.euclideanBallVolumeConstant
    exact ENNReal.ofReal_ne_top
  have ball (r : ℝ) (hr : 0 ≤ r) : (volume : Measure (Position d))
      (Metric.closedBall (0 : Position d) r) = ENNReal.ofReal (r ^ d * b) := by
    rw [EuclideanSpace.volume_closedBall (Fin d), Fintype.card_fin]
    change ENNReal.ofReal r ^ d * Estimates.euclideanBallVolumeConstant d = _
    rw [constant, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d)]
  have powerX : 0 ≤ L ^ Cx := Real.rpow_nonneg positiveL.le Cx
  have powerV : 0 ≤ L ^ Cv := Real.rpow_nonneg positiveL.le Cv
  have epsilonPower : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg he.le _
  rw [ball _ powerX]
  change ENNReal.ofReal (epsilon ^ (-((d : ℝ) - 1))) *
    (ENNReal.ofReal ((L ^ Cx) ^ d * b) *
      (volume : Measure (Position d)) (Metric.closedBall (0 : Position d) (L ^ Cv))) ≤ _
  rw [ball _ powerV, ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg powerX d) bNonnegative),
    ← ENNReal.ofReal_mul epsilonPower]
  apply ENNReal.ofReal_le_ofReal
  unfold emptyEndMass emptyEndLogExponent
  rw [← LDef]
  have product : (L ^ Cx) ^ d * b * ((L ^ Cv) ^ d * b) = L ^ ((d : ℝ) * (Cx + Cv)) * b ^ 2 := by
    rw [← Real.rpow_mul_natCast positiveL.le, ← Real.rpow_mul_natCast positiveL.le]
    have split : L ^ ((d : ℝ) * (Cx + Cv)) = L ^ (Cx * (d : ℝ)) * L ^ (Cv * (d : ℝ)) := by
      rw [← Real.rpow_add positiveL]
      congr 1
      ring
    rw [split]
    ring
  rw [product, Real.rpow_add_one positiveL.ne']
  apply mul_le_mul_of_nonneg_left _ epsilonPower
  exact mul_le_mul_of_nonneg_left bSquare (Real.rpow_nonneg positiveL.le _)

/-- **The normalized mass of the empty-selection event of a full molecule.**
Split along the cut selecting no atom: the fixed output (every atom, with its
collision constraints) carries the event `E_piece`, measured by its OWN
source, with normalized mass at most `m`; every empty edge of the free
output lies in the logarithmic phase box around its center. The normalized
mass of the event is at most `m · (ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1}) ^ #ee`. -/
theorem normalized_empty_selection_event_le (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (d : ℕ) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ Real.exp (-(emptyThreshold d))) (Cx Cv : ℝ)
    (center : (generalCutOutputData data wf (∅ : Finset data.incidence.Atom)
      true).incidence.Edge → Position d)
    (Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence))
    (measurablePiece : MeasurableSet Epiece) (m : ℝ)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false).incidence epsilon) *
      actualSource (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) false)
        (generalCutOutputData_wellFormed data wf ∅ false) d epsilon Epiece ≤ ENNReal.ofReal m) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        actualSource data wf d epsilon
          (MixedFixedRootComposition.ThirtyThreeB.leafReader data wf
              (∅ : Finset data.incidence.Atom) d ⁻¹' Epiece ∩
            ActualNativeKeptFreeReadback.freeReader data wf (∅ : Finset data.incidence.Atom) d ⁻¹'
              emptyBoxEvent center (|Real.log epsilon| ^ Cx) (|Real.log epsilon| ^ Cv)) ≤
      ENNReal.ofReal (m * emptyEndMass d epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount data.incidence) := by
  letI := empty_selection_free_isEmpty_atom data wf
  rw [normalized_actualSource_cut_event data wf full ∅ (empty_selection_unaffected data wf) d he
    Epiece _ measurablePiece (measurableSet_emptyBoxEvent center _ _),
    normalized_actualSource_emptyBox_of_isEmpty_atom
      (generalCutOutputData data wf (∅ : Finset data.incidence.Atom) true)
      (generalCutOutputData_wellFormed data wf ∅ true) d hd he center _ _,
    empty_selection_free_edgeCount data wf]
  have emptyBound := empty_end_box_le d hd he small Cx Cv
  have nonnegative := emptyEndMass_nonneg d he Cx Cv
  calc
    _ ≤ ENNReal.ofReal (emptyEndMass d epsilon Cx Cv) ^
          RawIncidence.GoodnessContext.emptyEndCount data.incidence * ENNReal.ofReal m :=
      mul_le_mul' (pow_le_pow_left₀ zero_le emptyBound _) mass
    _ = ENNReal.ofReal (m * emptyEndMass d epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount data.incidence) := by
      rw [ENNReal.ofReal_mul' (pow_nonneg nonnegative _), ENNReal.ofReal_pow nonnegative,
        mul_comm]

end Terminal

end

end Boltzmann.Estimates.Section92ActualTerminalEmptyEndMassB
