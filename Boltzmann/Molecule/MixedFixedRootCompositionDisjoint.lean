module

public import Boltzmann.Molecule.MixedFixedRootCompositionSteps
public import Boltzmann.Molecule.Definition814GeneralCutOutputBoundaryKernels

/-!
# The isolated leaf law: a cut meeting no maximal ov-segment on both sides

Locked arXiv:2408.07818v3, Definition 8.3 and Proposition 8.14 (printed
pp. 68–73) in the degenerate case where no maximal ov-segment contains atoms
on both sides of the cut: then no bond is broken, no end is created, and the
fixed output carries no copied end. The parent's normalized full source is
the product of the two outputs' normalized full sources.

The proof uses only the original raw bottom-boundary laws and their exact
Dirac/zero characterization:
* every original edge is untouched, so the whole cut is the original
  molecule with renamed edges and the cut phase reader is a bijection;
* the regular-contact sets correspond exactly (both ordered phase pairs and
  the signed clock), so at EVERY original bottom tuple the whole-cut raw law
  at the transported bottom is the image of the original raw law;
* the whole-cut raw law splits into the two output raw laws
  (`lintegral_generalCutRawBottomBoundaryKernel_joint`), and the original
  bottom volume is the product of the two output bottom volumes.

Not claimed: any law for a cut that breaks a bond or an ov-segment, any
fixed-root (Section 14.3) source, or any estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open RawIncidence.OvSegment.GeneralCutLinePath
open GeneralCutOutputKernelComposition GeneralCutOutputBoundaryKernels GeneralCutRawStateRecovery
open GeneralCutOutputScheduleAlignment MoleculeData.GeneralCutOutputFactors
open ActualProfileCutTree ActualNativeFreeSpine
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

section Unaffected

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)

theorem untouched_of_unaffected
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (edge : data.incidence.Edge) :
    ¬ OriginalEdgeAffected wf.linePathWellFormed selection edge :=
  fun affected => unaffected.false ⟨data.incidence.maximalOvSegmentOf edge, affected.2⟩

theorem portUntouched_of_unaffected
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (port : data.incidence.Port) :
    ¬ OriginalPortAffected wf.linePathWellFormed selection port :=
  fun affected => unaffected.false
    ⟨data.incidence.maximalOvSegmentOf (data.incidence.portEdge port), affected.2⟩

/-- Without an affected class every whole-cut edge is a renamed original edge. -/
def unaffectedEdgeEquiv
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) :
    data.incidence.Edge ≃ (Whole).Edge where
  toFun edge := generalCutEdgeNaming hp ha selection
    (Sum.inl ⟨edge, untouched_of_unaffected data wf selection unaffected edge⟩)
  invFun target := Sum.elim (fun untouched => untouched.val)
    (fun block => (unaffected.false block.1).elim)
    ((generalCutEdgeNaming hp ha selection).symm target)
  left_inv edge := by
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
  right_inv target := by
    obtain ⟨entry, rfl⟩ := (generalCutEdgeNaming hp ha selection).surjective target
    rcases entry with untouched | block
    · simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    · exact (unaffected.false block.1).elim

theorem phaseReader_unaffectedEdgeEquiv
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) (d : ℕ)
    (phases : Definition73AllEdgePhaseConfiguration d data.incidence) (edge : data.incidence.Edge) :
    generalCutPhaseReader hp ha selection d phases
        (unaffectedEdgeEquiv data wf selection unaffected edge) = phases edge :=
  generalCutPhaseReader_named_untouched hp ha selection d phases
    ⟨edge, untouched_of_unaffected data wf selection unaffected edge⟩

theorem edgeForm_unaffectedEdgeEquiv
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (edge : data.incidence.Edge) :
    (Whole).edgeForm (unaffectedEdgeEquiv data wf selection unaffected edge) =
      data.incidence.edgeForm edge :=
  generalCutRaw_edgeForm_named hp ha selection
    (Sum.inl ⟨edge, untouched_of_unaffected data wf selection unaffected edge⟩)

theorem portEdge_unaffected
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (port : data.incidence.Port) :
    (Whole).portEdge port =
      unaffectedEdgeEquiv data wf selection unaffected (data.incidence.portEdge port) :=
  generalCutRaw_portEdge_untouched hp ha selection port
    (portUntouched_of_unaffected data wf selection unaffected port)

theorem isBottomEnd_unaffectedEdgeEquiv
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (edge : data.incidence.Edge) :
    (Whole).IsBottomEnd (unaffectedEdgeEquiv data wf selection unaffected edge) ↔
      data.incidence.IsBottomEnd edge := by
  have ports : ∀ port : data.incidence.Port,
      (Whole).portEdge port = unaffectedEdgeEquiv data wf selection unaffected edge ↔
        data.incidence.portEdge port = edge := by
    intro port
    rw [portEdge_unaffected data wf selection unaffected port]
    exact (unaffectedEdgeEquiv data wf selection unaffected).injective.eq_iff
  have sides : ∀ port : data.incidence.Port,
      (Whole).portSide port = data.incidence.portSide port := fun _ => rfl
  simp only [RawIncidence.IsBottomEnd, RawIncidence.bottomEndEdges,
    RawIncidence.mem_endEdgesOnSide, RawIncidence.mem_endEdges, RawIncidence.mem_portsOfEdge,
    edgeForm_unaffectedEdgeEquiv data wf selection unaffected edge, ports, sides]
  exact Iff.rfl

/-- The inverse of the cut phase reader on an unaffected cut. -/
def unaffectedInverseState
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Whole)) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  (fun edge => state.1 (unaffectedEdgeEquiv data wf selection unaffected edge), state.2)

theorem originalState_unaffectedInverseState
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Whole)) :
    generalCutOriginalState hp ha selection
        (unaffectedInverseState data wf selection unaffected d state) = state := by
  refine Prod.ext ?_ rfl
  funext target
  obtain ⟨edge, rfl⟩ := (unaffectedEdgeEquiv data wf selection unaffected).surjective target
  exact phaseReader_unaffectedEdgeEquiv data wf selection unaffected d _ edge

/-- Regular contact of an original state and of its whole-cut reading are
the same condition: both ordered phase pairs and the signed clock agree. -/
theorem regularContact_unaffected_iff
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (atom : data.incidence.Atom) :
    generalCutOriginalState hp ha selection state ∈
        (generalCutOriginalBranchPresentationFamily hp ha selection presentations
          atom).definition73RegularContactStateSet epsilon ↔
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
  have pairs := generalCutOriginalBranchPresentation_phasePairs hp ha selection
    (presentations atom) state.1 (fun edgeClass => (unaffected.false edgeClass).elim)
  simp only [RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet,
    Set.mem_ofPred_eq]
  simp only [generalCutOriginalBranchPresentationFamily, generalCutOriginalState]
  rw [pairs.1, pairs.2]
  rfl

theorem transportedBottom_eq_of_bottom
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hbottom : definition73BottomEndPhaseRestriction state.1 = bottom) :
    definition73BottomEndPhaseRestriction (generalCutOriginalState hp ha selection state).1 =
      generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom) := by
  funext target
  obtain ⟨target, isBottom⟩ := target
  obtain ⟨edge, rfl⟩ := (unaffectedEdgeEquiv data wf selection unaffected).surjective target
  have original : data.incidence.IsBottomEnd edge :=
    (isBottomEnd_unaffectedEdgeEquiv data wf selection unaffected edge).mp isBottom
  change generalCutPhaseReader hp ha selection d state.1
      (unaffectedEdgeEquiv data wf selection unaffected edge) =
    generalCutPhaseReader hp ha selection d (definition73BottomSeed bottom).1
      (unaffectedEdgeEquiv data wf selection unaffected edge)
  rw [phaseReader_unaffectedEdgeEquiv, phaseReader_unaffectedEdgeEquiv]
  have stored := congrFun hbottom ⟨edge, original⟩
  change state.1 edge = bottom ⟨edge, original⟩ at stored
  rw [stored, definition73BottomSeed_bottom bottom ⟨edge, original⟩]

theorem inverseBottom_eq
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d (Whole))
    (hbottom : definition73BottomEndPhaseRestriction state.1 =
      generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom)) :
    definition73BottomEndPhaseRestriction
        (unaffectedInverseState data wf selection unaffected d state).1 = bottom := by
  funext target
  obtain ⟨edge, isBottom⟩ := target
  have whole : (Whole).IsBottomEnd (unaffectedEdgeEquiv data wf selection unaffected edge) :=
    (isBottomEnd_unaffectedEdgeEquiv data wf selection unaffected edge).mpr isBottom
  have stored := congrFun hbottom ⟨_, whole⟩
  change state.1 (unaffectedEdgeEquiv data wf selection unaffected edge) =
    generalCutPhaseReader hp ha selection d (definition73BottomSeed bottom).1
      (unaffectedEdgeEquiv data wf selection unaffected edge) at stored
  rw [phaseReader_unaffectedEdgeEquiv, definition73BottomSeed_bottom bottom ⟨edge, isBottom⟩]
    at stored
  exact stored

/-- At EVERY original bottom tuple the whole-cut raw law at the transported
bottom is the image of the original raw law under the cut reader. -/
theorem rawBottomKernel_unaffected
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) {d : ℕ} (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    (TerminalCutSchedule.originalRankWholeCutSchedule data wf selection
        schedule).definition73RawBottomBoundaryKernel
        (generalCutOriginalBranchPresentationFamily hp ha selection presentations) epsilon
        (generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom)) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (generalCutOriginalState hp ha selection) := by
  by_cases realized : ∃ state : Definition73AllEdgeRealAssociatedVariables d data.incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, hbottom, hregular⟩ := realized
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact hp presentations
        epsilon bottom state hbottom hregular,
      Measure.map_dirac' (measurable_generalCutOriginalState hp ha selection d)]
    exact RawIncidence.Definition73AtomLinearization.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      _ (generalCutIncidence_linePathWellFormed hp ha selection) _ epsilon _ _
      (transportedBottom_eq_of_bottom data wf selection unaffected bottom state hbottom)
      (fun atom => (regularContact_unaffected_iff data wf selection unaffected presentations
        epsilon state atom).mpr (hregular atom))
  · rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact hp presentations
        epsilon bottom realized, Measure.map_zero]
    apply RawIncidence.Definition73AtomLinearization.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      _ (generalCutIncidence_linePathWellFormed hp ha selection)
    rintro ⟨whole, hbottom, hregular⟩
    apply realized
    refine ⟨unaffectedInverseState data wf selection unaffected d whole,
      inverseBottom_eq data wf selection unaffected bottom whole hbottom, ?_⟩
    intro atom
    have contact := hregular atom
    rw [← originalState_unaffectedInverseState data wf selection unaffected d whole] at contact
    exact (regularContact_unaffected_iff data wf selection unaffected presentations epsilon
      _ atom).mp contact

end Unaffected

section Split

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Whole" => MoleculeData.incidence (generalCutData data wf selection)
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- Original bottom ends are the renamed whole-cut bottom ends. -/
def unaffectedBottomEquiv
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) :
    (Whole).BottomEnd ≃ data.incidence.BottomEnd :=
  Equiv.subtypeEquiv (unaffectedEdgeEquiv data wf selection unaffected).symm (fun target => by
    have same := isBottomEnd_unaffectedEdgeEquiv data wf selection unaffected
      ((unaffectedEdgeEquiv data wf selection unaffected).symm target)
    rw [Equiv.apply_symm_apply] at same
    exact same)

theorem outputComponent_false_iff (edge : (Whole).Edge) :
    (generalCutData data wf selection).EdgeInMoleculeComponents
        (generalCutOutputComponents data wf selection false) edge ↔
      ¬ (generalCutData data wf selection).EdgeInMoleculeComponents
        (generalCutOutputComponents data wf selection true) edge := by
  unfold MoleculeData.EdgeInMoleculeComponents
  rw [generalCutOutput_component_mem_iff, generalCutOutput_component_mem_iff]
  cases decide (GeneralCutEdgeFree data wf selection edge) <;> simp

/-- Whole-cut bottom ends are exactly the two outputs' bottom ends. -/
def outputBottomSum : (OutT).BottomEnd ⊕ (OutF).BottomEnd ≃ (Whole).BottomEnd :=
  (Equiv.sumCongr (generalCutOutputRealization data wf selection true).bottomEndEquiv.symm
      ((generalCutOutputRealization data wf selection false).bottomEndEquiv.symm.trans
        (Equiv.subtypeEquivRight
          (fun endEdge => outputComponent_false_iff data wf selection endEdge.1)))).trans
    (Equiv.sumCompl (fun endEdge : (Whole).BottomEnd =>
      (generalCutData data wf selection).EdgeInMoleculeComponents
        (generalCutOutputComponents data wf selection true) endEdge.1))

theorem outputBottomSum_inl (endEdge : (OutT).BottomEnd) :
    outputBottomSum data wf selection (Sum.inl endEdge) =
      generalCutOutputBottomEndDecoder data wf selection true endEdge := rfl

theorem outputBottomSum_inr (endEdge : (OutF).BottomEnd) :
    outputBottomSum data wf selection (Sum.inr endEdge) =
      generalCutOutputBottomEndDecoder data wf selection false endEdge := rfl

/-- The original bottom ends as the disjoint union of the output bottom ends. -/
def outputBottomOriginalEquiv
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) :
    (OutT).BottomEnd ⊕ (OutF).BottomEnd ≃ data.incidence.BottomEnd :=
  (outputBottomSum data wf selection).trans (unaffectedBottomEquiv data wf selection unaffected)

theorem transportedBottom_seed_apply
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence)
    (endEdge : (Whole).BottomEnd) :
    generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom) endEdge =
      bottom (unaffectedBottomEquiv data wf selection unaffected endEdge) := by
  obtain ⟨target, isBottom⟩ := endEdge
  obtain ⟨edge, rfl⟩ := (unaffectedEdgeEquiv data wf selection unaffected).surjective target
  have original : data.incidence.IsBottomEnd edge :=
    (isBottomEnd_unaffectedEdgeEquiv data wf selection unaffected edge).mp isBottom
  change generalCutPhaseReader hp ha selection d (definition73BottomSeed bottom).1
      (unaffectedEdgeEquiv data wf selection unaffected edge) = _
  rw [phaseReader_unaffectedEdgeEquiv, definition73BottomSeed_bottom bottom ⟨edge, original⟩]
  congr 1
  apply Subtype.ext
  change edge = (unaffectedEdgeEquiv data wf selection unaffected).symm
    (unaffectedEdgeEquiv data wf selection unaffected edge)
  rw [Equiv.symm_apply_apply]

theorem outputBottomConfiguration_true
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    generalCutOutputBottomConfiguration data wf selection true
        (generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom)) =
      fun endEdge => bottom
        (outputBottomOriginalEquiv data wf selection unaffected (Sum.inl endEdge)) := by
  funext endEdge
  exact transportedBottom_seed_apply data wf selection unaffected bottom _

theorem outputBottomConfiguration_false
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    generalCutOutputBottomConfiguration data wf selection false
        (generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom)) =
      fun endEdge => bottom
        (outputBottomOriginalEquiv data wf selection unaffected (Sum.inr endEdge)) := by
  funext endEdge
  exact transportedBottom_seed_apply data wf selection unaffected bottom _

/-- The original bottom volume is the product of the two output volumes. -/
theorem measurePreserving_outputBottomSplit
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) (d : ℕ) :
    MeasurePreserving
      (fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
        (((fun endEdge => bottom
            (outputBottomOriginalEquiv data wf selection unaffected (Sum.inl endEdge))) :
            Definition73BottomEndPhaseConfiguration d (OutT)),
          ((fun endEdge => bottom
            (outputBottomOriginalEquiv data wf selection unaffected (Sum.inr endEdge))) :
            Definition73BottomEndPhaseConfiguration d (OutF))))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      ((volume : Measure (Definition73BottomEndPhaseConfiguration d (OutT))).prod
        (volume : Measure (Definition73BottomEndPhaseConfiguration d (OutF)))) := by
  have first := (measurePreserving_piCongrLeft
    (fun _ : data.incidence.BottomEnd => (volume : Measure (PhasePoint d)))
    (outputBottomOriginalEquiv data wf selection unaffected)).symm
  have first' : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.BottomEnd => PhasePoint d)
        (outputBottomOriginalEquiv data wf selection unaffected)).symm
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))
      (@Measure.pi ((OutT).BottomEnd ⊕ (OutF).BottomEnd) (fun _ => PhasePoint d)
        (instFintypeSum _ _) (fun _ => inferInstance)
        (fun _ => (volume : Measure (PhasePoint d)))) := by
    convert first using 2
    all_goals rfl
  have second := measurePreserving_sumPiEquivProdPi
    (X := fun _ : (OutT).BottomEnd ⊕ (OutF).BottomEnd => PhasePoint d)
    (fun _ => (volume : Measure (PhasePoint d)))
  convert second.comp first' using 1
  · funext bottom
    rfl
  · rfl

end Split

section Law

variable (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)

local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "OutT" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "OutF" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- **The isolated source identity.** For a cut meeting no maximal
ov-segment on both sides, the parent's full regular source is the free
output's full source followed by the fixed output's OWN full source, with
the complete parent state recovered before the SAME test. -/
theorem lintegral_actualSource_unaffected
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection))
    (d : ℕ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂actualSource data wf d epsilon) =
      ∫⁻ state, ∫⁻ child, Q (recoverOriginalCutPair data wf selection d (state, child))
        ∂actualSource (generalCutOutputData data wf selection false)
          (generalCutOutputData_wellFormed data wf selection false) d epsilon
        ∂actualSource (generalCutOutputData data wf selection true)
          (generalCutOutputData_wellFormed data wf selection true) d epsilon := by
  let S := TerminalCutSchedule.originalRankWholeCutSchedule data wf selection (canonicalSchedule wf)
  let W := generalCutOriginalBranchPresentationFamily hp ha selection (canonicalFamily wf)
  let freeSchedule := generalCutOutputSchedule data wf selection true S
  let fixedSchedule := generalCutOutputSchedule data wf selection false S
  let freeFamily := generalCutOutputBranchPresentationFamily data wf selection true W
  let fixedFamily := generalCutOutputBranchPresentationFamily data wf selection false W
  let freeK := freeSchedule.definition73RawBottomBoundaryKernel (d := d) freeFamily epsilon
  let fixedK := fixedSchedule.definition73RawBottomBoundaryKernel (d := d) fixedFamily epsilon
  letI : IsSFiniteKernel freeK :=
    freeSchedule.isSFiniteKernel_definition73RawBottomBoundaryKernel freeFamily epsilon
  letI : IsSFiniteKernel fixedK :=
    fixedSchedule.isSFiniteKernel_definition73RawBottomBoundaryKernel fixedFamily epsilon
  let freeSource := freeSchedule.definition73ScheduledRegularJointMeasure (d := d) freeFamily epsilon
  let fixedSource := fixedSchedule.definition73ScheduledRegularJointMeasure (d := d) fixedFamily epsilon
  letI : SFinite freeSource :=
    freeSchedule.sFinite_definition73ScheduledRegularJointMeasure freeFamily epsilon
  letI : SFinite fixedSource :=
    fixedSchedule.sFinite_definition73ScheduledRegularJointMeasure fixedFamily epsilon
  let G : Definition73AllEdgeRealAssociatedVariables d (OutT) ×
      Definition73AllEdgeRealAssociatedVariables d (OutF) → ℝ≥0∞ :=
    fun pair => Q (recoverOriginalCutPair data wf selection d pair)
  have hG : Measurable G := hQ.comp (measurable_recoverOriginalCutPair data wf selection d)
  let H : Definition73BottomEndPhaseConfiguration d (OutT) ×
      Definition73BottomEndPhaseConfiguration d (OutF) → ℝ≥0∞ :=
    fun bottoms => ∫⁻ free, ∫⁻ fixed, G (free, fixed) ∂fixedK bottoms.2 ∂freeK bottoms.1
  have hH : Measurable H := by
    have same : H = fun bottoms => ∫⁻ pair, G pair ∂(freeK ∥ₖ fixedK) bottoms := by
      funext bottoms
      rw [Kernel.parallelComp_apply, lintegral_prod _ hG.aemeasurable]
    rw [same]
    exact hG.lintegral_kernel
  let split := fun bottom : Definition73BottomEndPhaseConfiguration d data.incidence =>
    (((fun endEdge => bottom
        (outputBottomOriginalEquiv data wf selection unaffected (Sum.inl endEdge))) :
        Definition73BottomEndPhaseConfiguration d (OutT)),
      ((fun endEdge => bottom
        (outputBottomOriginalEquiv data wf selection unaffected (Sum.inr endEdge))) :
        Definition73BottomEndPhaseConfiguration d (OutF)))
  have fiber : ∀ bottom : Definition73BottomEndPhaseConfiguration d data.incidence,
      (∫⁻ state, Q state ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel
        (canonicalFamily wf) epsilon bottom) = H (split bottom) := by
    intro bottom
    calc (∫⁻ state, Q state ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel
          (canonicalFamily wf) epsilon bottom)
        = ∫⁻ state, G (generalCutJointOutputState data wf selection
            (generalCutOriginalState hp ha selection state))
            ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel
              (canonicalFamily wf) epsilon bottom := by
          apply lintegral_congr
          intro state
          simp only [G, recoverOriginalCutPair_read]
      _ = ∫⁻ whole, G (generalCutJointOutputState data wf selection whole)
            ∂((canonicalSchedule wf).definition73RawBottomBoundaryKernel
              (canonicalFamily wf) epsilon bottom).map (generalCutOriginalState hp ha selection) :=
          (lintegral_map (hG.comp (measurable_generalCutJointOutputState data wf selection))
            (measurable_generalCutOriginalState hp ha selection d)).symm
      _ = ∫⁻ whole, G (generalCutJointOutputState data wf selection whole)
            ∂S.definition73RawBottomBoundaryKernel W epsilon
              (generalCutTransportedBottom hp ha selection d (definition73BottomSeed bottom)) := by
          rw [rawBottomKernel_unaffected data wf selection unaffected (canonicalSchedule wf)
            (canonicalFamily wf) epsilon bottom]
          rfl
      _ = H (split bottom) := by
          rw [lintegral_generalCutRawBottomBoundaryKernel_joint data wf selection S W epsilon _ hG,
            outputBottomConfiguration_true data wf selection unaffected bottom,
            outputBottomConfiguration_false data wf selection unaffected bottom]
  have inner : ∀ free : Definition73AllEdgeRealAssociatedVariables d (OutT),
      (∫⁻ bottom, ∫⁻ fixed, G (free, fixed) ∂fixedK bottom
        ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (OutF)))) =
        ∫⁻ fixed, G (free, fixed) ∂fixedSource := fun free =>
    (RawIncidence.Definition73AtomLinearization.lintegral_definition73ScheduledRegularJointMeasure fixedSchedule fixedFamily epsilon
      (hG.comp measurable_prodMk_left)).symm
  have swapMeasurable : ∀ bottom : Definition73BottomEndPhaseConfiguration d (OutT),
      AEMeasurable (Function.uncurry fun (fixedBottom : Definition73BottomEndPhaseConfiguration d (OutF))
          (free : Definition73AllEdgeRealAssociatedVariables d (OutT)) =>
            ∫⁻ fixed, G (free, fixed) ∂fixedK fixedBottom)
        ((volume : Measure (Definition73BottomEndPhaseConfiguration d (OutF))).prod
          (freeK bottom)) := by
    intro bottom
    let lifted : Kernel (Definition73BottomEndPhaseConfiguration d (OutF) ×
        Definition73AllEdgeRealAssociatedVariables d (OutT))
        (Definition73AllEdgeRealAssociatedVariables d (OutF)) :=
      fixedK.comap Prod.fst measurable_fst
    letI : IsSFiniteKernel lifted := by dsimp only [lifted]; infer_instance
    have body : Measurable (fun point : (Definition73BottomEndPhaseConfiguration d (OutF) ×
        Definition73AllEdgeRealAssociatedVariables d (OutT)) ×
        Definition73AllEdgeRealAssociatedVariables d (OutF) => G (point.1.2, point.2)) :=
      hG.comp (measurable_fst.snd.prodMk measurable_snd)
    have integral := body.lintegral_kernel_prod_right' (κ := lifted)
    simp only [lifted, Kernel.comap_apply] at integral
    exact integral.aemeasurable
  have outerMeasurable : Measurable (fun free : Definition73AllEdgeRealAssociatedVariables d (OutT) =>
      ∫⁻ fixed, G (free, fixed) ∂fixedSource) :=
    hG.lintegral_prod_right'
  have freeChoice : freeSource = actualSource (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true) d epsilon :=
    freeSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule (generalCutOutputData_wellFormed data wf selection true))
      (generalCutOutputData_wellFormed data wf selection true).linePathWellFormed freeFamily
      (canonicalFamily (generalCutOutputData_wellFormed data wf selection true)) epsilon
  have fixedChoice : fixedSource = actualSource (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false) d epsilon :=
    fixedSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
      (canonicalSchedule (generalCutOutputData_wellFormed data wf selection false))
      (generalCutOutputData_wellFormed data wf selection false).linePathWellFormed fixedFamily
      (canonicalFamily (generalCutOutputData_wellFormed data wf selection false)) epsilon
  calc (∫⁻ state, Q state ∂actualSource data wf d epsilon)
      = ∫⁻ bottom, ∫⁻ state, Q state ∂(canonicalSchedule wf).definition73RawBottomBoundaryKernel
          (canonicalFamily wf) epsilon bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
        RawIncidence.Definition73AtomLinearization.lintegral_definition73ScheduledRegularJointMeasure
          (canonicalSchedule wf)
          (canonicalFamily wf) epsilon hQ
    _ = ∫⁻ bottom, H (split bottom)
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
        lintegral_congr fiber
    _ = ∫⁻ bottoms, H bottoms
          ∂((volume : Measure (Definition73BottomEndPhaseConfiguration d (OutT))).prod
            (volume : Measure (Definition73BottomEndPhaseConfiguration d (OutF)))) :=
        (measurePreserving_outputBottomSplit data wf selection unaffected d).lintegral_comp hH
    _ = ∫⁻ freeBottom, ∫⁻ fixedBottom, H (freeBottom, fixedBottom)
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (OutF)))
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (OutT))) :=
        lintegral_prod _ hH.aemeasurable
    _ = ∫⁻ freeBottom, ∫⁻ free, ∫⁻ fixedBottom, ∫⁻ fixed, G (free, fixed) ∂fixedK fixedBottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (OutF)))
          ∂freeK freeBottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (OutT))) := by
        apply lintegral_congr
        intro freeBottom
        exact lintegral_lintegral_swap (swapMeasurable freeBottom)
    _ = ∫⁻ freeBottom, ∫⁻ free, ∫⁻ fixed, G (free, fixed) ∂fixedSource ∂freeK freeBottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d (OutT))) := by
        apply lintegral_congr
        intro freeBottom
        apply lintegral_congr
        intro free
        exact inner free
    _ = ∫⁻ free, ∫⁻ fixed, G (free, fixed) ∂fixedSource ∂freeSource :=
        (RawIncidence.Definition73AtomLinearization.lintegral_definition73ScheduledRegularJointMeasure freeSchedule freeFamily epsilon
          outerMeasurable).symm
    _ = _ := by
        simp only [freeChoice, fixedChoice, G]

/-- **The isolated leaf law** (new kind `KeptStep.isolated`). -/
theorem keptStepLaw_isolated
    (unaffected : IsEmpty (AffectedOriginalClass wf.linePathWellFormed selection)) :
    KeptStepLaw (KeptStep.isolated (wf := wf) selection unaffected) := by
  apply keptStepLaw_of_source
  intro full d _ epsilon _ Q hQ
  rw [lintegral_actualSource_unaffected data wf selection unaffected d epsilon hQ]
  apply lintegral_congr
  intro state
  change _ = ∫⁻ output, Q output ∂recoveredStepKernel data wf selection full d
    (isolatedKernel (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false) d epsilon) state
  rw [lintegral_recoveredStepKernel data wf selection full d _ state hQ]
  rfl

end Law

end

end Boltzmann.Molecule.MixedFixedRootComposition
