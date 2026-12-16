module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Boltzmann.Estimates.Section92ActualOriginalPlusLogTubeRadius
public import Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadback
public import Boltzmann.Estimates.Section92ActualCoveredWeightedCanonicalThreeEvent
public import Boltzmann.Estimates.Section92CanonicalNormalCOriginalObservable
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBReadback
public import Boltzmann.Estimates.Prop1217ActualWitnessAnalyticEvents
public import Boltzmann.Estimates.ActualWordCanonicalPrefixPhysicalLayers
public import Boltzmann.Molecule.ActualCStepOriginalFlux
public import Boltzmann.Estimates.Section92ActualCanonicalOriginalHeadSpeed
public import Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussian
public import Boltzmann.Estimates.Section92ActualOriginalKeptSpeedAtoms
public import Boltzmann.Estimates.CollisionLocalizationIntegral
public import Boltzmann.Estimates.Section92ActualWordCanonicalPartnerBudget
public import Boltzmann.Molecule.Definition73RegularExtensionIntegral
public import Boltzmann.Molecule.Definition818FinitePiDensity
public import Boltzmann.Molecule.MixedFixedRootCompositionReorderKeptMass
public import Boltzmann.Estimates.Section92ActualOriginalNormalThreeGaussianInventory

/-!
# The actual canonical C-three head on its own native primitive law

The complete original test and its scalar remain inside the SAME lift.
The actual fixed/free readers of a recovered parent use the full copied
boundary of that current free state on the OWN retained native law.
No ambient almost-everywhere assertion is restricted to a fiber.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutRawStateRecovery ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputVolume
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutFreeFixedParameters MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates
open MixedFixedRootComposition ActualNormalCNativeState ActualTopCCopiedAnchor
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualNormalThreeAngularChart GeneralCutOutputKernelComposition
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition.Blocks MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open Section92ActualWordCanonicalThreeFrameReadback Section92ActualCanonicalPrefixJoint
open Section92ActualCoveredWeightedCanonicalThreeEvent ActualProfileCutTree.P818
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem same_q_lift_current_weight
    {Original Current : Type*}
    (Q : Original → ℝ≥0∞) (reader : Original → Current)
    (lift : (ℝ≥0∞ → Original → ℝ≥0∞) → ℝ≥0∞ → Current → ℝ≥0∞)
    (joint : ∀ H : ℝ≥0∞ → Current → Original → ℝ≥0∞,
      ∀ scalar current,
        lift (fun b original => Q original * H b (reader original) original) scalar current =
        lift (fun b original => Q original * H b current original) scalar current)
    (finiteMul : ∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar current,
      lift (fun b original => a * F b original) scalar current = a * lift F scalar current)
    (weight : Current → ℝ) (H : ℝ≥0∞ → Original → ℝ≥0∞)
    (scalar : ℝ≥0∞) (current : Current) :
    lift (fun b original => Q original *
      (H b original * ENNReal.ofReal (weight (reader original)))) scalar current =
      ENNReal.ofReal (weight current) *
        lift (fun b original => Q original * H b original) scalar current := by
  have replace := joint (fun b state original =>
    H b original * ENNReal.ofReal (weight state)) scalar current
  have order : (fun b original => Q original *
      (H b original * ENNReal.ofReal (weight current))) =
      (fun b original => ENNReal.ofReal (weight current) *
        (Q original * H b original)) := by
    funext b original
    ac_rfl
  exact replace.trans ((congrArg (fun F => lift F scalar current) order).trans
    (finiteMul (ENNReal.ofReal (weight current)) ENNReal.ofReal_ne_top
      (fun b original => Q original * H b original) scalar current))

private theorem current_flux_le_speed {M : RawIncidence} {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (raw : Definition73AllEdgeRealAssociatedVariables d M)
    (regular : ∀ atom, raw ∈
      (presentations atom).definition73RegularContactStateSet epsilon) (atom : M.Atom) :
    let pair := (presentations atom).incomingPhasePair raw.1
    definition73IncomingFlux epsilon (raw.2 atom, pair) ≤
      ENNReal.ofReal (1 + ‖pair.1.2 - pair.2.2‖) := by
  intro phases
  let pair : ℝ × (PhasePoint d × PhasePoint d) := (raw.2 atom, phases)
  have radius : ‖pair.2.1.1 - pair.2.2.1 +
      pair.1 • (pair.2.1.2 - pair.2.2.2)‖ = epsilon := (regular atom).2.1
  have unit := norm_definition73ContactNormal positive pair radius
  have innerBound : |⟪pair.2.1.2 - pair.2.2.2,
      definition73ContactNormal epsilon pair⟫_ℝ| ≤ ‖pair.2.1.2 - pair.2.2.2‖ := by
    simpa only [unit, mul_one] using abs_real_inner_le_norm
      (pair.2.1.2 - pair.2.2.2) (definition73ContactNormal epsilon pair)
  have negativeBound : -min (⟪pair.2.1.2 - pair.2.2.2,
      definition73ContactNormal epsilon pair⟫_ℝ) 0 ≤ ‖pair.2.1.2 - pair.2.2.2‖ := by
    rw [← max_neg_neg, neg_zero]
    exact max_le ((neg_le_abs _).trans innerBound) (norm_nonneg _)
  exact ENNReal.ofReal_le_ofReal
    (negativeBound.trans (le_add_of_nonneg_left zero_le_one))

variable (data : MoleculeData) (wf : data.WellFormed) (site : data.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "Free" => generalCutOutputData data wf S true
local notation "Fixed" => generalCutOutputData data wf S false

private theorem copied_child_flux_recovered_parent {d : ℕ}
    (full : data.IsFull) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge)
    (regular : ∀ atom, recoverOriginalCutPair data wf S d (free, child) ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (Fixed).incidence.Atom)
    (presentation : (Fixed).incidence.Definition73AtomBranchPresentation atom) :
    definition73IncomingFlux epsilon (child.2 atom, presentation.incomingPhasePair child.1) =
      definition73IncomingFlux epsilon
        ((recoverOriginalCutPair data wf S d (free, child)).2 site,
          (canonicalFamily wf site).incomingPhasePair
            (recoverOriginalCutPair data wf S d (free, child)).1) := by
  let parent := recoverOriginalCutPair data wf S d (free, child)
  let whole := RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginalState
    wf.linePathWellFormed wf.parentAcyclic S parent
  let presentations :=
    RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic S (canonicalFamily wf)
  let restriction := generalCutOutputRealization data wf S false
  have reader := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
  have flux := restriction.definition73IncomingFlux_pullback presentation
    (presentations (restriction.atomEquiv.symm atom).val) whole epsilon
  change definition73IncomingFlux epsilon
    ((ThirtyThreeB.leafReader data wf S d parent).2 atom,
      presentation.incomingPhasePair (ThirtyThreeB.leafReader data wf S d parent).1) = _ at flux
  rw [reader] at flux
  have diagonal := RawIncidence.OvSegment.GeneralCutRegularContactSupport.originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d
    (canonicalFamily wf) epsilon parent regular
  have original := RawIncidence.OvSegment.GeneralCutOriginalFactors.generalCutOriginal_incomingFlux
    wf.linePathWellFormed wf.parentAcyclic S (canonicalFamily wf) epsilon parent diagonal
      (generalCutOutputAtomEquiv data wf S false atom).val
  have siteRead := ActualNormalCFixedReadback.fixedAtom_original data wf site atom
  exact flux.trans (original.trans (by rw [siteRead]))

private theorem fixed_atomLayer_site
    (atom : (Fixed).incidence.Atom) :
    ((Fixed).layers.atomLayer atom).val = (data.layers.atomLayer site).val := by
  let restriction := generalCutOutputRealization data wf S false
  have read := congrArg Subtype.val
    (restriction.atomLayer_map (restriction.atomEquiv.symm atom))
  have same : ((Fixed).layers.atomLayer atom).val =
      (data.layers.atomLayer (generalCutOutputAtomEquiv data wf S false atom).val).val := by
    simpa only [Equiv.apply_symm_apply, AtomLayer.val_cast, generalCutData_atomLayer,
      generalCutOutputAtomEquiv_val] using read
  rw [ActualNormalCFixedReadback.fixedAtom_original data wf site atom] at same
  exact same

private theorem recovered_child_timeDomain_of_site_window {d : ℕ}
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (tau : PositiveLayerWidth)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (window : (recoverOriginalCutPair data wf S d (free, child)).2 site ∈ Set.Ioo
      ((((data.layers.atomLayer site).val : ℝ) - 1) * (tau.1 : ℝ))
      (((data.layers.atomLayer site).val : ℝ) * (tau.1 : ℝ))) :
    child.2 ∈ definition73RealAssociatedTimeDomain (Fixed).layers tau := by
  apply mem_definition73RealAssociatedTimeDomain_iff.mpr
  refine ⟨?_, ?_⟩
  · intro atom
    have time := Section92CanonicalNormalCOriginalObservable.recovered_original_site_time
      data wf site d free child atom
    have layer := fixed_atomLayer_site data wf site atom
    rw [time] at window
    simpa only [layer, Set.mem_Ioo] using window
  · intro parent child related
    exact False.elim ((generalCutOutputData_wellFormed data wf S false).parentAcyclic.parent_ne
      related (fixed_onlyAtom data wf site shape child parent))

private theorem bottom_native_readers
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (d : ℕ) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    ∀ᵐ child ∂retainedFixedBottomKernel
        (ActualNormalCNativeSource.nativeSchedule data wf site)
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedBottom data wf site full free),
      ActualNativeKeptFreeReadback.freeReader data wf S d
          (recoverOriginalCutPair data wf S d (free, child)) = free ∧
        ActualNormalCFixedReadback.actualFixedReader data wf site
          (recoverOriginalCutPair data wf S d (free, child)) = child := by
  filter_upwards [Section92CanonicalNormalCOriginalObservable.canonical_bottom_native_ae_fixed
    data wf site full kind shape schedule last d epsilon free] with child read
  have copied : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge := by
    intro edge
    exact congrFun read edge
  have fixed := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
  refine ⟨ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full
    (free, child), ?_⟩
  simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using fixed

private theorem top_native_readers
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (d : ℕ) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    ∀ᵐ child ∂retainedFixedTopKernel
        (ActualTopCFixedState.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedTop data wf site full free),
      ActualNativeKeptFreeReadback.freeReader data wf S d
          (recoverOriginalCutPair data wf S d (free, child)) = free ∧
        ActualNormalCFixedReadback.actualFixedReader data wf site
          (recoverOriginalCutPair data wf S d (free, child)) = child := by
  filter_upwards [Section92CanonicalNormalCOriginalObservable.canonical_top_native_ae_fixed
    data wf site full kind shape schedule first d epsilon free] with child read
  have copied : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge := by
    intro edge
    exact congrFun read edge
  have fixed := ThirtyThreeB.leafReader_recover data wf S full (free, child) copied
  refine ⟨ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full
    (free, child), ?_⟩
  simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using fixed

private theorem bottom_fixed_port
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (port : (Fixed).incidence.Port)
    (form : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge port) = .nonemptyEnd .fixed)
    (atom : (Fixed).incidence.Atom) :
    port = (nativePresentations data wf site full kind shape (canonicalFamily wf) atom).bottomPortAtSlot 0 := by
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  have member : (Fixed).incidence.portEdge port ∈ (Fixed).incidence.fixedEndEdges :=
    ((Fixed).incidence.mem_fixedEndEdges _).mpr form
  have same := (ActualNormalCNativeState.fixedShape data wf site full kind shape
    schedule last (canonicalFamily wf) atom _).mp member
  have owner : (Fixed).incidence.portAtom port = atom := fixed_onlyAtom data wf site shape atom ((Fixed).incidence.portAtom port)
  have firstOwner : (Fixed).incidence.portAtom (p.bottomPortAtSlot 0) = atom := by
    simpa only [RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot_zero] using
      (((Fixed).incidence.mem_bottomPortsAt atom p.bottomFirst).mp p.bottomFirst_mem).1
  exact (Fixed).incidence.portEdge_injOn_portsAtAtom
    (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
    (generalCutOutputData_wellFormed data wf S false).parentAcyclic atom
    (((Fixed).incidence.mem_portsAtAtom atom port).mpr owner)
    (((Fixed).incidence.mem_portsAtAtom atom (p.bottomPortAtSlot 0)).mpr firstOwner) same

private theorem top_fixed_port
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (port : (Fixed).incidence.Port)
    (form : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge port) = .nonemptyEnd .fixed)
    (atom : (Fixed).incidence.Atom) :
    port = (nativePresentations data wf site full kind shape (canonicalFamily wf) atom).topPortAtSlot 0 := by
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  have member : (Fixed).incidence.portEdge port ∈ (Fixed).incidence.fixedEndEdges :=
    ((Fixed).incidence.mem_fixedEndEdges _).mpr form
  have same := (ActualTopCNativeGeometry.fixedShape data wf site full kind shape
    schedule first (canonicalFamily wf) atom _).mp member
  have owner : (Fixed).incidence.portAtom port = atom := fixed_onlyAtom data wf site shape atom ((Fixed).incidence.portAtom port)
  have firstOwner : (Fixed).incidence.portAtom (p.topPortAtSlot 0) = atom := by
    simpa only [RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_zero] using
      (((Fixed).incidence.mem_topPortsAt atom p.topFirst).mp p.topFirst_mem).1
  exact (Fixed).incidence.portEdge_injOn_portsAtAtom
    (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
    (generalCutOutputData_wellFormed data wf S false).parentAcyclic atom
    (((Fixed).incidence.mem_portsAtAtom atom port).mpr owner)
    (((Fixed).incidence.mem_portsAtAtom atom (p.topPortAtSlot 0)).mpr firstOwner) same

private def framePortEvent {d : ℕ} (port : (Fixed).incidence.Port)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (r radius : ℝ) : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {current |
    let free := ActualNativeKeptFreeReadback.freeReader data wf S d current
    let child := ActualNormalCFixedReadback.actualFixedReader data wf site current
    ∀ atom : (Fixed).incidence.Atom,
      q1217ThreePortEvent atom port r radius
        ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0) child}

private def primitivePortEvent {d : ℕ} (atom : (Fixed).incidence.Atom)
    (port : (Fixed).incidence.Port) (r radius tstar : ℝ) (center : Position d) :
    Set (Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence) :=
  {child | |child.2 atom - tstar| ≤ r ∨
    child ∈ OriginalWeakVelocityEvent.event atom r ∨
    (∃ edge : (Fixed).incidence.Edge,
      edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
      edge ≠ (Fixed).incidence.portEdge port ∧ ‖(child.1 edge).1 - center‖ ≤ radius) ∨
    ∃ edge edge' : (Fixed).incidence.Edge,
      edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
      edge' ∈ (Fixed).incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
      ‖(child.1 edge).1 - (child.1 edge').1‖ ≤ radius}

private theorem recovered_port_event_lintegral_le {d : ℕ}
    (port : (Fixed).incidence.Port) (atom : (Fixed).incidence.Atom)
    (owner : (Fixed).incidence.portAtom port = atom)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (r radius : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (mu : Measure (Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence))
    (readers : ∀ᵐ child ∂mu,
      ActualNativeKeptFreeReadback.freeReader data wf S d
          (recoverOriginalCutPair data wf S d (free, child)) = free ∧
        ActualNormalCFixedReadback.actualFixedReader data wf site
          (recoverOriginalCutPair data wf S d (free, child)) = child)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) :
    (∫⁻ child, (framePortEvent data wf site port external r radius).indicator U
        (recoverOriginalCutPair data wf S d (free, child)) ∂mu) ≤
      ∫⁻ child, (primitivePortEvent data wf site atom port r radius
        ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0)).indicator
          (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ∂mu := by
  apply lintegral_mono_ae
  filter_upwards [readers] with child read
  by_cases member : recoverOriginalCutPair data wf S d (free, child) ∈
      framePortEvent data wf site port external r radius
  · have atAtom := member
    simp only [framePortEvent, Set.mem_ofPred_eq, read.1, read.2] at atAtom
    have primitive : child ∈ primitivePortEvent data wf site atom port r radius
        ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0) :=
      q1217_three_port_event_implies_C_event
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (generalCutOutputData_wellFormed data wf S false).parentAcyclic
        atom port owner r radius _ _ child (atAtom atom)
    rw [Set.indicator_of_mem member, Set.indicator_of_mem primitive]
  · rw [Set.indicator_of_notMem member]
    exact bot_le

private theorem bottom_head_primitive_lintegral_le {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (port : (Fixed).incidence.Port)
    (form : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge port) = .nonemptyEnd .fixed)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (epsilon r radius : ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableW : Measurable ((framePortEvent data wf site port external r radius).indicator U))
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
    let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    (∫⁻ original, (framePortEvent data wf site port external r radius).indicator U original
        ∂(KeptStep.normalC (wf := wf) site kind shape (Sum.inr ⟨schedule, last⟩)).kernel
          full d epsilon free) ≤
      ∫⁻ child, (ActualCompositeWeakEvent.event presentation r radius
        ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0)).indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child
          ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
            (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
            (copiedBottom data wf site full free) := by
  intro atom presentation
  rw [Section92CanonicalNormalCOriginalObservable.canonical_bottom_lintegral
    data wf site full kind shape schedule last d epsilon free _ measurableW]
  have comparison := recovered_port_event_lintegral_le data wf site port atom
    (fixed_onlyAtom data wf site shape atom ((Fixed).incidence.portAtom port)) external r radius free _
    (bottom_native_readers data wf site full kind shape schedule last d epsilon free) U
  have samePort := bottom_fixed_port data wf site full kind shape schedule last port form atom
  simpa only [primitivePortEvent, ActualCompositeWeakEvent.event, samePort,
    RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot] using comparison

private theorem top_head_primitive_lintegral_le {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (port : (Fixed).incidence.Port)
    (form : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge port) = .nonemptyEnd .fixed)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (epsilon r radius : ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableW : Measurable ((framePortEvent data wf site port external r radius).indicator U))
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt
      (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
    let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    (∫⁻ original, (framePortEvent data wf site port external r radius).indicator U original
        ∂(KeptStep.normalC (wf := wf) site kind shape (Sum.inl ⟨schedule, first⟩)).kernel
          full d epsilon free) ≤
      ∫⁻ child, {child | |child.2 atom - (external.map fun pair => free.2 pair.1).getD 0| ≤ r ∨
        child ∈ OriginalWeakVelocityEvent.event atom r ∨
        (∃ edge : (Fixed).incidence.Edge, edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
          edge ≠ presentation.topEdgeAtSlot 0 ∧
          ‖(child.1 edge).1 - (external.map fun pair =>
            (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0‖ ≤ radius) ∨
        ∃ edge edge' : (Fixed).incidence.Edge, edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
          edge' ∈ (Fixed).incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
          ‖(child.1 edge).1 - (child.1 edge').1‖ ≤ radius}.indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child
          ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
            (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
            (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
            (copiedTop data wf site full free) := by
  intro atom presentation
  rw [Section92CanonicalNormalCOriginalObservable.canonical_top_lintegral
    data wf site full kind shape schedule first d epsilon free _ measurableW]
  have comparison := recovered_port_event_lintegral_le data wf site port atom
    (fixed_onlyAtom data wf site shape atom ((Fixed).incidence.portAtom port)) external r radius free _
    (top_native_readers data wf site full kind shape schedule first d epsilon free) U
  have samePort := top_fixed_port data wf site full kind shape schedule first port form atom
  simpa only [primitivePortEvent, samePort,
    RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot] using comparison

/-- Keep the literal top/bottom primitive assertion local to its actual
source, so the large Output packet does not repeat its dependent kernel
conversions. This is a transparent abbreviation of the SAME restriction. -/
private def canonicalPrimitiveRestriction {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (port : (Fixed).incidence.Port)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (epsilon r radius : ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (c : ℝ≥0∞) : Prop :=
  match geometry with
  | Sum.inl ⟨schedule, first⟩ =>
    ∀ current : Definition73AllEdgeRealAssociatedVariables d (Free).incidence,
      let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt
        (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
      let presentation := nativePresentations data wf site full kind shape
        (canonicalFamily wf) atom
      c * (∫⁻ original, (framePortEvent data wf site port external r radius).indicator U original
        ∂(KeptStep.normalC (wf := wf) site kind shape
          (Sum.inl ⟨schedule, first⟩)).kernel full d epsilon current) ≤
        c * ∫⁻ child, {child |
          |child.2 atom - (external.map fun pair => current.2 pair.1).getD 0| ≤
            r ∨
          child ∈ OriginalWeakVelocityEvent.event atom r ∨
          (∃ edge : (Fixed).incidence.Edge, edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
            edge ≠ presentation.topEdgeAtSlot 0 ∧
            ‖(child.1 edge).1 - (external.map fun pair =>
              (current.1 ((Free).incidence.portEdge pair.2)).1).getD 0‖ ≤ radius) ∨
          ∃ edge edge' : (Fixed).incidence.Edge, edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
            edge' ∈ (Fixed).incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
            ‖(child.1 edge).1 - (child.1 edge').1‖ ≤ radius}.indicator
          (fun child => U (recoverOriginalCutPair data wf S d
            (current, child))) child
          ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
            (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
            (nativePresentations data wf site full kind shape (canonicalFamily wf))
            epsilon (copiedTop data wf site full current)
  | Sum.inr ⟨schedule, last⟩ =>
    ∀ current : Definition73AllEdgeRealAssociatedVariables d (Free).incidence,
      let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
        (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
      let presentation := nativePresentations data wf site full kind shape
        (canonicalFamily wf) atom
      c * (∫⁻ original, (framePortEvent data wf site port external r radius).indicator U original
        ∂(KeptStep.normalC (wf := wf) site kind shape
          (Sum.inr ⟨schedule, last⟩)).kernel full d epsilon current) ≤
        c * ∫⁻ child, (ActualCompositeWeakEvent.event presentation
          r radius
          ((external.map fun pair => current.2 pair.1).getD 0)
          ((external.map fun pair => (current.1 ((Free).incidence.portEdge pair.2)).1).getD 0)).indicator
          (fun child => U (recoverOriginalCutPair data wf S d
            (current, child))) child
          ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
            (nativePresentations data wf site full kind shape (canonicalFamily wf))
            epsilon (copiedBottom data wf site full current)

private theorem canonical_primitive_restriction {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (port : (Fixed).incidence.Port)
    (form : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge port) = .nonemptyEnd .fixed)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (epsilon r radius : ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableW : Measurable ((framePortEvent data wf site port external r radius).indicator U))
    (c : ℝ≥0∞) :
    canonicalPrimitiveRestriction data wf site full kind shape geometry port external
      epsilon r radius U c := by
  cases geometry with
  | inl first =>
      rcases first with ⟨schedule, first⟩
      dsimp only [canonicalPrimitiveRestriction]
      intro current
      exact mul_le_mul_right (top_head_primitive_lintegral_le data wf site full
        kind shape schedule first port form external epsilon r radius U measurableW current) c
  | inr last =>
      rcases last with ⟨schedule, last⟩
      dsimp only [canonicalPrimitiveRestriction]
      intro current
      exact mul_le_mul_right (bottom_head_primitive_lintegral_le data wf site full
        kind shape schedule last port form external epsilon r radius U measurableW current) c

private def copiedChildSet {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    Set (Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence) :=
  {child | definition73RestrictFixedPhase d (Fixed).incidence child.1 =
    copiedParameters data wf site full free}

private theorem measurableSet_copiedChildSet {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence) :
    MeasurableSet (copiedChildSet data wf site full free) :=
  measurableSet_eq_fun ((measurable_definition73RestrictFixedPhase d
    (Fixed).incidence).comp measurable_fst) measurable_const

private theorem recovered_fixed_of_copied {d : ℕ} (full : data.IsFull)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : child ∈ copiedChildSet data wf site full free) :
    ActualNormalCFixedReadback.actualFixedReader data wf site
      (recoverOriginalCutPair data wf S d (free, child)) = child := by
  have phases : ∀ edge : Definition73FixedEdge (Fixed).incidence,
      child.1 edge.val = copiedBoundary data wf S full d free edge := by
    intro edge
    exact congrFun copied edge
  have read := ThirtyThreeB.leafReader_recover data wf S full (free, child) phases
  simpa only [ThirtyThreeB.leafReader, ActualNormalCFixedReadback.actualFixedReader] using read

private theorem copied_test_flux_recovered_parent {d : ℕ}
    (full : data.IsFull) (epsilon : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (Fixed).incidence.Atom)
    (presentation : (Fixed).incidence.Definition73AtomBranchPresentation atom)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence) :
    let parent := recoverOriginalCutPair data wf S d (free, child)
    let test := (copiedChildSet data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    definition73IncomingFlux epsilon (child.2 atom, presentation.incomingPhasePair child.1) *
      test child =
      definition73IncomingFlux epsilon
        (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child := by
  intro parent test
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSet data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have originalNonzero : U parent ≠ 0 := by
      intro zeroOriginal
      exact nonzero ((Set.indicator_of_mem copied _).trans zeroOriginal)
    have copiedPhases : ∀ edge : Definition73FixedEdge (Fixed).incidence,
        child.1 edge.val = copiedBoundary data wf S full d free edge := by
      intro edge
      exact congrFun copied edge
    have flux := copied_child_flux_recovered_parent data wf site full epsilon free child
      copiedPhases (support parent originalNonzero) atom presentation
    exact congrArg (fun phi : ℝ≥0∞ => phi * test child) flux
  · rw [not_ne_iff.mp nonzero, mul_zero, mul_zero]

private def bottomAngularFirst
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount) :
    FixedBottomEdge (Fixed).incidence :=
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  ⟨⟨p.bottomEdgeAtSlot 0,
      (bottomShape data wf site full kind shape (canonicalFamily wf) atom _).mpr (Or.inl rfl)⟩,
    (fixedShape data wf site full kind shape schedule last (canonicalFamily wf) atom _).mpr rfl⟩

private def bottomAngularChild {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence :=
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  let fixed := copiedBottom data wf site full free
  let anchor := fixed (bottomAngularFirst data wf site full kind shape schedule last)
  let partner : PhasePoint d :=
    (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
      epsilon • (theta.2.1 : Velocity d), theta.2.2)
  let seed := definition73BottomSeed ((bottomSplit d (Fixed).incidence).symm
    (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  p.updateAllEdgePhaseTimeState seed
    (definition73SerialOutput ((Fixed).incidence.atomKind atom) epsilon
      (theta.1, (anchor, partner)), theta.1)

private theorem bottomAngularChild_coordinates {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let one := fixed_one data wf site shape
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast one.symm (0 : Fin 1))
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedBottom data wf site full free
      (bottomAngularFirst data wf site full kind shape schedule last)
    let partner : PhasePoint d :=
      (anchor.1 + theta.1 • (anchor.2 - theta.2.2) -
        epsilon • (theta.2.1 : Velocity d), theta.2.2)
    let child := bottomAngularChild data wf site full kind shape schedule last epsilon free theta
    p.incomingPhasePair child.1 = (anchor, partner) ∧ child.2 atom = theta.1 := by
  intro one atom p anchor partner child
  let fixed := copiedBottom data wf site full free
  let seed := definition73BottomSeed ((bottomSplit d (Fixed).incidence).symm
    (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  let firstEdge := bottomAngularFirst data wf site full kind shape schedule last
  have secondNotFixed : p.bottomEdgeAtSlot 1 ∉ (Fixed).incidence.fixedEndEdges := by
    intro member
    have same := (fixedShape data wf site full kind shape schedule last (canonicalFamily wf)
      atom _).mp member
    have slots : (1 : Fin 2) = 0 := p.bottomEdgeAtSlot_injective
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed same
    norm_num at slots
  let secondEdge : ComplementBottomEdge (Fixed).incidence :=
    ⟨⟨p.bottomEdgeAtSlot 1,
      (bottomShape data wf site full kind shape (canonicalFamily wf) atom _).mpr (Or.inr rfl)⟩,
      secondNotFixed⟩
  have firstSeed : seed.1 (p.bottomEdgeAtSlot 0) = anchor := by
    change (definition73BottomSeed _).1 firstEdge.1.val = fixed firstEdge
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun tuple : FixedBottomPhase d (Fixed).incidence ×
        ComplementBottomPhase d (Fixed).incidence => tuple.1 firstEdge)
      ((bottomSplit d (Fixed).incidence).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  have secondSeed : seed.1 (p.bottomEdgeAtSlot 1) = partner := by
    change (definition73BottomSeed _).1 secondEdge.1.val = partner
    rw [definition73BottomSeed_bottom]
    exact congrArg (fun tuple : FixedBottomPhase d (Fixed).incidence ×
        ComplementBottomPhase d (Fixed).incidence => tuple.2 secondEdge)
      ((bottomSplit d (Fixed).incidence).apply_symm_apply
        (fixed, fun _ : ComplementBottomEdge (Fixed).incidence => partner))
  have firstRead : child.1 (p.bottomEdgeAtSlot 0) = anchor := by
    change p.updateOutgoingAllEdgePhase _ _ (p.bottomEdgeAtSlot 0) = _
    rw [p.updateOutgoingAllEdgePhase_apply_bottomEnd
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed _ _
        (p.bottomEdgeAtSlot 0) firstEdge.1.property]
    exact firstSeed
  have secondRead : child.1 (p.bottomEdgeAtSlot 1) = partner := by
    change p.updateOutgoingAllEdgePhase _ _ (p.bottomEdgeAtSlot 1) = _
    rw [p.updateOutgoingAllEdgePhase_apply_bottomEnd
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed _ _
        (p.bottomEdgeAtSlot 1) secondEdge.1.property]
    exact secondSeed
  constructor
  · exact Prod.ext firstRead secondRead
  · exact p.updateAllEdgePhaseTimeState_time_self seed _

private theorem bottomAngularFlux_child {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let one := fixed_one data wf site shape
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast one.symm (0 : Fin 1))
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedBottom data wf site full free
      (bottomAngularFirst data wf site full kind shape schedule last)
    let child := bottomAngularChild data wf site full kind shape schedule last epsilon free theta
    definition73IncomingFlux epsilon (child.2 atom, p.incomingPhasePair child.1) =
      ENNReal.ofReal (-min (⟪anchor.2 - theta.2.2, (theta.2.1 : Velocity d)⟫_ℝ) 0) := by
  intro one atom p anchor child
  have coordinates := bottomAngularChild_coordinates data wf site full kind shape
    schedule last epsilon free theta
  rw [coordinates.2, coordinates.1]
  exact ActualCStepOriginalFlux.bottom_incomingFlux positive anchor theta

private def topAngularFirst
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0) :
    FixedTopEdge (Fixed).incidence :=
  let index : Fin (Fixed).incidence.atomCount :=
    ⟨0, by rw [fixed_one data wf site shape]; decide⟩
  ActualTopCNativeGeometry.firstFixedTop data wf site full kind shape schedule first
    (canonicalFamily wf) ((ActualTopCFixedState.nativeSchedule data wf site).atomAt index)

private def topAngularChild {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence :=
  let anchor := copiedTop data wf site full free
    (topAngularFirst data wf site full kind shape schedule first)
  let partner := ActualTopCAngularVariables.partner epsilon anchor theta
  ActualTopCFixedState.nativeDecode data wf site full kind shape schedule first
    (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site) free partner
    (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor, partner)))

private theorem topAngularFlux_child {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let index : Fin (Fixed).incidence.atomCount :=
      ⟨0, by rw [fixed_one data wf site shape]; decide⟩
    let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedTop data wf site full free
      (topAngularFirst data wf site full kind shape schedule first)
    let child := topAngularChild data wf site full kind shape schedule first epsilon free theta
    definition73IncomingFlux epsilon (child.2 atom, p.incomingPhasePair child.1) =
      ActualTopCAngularVariables.flux anchor theta := by
  intro index atom p anchor child
  have coordinates := ActualTopCFixedState.nativeDecode_coordinates data wf site full kind
    shape schedule first (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site)
      free (ActualTopCAngularVariables.partner epsilon anchor theta)
      (theta.1, definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)))
  have clock : child.2 atom = theta.1 := coordinates.2.2
  have incoming : p.incomingPhasePair child.1 =
      definition73SerialOutput .C epsilon
        (theta.1, (anchor, ActualTopCAngularVariables.partner epsilon anchor theta)) := coordinates.1
  rw [clock, incoming]
  exact ActualCStepOriginalFlux.top_incomingFlux positive anchor theta

private theorem bottom_copied_test_original_flux_integral {d : ℕ}
    (dimension : 0 < d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (measurableTest : Measurable ((copiedChildSet data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child))))) :
    let test := (copiedChildSet data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ child, test child ∂retainedFixedBottomKernel
        (ActualNormalCNativeSource.nativeSchedule data wf site)
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedBottom data wf site full free)) =
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        let child := bottomAngularChild data wf site full kind shape schedule last epsilon
          free (time, (omega, velocity))
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂volume ∂collisionSphereMeasure d := by
  intro test
  let one := fixed_one data wf site shape
  let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
    (Fin.cast one.symm (0 : Fin 1))
  let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  have angular := ActualOneFixedBottomAngular.lintegral_retainedFixedBottomKernel_normalized_angular
    dimension (ActualNormalCNativeSource.nativeSchedule data wf site)
    (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
    (nativePresentations data wf site full kind shape (canonicalFamily wf)) one
    (bottomShape data wf site full kind shape (canonicalFamily wf) atom)
    (fixedShape data wf site full kind shape schedule last (canonicalFamily wf) atom)
    positive (copiedBottom data wf site full free) measurableTest
  calc
    _ = ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        ENNReal.ofReal (-min (⟪(copiedBottom data wf site full free
          (bottomAngularFirst data wf site full kind shape schedule last)).2 - velocity,
          (omega : Velocity d)⟫_ℝ) 0) * test
            (bottomAngularChild data wf site full kind shape schedule last epsilon free
              (time, (omega, velocity))) ∂volume ∂collisionSphereMeasure d := angular
    _ = _ := by
      apply lintegral_congr
      intro time
      apply lintegral_congr
      intro omega
      apply lintegral_congr
      intro velocity
      let child := bottomAngularChild data wf site full kind shape schedule last epsilon free
        (time, (omega, velocity))
      have flux := bottomAngularFlux_child data wf site full kind shape schedule last epsilon
        positive free (time, (omega, velocity))
      rw [← flux]
      exact copied_test_flux_recovered_parent data wf site full epsilon free U support atom
        presentation child

private theorem top_copied_test_original_flux_integral {d : ℕ}
    (dimension : 0 < d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (measurableTest : Measurable ((copiedChildSet data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child))))) :
    let test := (copiedChildSet data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ child, test child ∂retainedFixedTopKernel
        (ActualTopCFixedState.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedTop data wf site full free)) =
      ∫⁻ theta,
        let child := topAngularChild data wf site full kind shape schedule first epsilon free theta
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂ActualNormalThreeAngularChart.angularMeasure d := by
  intro test
  let one := fixed_one data wf site shape
  let index : Fin (Fixed).incidence.atomCount := ⟨0, by rw [one]; decide⟩
  let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
  let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
  have angular := ActualTopCAngularVariables.lintegral_retainedFixedTopKernel_C_original_angular
    dimension (ActualTopCFixedState.nativeSchedule data wf site)
    (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
    (nativePresentations data wf site full kind shape (canonicalFamily wf)) one
    (ActualTopCNativeGeometry.topShape data wf site full kind shape (canonicalFamily wf) atom)
    (ActualTopCNativeGeometry.fixedShape data wf site full kind shape schedule first
      (canonicalFamily wf) atom) (fixed_kind data wf site kind atom)
    positive (copiedTop data wf site full free) measurableTest
  calc
    _ = ∫⁻ theta, ActualTopCAngularVariables.flux
        (copiedTop data wf site full free
          (topAngularFirst data wf site full kind shape schedule first)) theta *
        test (topAngularChild data wf site full kind shape schedule first epsilon free theta)
        ∂ActualNormalThreeAngularChart.angularMeasure d := angular
    _ = _ := by
      apply lintegral_congr
      intro theta
      let child := topAngularChild data wf site full kind shape schedule first epsilon free theta
      have flux := topAngularFlux_child data wf site full kind shape schedule first epsilon
        positive free theta
      rw [← flux]
      exact copied_test_flux_recovered_parent data wf site full epsilon free U support atom
        presentation child

private def canonicalCopiedAngularSource {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  let test := (copiedChildSet data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  match geometry with
  | Sum.inl first =>
      ∫⁻ theta,
        let child := topAngularChild data wf site full kind shape first.1 first.2 epsilon free theta
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂ActualNormalThreeAngularChart.angularMeasure d
  | Sum.inr last =>
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        let child := bottomAngularChild data wf site full kind shape last.1 last.2 epsilon free
          (time, (omega, velocity))
        let parent := recoverOriginalCutPair data wf S d (free, child)
        definition73IncomingFlux epsilon
          (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * test child
        ∂volume ∂collisionSphereMeasure d

private def canonicalCopiedAngularMass {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : ℝ≥0∞ :=
  let test := (copiedChildSet data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  match geometry with
  | Sum.inl first =>
      ∫⁻ theta, test (topAngularChild data wf site full kind shape first.1 first.2 epsilon free theta)
        ∂ActualNormalThreeAngularChart.angularMeasure d
  | Sum.inr last =>
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        test (bottomAngularChild data wf site full kind shape last.1 last.2 epsilon free
          (time, (omega, velocity))) ∂volume ∂collisionSphereMeasure d

private theorem canonical_copied_angular_le_mass {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U V : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (paid : ∀ current, definition73IncomingFlux epsilon
      (current.2 site, (canonicalFamily wf site).incomingPhasePair current.1) * U current ≤ V current) :
    canonicalCopiedAngularSource data wf site full kind shape geometry epsilon free U ≤
      canonicalCopiedAngularMass data wf site full kind shape geometry epsilon free V := by
  let parent := fun child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence =>
    recoverOriginalCutPair data wf S d (free, child)
  let copied := copiedChildSet data wf site full free
  have bound : ∀ child,
      definition73IncomingFlux epsilon
        ((parent child).2 site, (canonicalFamily wf site).incomingPhasePair (parent child).1) *
          copied.indicator (U ∘ parent) child ≤ copied.indicator (V ∘ parent) child := by
    intro child
    by_cases member : child ∈ copied
    · simpa only [Set.indicator_of_mem member, Function.comp_apply] using paid (parent child)
    · simp only [Set.indicator_of_notMem member, mul_zero, le_refl]
  cases geometry with
  | inl first =>
      dsimp only [canonicalCopiedAngularSource, canonicalCopiedAngularMass]
      apply lintegral_mono
      intro theta
      simpa only [parent, copied, Function.comp_def] using
        bound (topAngularChild data wf site full kind shape first.1 first.2 epsilon free theta)
  | inr last =>
      dsimp only [canonicalCopiedAngularSource, canonicalCopiedAngularMass]
      apply lintegral_mono
      intro time
      apply lintegral_mono
      intro omega
      apply lintegral_mono
      intro velocity
      simpa only [parent, copied, Function.comp_def] using
        bound (bottomAngularChild data wf site full kind shape
          last.1 last.2 epsilon free (time, (omega, velocity)))

private def canonicalCopiedPrimitiveSpeedPayment {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U V : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : Prop :=
  let law := match geometry with
    | Sum.inl _ => retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedTop data wf site full free)
    | Sum.inr _ => retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedBottom data wf site full free)
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ child, U (recoverOriginalCutPair data wf S d (free, child)) ∂law) ≤
    canonicalCopiedAngularMass data wf site full kind shape geometry epsilon free V

/-- The actual primitive source is only restricted to its own copied-boundary
consistency set. The corresponding indicator is one on this native law. -/
private def canonicalCopiedPhaseSource {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (centers : (Fixed).incidence.Edge → Position d)
    (radii : (Fixed).incidence.Edge → ℝ) (V : ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞) : Prop :=
  ∀ free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence,
    let law := match geometry with
      | Sum.inl _ => retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
          (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
          (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
          (copiedTop data wf site full free)
      | Sum.inr _ => retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
          (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
          (copiedBottom data wf site full free)
    let original := fun child => U (recoverOriginalCutPair data wf S d (free, child))
    let test := (copiedChildSet data wf site full free).indicator original
    Measurable test ∧
      (∀ child, test child ≠ 0 →
        child.2 ∈ definition73RealAssociatedTimeDomain (Fixed).layers tau ∧
        ∀ edge, ‖(child.1 edge).1 - centers edge‖ ≤ radii edge ∧
          ‖(child.1 edge).2‖ ≤ V) ∧
      (∀ event : Set (Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence),
        (∫⁻ child, event.indicator original child ∂law) =
          ∫⁻ child, event.indicator test child ∂law) ∧
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
        (∫⁻ child, original child ∂law) =
          canonicalCopiedAngularSource data wf site full kind shape geometry epsilon free U

private theorem canonical_copied_phase_source {d : ℕ}
    (dimension : 0 < d)
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon : ℝ) (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (centers : (Fixed).incidence.Edge → Position d)
    (radii : (Fixed).incidence.Edge → ℝ) (V : ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableU : Measurable U)
    (support : ∀ current, U current ≠ 0 →
      ∀ atom, current ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (clocks : ∀ free child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      child.2 ∈ definition73RealAssociatedTimeDomain (Fixed).layers tau)
    (boxes : ∀ current, U current ≠ 0 →
      let child := ActualNormalCFixedReadback.actualFixedReader data wf site current
      ∀ edge, ‖(child.1 edge).1 - centers edge‖ ≤ radii edge ∧
        ‖(child.1 edge).2‖ ≤ V) :
    canonicalCopiedPhaseSource data wf site full kind shape geometry epsilon tau centers radii V U := by
  intro free law original test
  have copiedAE : ∀ᵐ child ∂law, child ∈ copiedChildSet data wf site full free := by
    cases geometry with
    | inl first =>
      exact Section92CanonicalNormalCOriginalObservable.canonical_top_native_ae_fixed
        data wf site full kind shape first.1 first.2 d epsilon free
    | inr last =>
      exact Section92CanonicalNormalCOriginalObservable.canonical_bottom_native_ae_fixed
        data wf site full kind shape last.1 last.2 d epsilon free
  have originalMeasurable : Measurable original :=
    measurableU.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      ((measurable_const (a := free)).prodMk measurable_id))
  refine ⟨originalMeasurable.indicator (measurableSet_copiedChildSet data wf site full free), ?_, ?_, ?_⟩
  · intro child nonzero
    have copied : child ∈ copiedChildSet data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have rawNonzero : original child ≠ 0 := by
      intro zeroOriginal
      have same : test child = original child := Set.indicator_of_mem copied _
      exact nonzero (same.trans zeroOriginal)
    have read := recovered_fixed_of_copied data wf site full free child copied
    refine ⟨clocks free child rawNonzero, ?_⟩
    simpa only [read] using boxes (recoverOriginalCutPair data wf S d (free, child)) rawNonzero
  · intro event
    apply lintegral_congr_ae
    filter_upwards [copiedAE] with child copied
    have same : test child = original child := Set.indicator_of_mem copied _
    exact congrArg (fun value : ℝ≥0∞ => if child ∈ event then value else 0) same.symm
  · have sameIntegral : (∫⁻ child, original child ∂law) = ∫⁻ child, test child ∂law := by
      apply lintegral_congr_ae
      filter_upwards [copiedAE] with child copied
      exact (Set.indicator_of_mem copied _).symm
    rw [sameIntegral]
    cases geometry with
    | inl first =>
        exact top_copied_test_original_flux_integral data wf site dimension full kind shape
          first.1 first.2 epsilon positive free U support
            (originalMeasurable.indicator (measurableSet_copiedChildSet data wf site full free))
    | inr last =>
        exact bottom_copied_test_original_flux_integral data wf site dimension full kind shape
          last.1 last.2 epsilon positive free U support
            (originalMeasurable.indicator (measurableSet_copiedChildSet data wf site full free))

private theorem canonical_c_parent_gaussian_split {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon gamma : ℝ) (atom : (Fixed).incidence.Atom)
    (parent : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ a, parent ∈
      (canonicalFamily wf a).definition73RegularContactStateSet epsilon) :
    let freeState := ActualNativeKeptFreeReadback.freeReader data wf S d parent
    let child := generalCutOutputState data wf S false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S parent)
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2) =
      Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
        ‖(freeState.1 edge).2‖ ^ 2) *
      Real.exp (-gamma * ‖(child.1 (match geometry with
        | Sum.inl _ => p.topEdgeAtSlot 1
        | Sum.inr _ => p.bottomEdgeAtSlot 1)).2‖ ^ 2) := by
  intro freeState child p
  let fixed := definition73RestrictFixedPhase d data.incidence parent.1
  let star := (definition73RestrictStarPhase d data.incidence parent.1, parent.2)
  let chart := generalCutOutputRealAssociatedMeasurableEquiv data wf S d star
  let chartChild :=
    (definition73GlueFixedPhase d (Fixed).incidence
      (generalCutOutputFixedParameters data wf S d false
        (generalCutAnchoredParameters data wf S d fixed chart.1)) chart.2.1, chart.2.2)
  have glue : definition73GlueFixedPhase d data.incidence fixed star.1 = parent.1 := by
    have same := (definition73StarFixedPhaseMeasurableEquiv d data.incidence).apply_symm_apply
      parent.1
    rw [NonfullFixedCoordinateTransfer.starFixedPhaseMeasurableEquiv_symm_apply] at same
    exact same
  have fixedReader := generalCutAnchoredOutputState_eq_phaseReader data wf S d fixed star false
  rw [glue] at fixedReader
  have chartChildRead : chartChild = child := by
    have reader := fixedReader.symm
    dsimp only [generalCutOutputParameterizedState, generalCutOutputIntegratedInput] at reader
    rw [generalCutWholeOutputMeasurableEquiv_original] at reader
    exact reader
  have regularChild : ∀ atom, child ∈
      (nativePresentations data wf site full kind shape (canonicalFamily wf) atom).definition73RegularContactStateSet epsilon := by
    intro atom
    have inherited := (HardSphere.q1217_actual_cut_contact_iff data wf S
      (canonicalFamily wf) d epsilon fixed star).mp (by simpa only [glue] using regular)
    let family := generalCutOutputBranchPresentationFamily data wf S false
      (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed wf.parentAcyclic S
        (canonicalFamily wf))
    have contact : chartChild ∈ (family atom).definition73RegularContactStateSet epsilon := by
      simpa only [chartChild, chart, generalCutOutputParameterizedState,
        generalCutOutputIntegratedInput, generalCutWholeOutputMeasurableEquiv_original]
          using inherited false atom
    rw [chartChildRead] at contact
    rw [← RawIncidence.Definition73AtomBranchPresentation.definition73RegularContactStateSet_eq_of_presentation
      (generalCutOutputData_wellFormed data wf S false).linePathWellFormed (family atom)
      (nativePresentations data wf site full kind shape (canonicalFamily wf) atom) epsilon]
    exact contact
  have signed : ((∑ edge ∈ (Fixed).incidence.bottomEndEdges, ‖(child.1 edge).2‖ ^ 2) -
        ∑ edge ∈ (Fixed).incidence.fixedEndEdges, ‖(child.1 edge).2‖ ^ 2) =
      ‖(child.1 (match geometry with
        | Sum.inl _ => p.topEdgeAtSlot 1
        | Sum.inr _ => p.bottomEdgeAtSlot 1)).2‖ ^ 2 := by
    cases geometry with
    | inl first =>
        exact Section92ActualWordCanonicalPartnerBudget.canonical_top_signed_energy
          data wf site full kind shape first.1 first.2 epsilon atom child regularChild
    | inr last =>
        exact Section92ActualWordCanonicalPartnerBudget.canonical_bottom_signed_energy
          data wf site full kind shape last.1 last.2 atom child
  have energy := Section92ActualOriginalPrefixBottomEnergy.actual_cut_signed_end_energy_add
    data wf S d epsilon (canonicalFamily wf) parent regular
  have freeFull : (Free).incidence.fixedEndEdges = ∅ :=
    ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf S full
  have sourceFull : data.incidence.fixedEndEdges = ∅ := full
  dsimp only at energy
  simp only [freeFull, sourceFull, Finset.sum_empty, sub_zero] at energy
  rw [signed] at energy
  rw [← energy, mul_add, Real.exp_add]

/-- The exact Gaussian split uses the SAME copied child and free state
of the recovered canonical parent.  It is an identity before integration. -/
private theorem copied_c_parent_gaussian_split {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon gamma : ℝ) (atom : (Fixed).incidence.Atom)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence)
    (copied : child ∈ copiedChildSet data wf site full free)
    (regular : ∀ a, recoverOriginalCutPair data wf S d (free, child) ∈
      (canonicalFamily wf a).definition73RegularContactStateSet epsilon) :
    let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖((recoverOriginalCutPair data wf S d (free, child)).1 edge).2‖ ^ 2) =
      Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2) *
      Real.exp (-gamma * ‖(child.1 (match geometry with
        | Sum.inl _ => p.topEdgeAtSlot 1
        | Sum.inr _ => p.bottomEdgeAtSlot 1)).2‖ ^ 2) := by
  intro presentation
  have split := canonical_c_parent_gaussian_split data wf site full kind shape geometry
    epsilon gamma atom (recoverOriginalCutPair data wf S d (free, child)) regular
  have freeRead := ActualNativeKeptFreeReadback.freeReader_recover_of_full
    data wf S d full (free, child)
  have fixedRead := recovered_fixed_of_copied data wf site full free child copied
  change generalCutOutputState data wf S false
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S
        (recoverOriginalCutPair data wf S d (free, child))) = child at fixedRead
  dsimp only at split
  rw [freeRead, fixedRead] at split
  exact split

private theorem angular_partner_gaussian_window_mass {d : ℕ}
    (gamma a b : ℝ) (D : ℝ≥0∞) :
    (∫⁻ theta : ActualNormalThreeAngularChart.AngularVariables d,
      (Set.Ioo a b).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) theta.1
        ∂ActualNormalThreeAngularChart.angularMeasure d) =
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d * D := by
  let F : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (fun _ =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) theta.1
  have FMeas : Measurable F := by
    have gaussian : Measurable (fun theta :
        ActualNormalThreeAngularChart.AngularVariables d =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) := by fun_prop
    have clockMeasurable : MeasurableSet
        (Prod.fst ⁻¹' Set.Ioo a b : Set (ActualNormalThreeAngularChart.AngularVariables d)) :=
      measurableSet_Ioo.preimage measurable_fst
    have same : F = (Prod.fst ⁻¹' Set.Ioo a b).indicator
        (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
          ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * D) := by
      funext theta
      dsimp only [F]
      by_cases inside : theta.1 ∈ Set.Ioo a b
      · have preimage : theta ∈ (Prod.fst ⁻¹' Set.Ioo a b) := inside
        rw [Set.indicator_of_mem inside, Set.indicator_of_mem preimage]
      · have preimage : theta ∉ (Prod.fst ⁻¹' Set.Ioo a b) := inside
        rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem preimage]
    rw [same]
    exact gaussian.indicator clockMeasurable
  have angular : (∫⁻ theta, F theta ∂ActualNormalThreeAngularChart.angularMeasure d) =
      ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d ∂volume := by
    unfold ActualNormalThreeAngularChart.angularMeasure
    rw [lintegral_prod _ FMeas.aemeasurable]
    apply lintegral_congr
    intro time
    exact lintegral_prod _
      (FMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [angular]
  have velocitySphere : (∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
      ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) * D
        ∂volume ∂collisionSphereMeasure d) = collisionLocalizationMass gamma d * D := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact lintegral_partnerSphere_gaussian_mul gamma D
  have inner : ∀ time : ℝ,
      (∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
        F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d) =
      (Set.Ioo a b).indicator (fun _ => collisionLocalizationMass gamma d * D) time := by
    intro time
    by_cases member : time ∈ Set.Ioo a b
    · simpa only [F, Set.indicator_of_mem member] using velocitySphere
    · simp only [F, Set.indicator_of_notMem member, lintegral_zero]
  calc
    _ = ∫⁻ time : ℝ,
        (Set.Ioo a b).indicator (fun _ => collisionLocalizationMass gamma d * D) time ∂volume :=
      lintegral_congr inner
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Ioo]
      ac_rfl

-- Private real-induction draft: previous is the current SAME-lift
-- Gaussian assertion.  The physical clock support is supplied by the
-- current actual source packet, never by a caller target-rate contract.
private theorem bottom_copied_gaussian_majorant {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = data.incidence.atomCount)
    (epsilon gamma a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (D : Definition73AllEdgeRealAssociatedVariables d (Free).incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let child := bottomAngularChild data wf site full kind shape schedule last epsilon free theta
    (copiedChildSet data wf site full free).indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ≤
      (Set.Ioo a b).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) *
          (D free * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2)))) theta.1 := by
  intro child
  let test := (copiedChildSet data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSet data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have nonzeroParent : U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 := by
      intro zeroParent
      exact nonzero ((Set.indicator_of_mem copied _).trans zeroParent)
    let one := fixed_one data wf site shape
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast one.symm (0 : Fin 1))
    let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    have coordinates := bottomAngularChild_coordinates data wf site full kind shape
      schedule last epsilon free theta
    change presentation.incomingPhasePair child.1 = _ ∧ child.2 atom = theta.1 at coordinates
    have partnerVelocity : (child.1 (presentation.bottomEdgeAtSlot 1)).2 = theta.2.2 := by
      simpa only [RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair,
        RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot,
        RawIncidence.Definition73AtomBranchPresentation.bottomPortAtSlot_one] using
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) coordinates.1
    have time : theta.1 ∈ Set.Ioo a b :=
      coordinates.2 ▸ clocks child nonzeroParent atom
    have split := copied_c_parent_gaussian_split data wf site full kind shape
      (Sum.inr ⟨schedule, last⟩) epsilon gamma atom free child copied
        (support _ nonzeroParent)
    dsimp only at split
    rw [partnerVelocity] at split
    have bound := previous (recoverOriginalCutPair data wf S d (free, child))
    rw [ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full,
      split, ENNReal.ofReal_mul (Real.exp_nonneg _)] at bound
    rw [Set.indicator_of_mem copied, Set.indicator_of_mem time]
    exact bound.trans_eq (by ac_rfl)
  · change test child ≤ _
    rw [not_ne_iff.mp nonzero]
    exact bot_le

private theorem top_copied_gaussian_majorant {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (epsilon gamma a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (D : Definition73AllEdgeRealAssociatedVariables d (Free).incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b)
    (theta : ActualNormalThreeAngularChart.AngularVariables d) :
    let child := topAngularChild data wf site full kind shape schedule first epsilon free theta
    (copiedChildSet data wf site full free).indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ≤
      (Set.Ioo a b).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) *
          (D free * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2)))) theta.1 := by
  intro child
  let test := (copiedChildSet data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSet data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have nonzeroParent : U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 := by
      intro zeroParent
      exact nonzero ((Set.indicator_of_mem copied _).trans zeroParent)
    let index : Fin (Fixed).incidence.atomCount :=
      ⟨0, by rw [fixed_one data wf site shape]; decide⟩
    let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt index
    let presentation := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
    let anchor := copiedTop data wf site full free
      (topAngularFirst data wf site full kind shape schedule first)
    have coordinates := ActualTopCFixedState.nativeDecode_coordinates data wf site full kind
      shape schedule first (canonicalFamily wf) (ActualTopCFixedState.nativeSchedule data wf site)
        free (ActualTopCAngularVariables.partner epsilon anchor theta)
        (theta.1, definition73SerialOutput .C epsilon (theta.1, (anchor,
          ActualTopCAngularVariables.partner epsilon anchor theta)))
    change presentation.incomingPhasePair child.1 = _ ∧
      presentation.outgoingPhasePair child.1 = _ ∧ child.2 atom = theta.1 at coordinates
    have partnerVelocity : (child.1 (presentation.topEdgeAtSlot 1)).2 = theta.2.2 := by
      simpa only [RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair,
        RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot,
        RawIncidence.Definition73AtomBranchPresentation.topPortAtSlot_one,
        ActualTopCAngularVariables.partner] using
        congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) coordinates.2.1
    have time : theta.1 ∈ Set.Ioo a b :=
      coordinates.2.2 ▸ clocks child nonzeroParent atom
    have split := copied_c_parent_gaussian_split data wf site full kind shape
      (Sum.inl ⟨schedule, first⟩) epsilon gamma atom free child copied
        (support _ nonzeroParent)
    dsimp only at split
    rw [partnerVelocity] at split
    have bound := previous (recoverOriginalCutPair data wf S d (free, child))
    rw [ActualNativeKeptFreeReadback.freeReader_recover_of_full data wf S d full,
      split, ENNReal.ofReal_mul (Real.exp_nonneg _)] at bound
    rw [Set.indicator_of_mem copied, Set.indicator_of_mem time]
    exact bound.trans_eq (by ac_rfl)
  · change test child ≤ _
    rw [not_ne_iff.mp nonzero]
    exact bot_le

private theorem canonical_copied_angular_gaussian_bound {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (epsilon gamma a b : ℝ)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (D : Definition73AllEdgeRealAssociatedVariables d (Free).incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b) :
    canonicalCopiedAngularMass data wf site full kind shape geometry epsilon free U ≤
      volume (Set.Ioo a b) * collisionLocalizationMass gamma d *
        (D free * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) := by
  let C := D free * ENNReal.ofReal (Real.exp (-gamma *
    ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))
  let F : ActualNormalThreeAngularChart.AngularVariables d → ℝ≥0∞ := fun theta =>
    (Set.Ioo a b).indicator (fun _ =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * C) theta.1
  have FMeas : Measurable F := by
    have gaussian : Measurable (fun theta :
        ActualNormalThreeAngularChart.AngularVariables d =>
      ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * C) := by fun_prop
    have clockMeasurable : MeasurableSet
        (Prod.fst ⁻¹' Set.Ioo a b : Set (ActualNormalThreeAngularChart.AngularVariables d)) :=
      measurableSet_Ioo.preimage measurable_fst
    have same : F = (Prod.fst ⁻¹' Set.Ioo a b).indicator
        (fun theta : ActualNormalThreeAngularChart.AngularVariables d =>
          ENNReal.ofReal (Real.exp (-gamma * ‖theta.2.2‖ ^ 2)) * C) := by
      funext theta
      dsimp only [F]
      by_cases inside : theta.1 ∈ Set.Ioo a b
      · have preimage : theta ∈ (Prod.fst ⁻¹' Set.Ioo a b) := inside
        rw [Set.indicator_of_mem inside, Set.indicator_of_mem preimage]
      · have preimage : theta ∉ (Prod.fst ⁻¹' Set.Ioo a b) := inside
        rw [Set.indicator_of_notMem inside, Set.indicator_of_notMem preimage]
    rw [same]
    exact gaussian.indicator clockMeasurable
  have mass := angular_partner_gaussian_window_mass (d := d) gamma a b C
  cases geometry with
  | inl first =>
      dsimp only [canonicalCopiedAngularMass]
      exact (lintegral_mono (fun theta =>
        top_copied_gaussian_majorant data wf site full kind shape first.1 first.2
          epsilon gamma a b free U D support previous clocks theta)).trans_eq mass
  | inr last =>
      have iterated : (∫⁻ theta, F theta ∂ActualNormalThreeAngularChart.angularMeasure d) =
          ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
            F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d ∂volume := by
        unfold ActualNormalThreeAngularChart.angularMeasure
        rw [lintegral_prod _ FMeas.aemeasurable]
        apply lintegral_congr
        intro time
        exact lintegral_prod _
          (FMeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      dsimp only [canonicalCopiedAngularMass]
      calc
        _ ≤ ∫⁻ time : ℝ, ∫⁻ omega : CollisionNormal d, ∫⁻ velocity : Velocity d,
            F (time, (omega, velocity)) ∂volume ∂collisionSphereMeasure d ∂volume := by
          apply lintegral_mono
          intro time
          apply lintegral_mono
          intro omega
          apply lintegral_mono
          intro velocity
          exact bottom_copied_gaussian_majorant data wf site full kind shape last.1 last.2
            epsilon gamma a b free U D support previous clocks (time, (omega, velocity))
        _ = _ := iterated.symm.trans mass

-- The same normal-C OWN kernel consumes exactly its current head speed.
-- `previous` is the current private numerical induction assertion; the
-- regular and clock support come from this actual source packet.
theorem canonical_kept_gaussian_inventory_step {d : ℕ}
    (dimension : 0 < d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (freeTree : ActualProfileCutTree.CutTree (Free)
      (generalCutOutputData_wellFormed data wf S true))
    (next : CoSpine freeTree)
    (epsilon gamma a b : ℝ) (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableU : Measurable U)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed
        (.kept S (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next) d parent))
    (clocks : ∀ child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      ∀ atom, child.2 atom ∈ Set.Ioo a b) :
    let value := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ parent, U parent ∂(KeptStep.normalC (wf := wf) site kind shape geometry).kernel
        full d epsilon free)
    value ≤ volume (Set.Ioo a b) * collisionLocalizationMass gamma d *
      ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
          ‖(free.1 edge).2‖ ^ 2))) ∧ value ≠ ⊤ := by
  intro value
  let speed := fun parent : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    1 + ‖((canonicalFamily wf site).incomingPhasePair parent.1).1.2 -
      ((canonicalFamily wf site).incomingPhasePair parent.1).2.2‖
  let V := fun parent => ENNReal.ofReal (speed parent) * U parent
  let D := fun state : Definition73AllEdgeRealAssociatedVariables d (Free).incidence =>
    C / ENNReal.ofReal (nativeUnpaidSpeed next d state)
  have vNonzero (parent) (nonzero : V parent ≠ 0) : U parent ≠ 0 := by
    intro zeroU
    exact nonzero (by dsimp only [V]; rw [zeroU, mul_zero])
  have vSupport : ∀ parent, V parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon :=
    fun parent nonzero => support parent (vNonzero parent nonzero)
  have vPrevious : ∀ parent, V parent ≤
      D (ActualNativeKeptFreeReadback.freeReader data wf S d parent) *
        ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
          ‖(parent.1 edge).2‖ ^ 2)) := by
    intro parent
    by_cases nonzero : U parent ≠ 0
    · have contacts := support parent nonzero
      have factor := native_unpaid_speed_factor_kept_singleton data wf site
        (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next d epsilon
          parent contacts
      have speedPositive : 0 < speed parent := by
        dsimp only [speed]
        positivity
      have speedNonzero : ENNReal.ofReal (speed parent) ≠ 0 :=
        ne_of_gt (ENNReal.ofReal_pos.mpr speedPositive)
      have bound := previous parent
      rw [factor, ENNReal.ofReal_mul speedPositive.le] at bound
      have paid := mul_le_mul' bound (le_refl (ENNReal.ofReal (speed parent)))
      rw [ENNReal.div_mul _ (Or.inr speedNonzero) (Or.inr ENNReal.ofReal_ne_top),
        mul_comm (ENNReal.ofReal (speed parent)),
        ENNReal.mul_div_cancel_right speedNonzero ENNReal.ofReal_ne_top] at paid
      exact (show V parent = U parent * ENNReal.ofReal (speed parent) by
        dsimp only [V]; ac_rfl).trans_le (paid.trans_eq (by
          dsimp only [D]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ac_rfl))
    · dsimp only [V]
      rw [not_ne_iff.mp nonzero, mul_zero]
      exact bot_le
  have paid : ∀ parent, definition73IncomingFlux epsilon
      (parent.2 site, (canonicalFamily wf site).incomingPhasePair parent.1) * U parent ≤ V parent := by
    intro parent
    by_cases nonzero : U parent ≠ 0
    · exact mul_le_mul' (current_flux_le_speed (canonicalFamily wf) epsilon positive
        parent (support parent nonzero) site) le_rfl
    · dsimp only [V]
      rw [not_ne_iff.mp nonzero, mul_zero, mul_zero]
  have originalMeasurable : Measurable
      (fun child => U (recoverOriginalCutPair data wf S d (free, child))) :=
    measurableU.comp ((measurable_recoverOriginalCutPair data wf S d).comp
      ((measurable_const (a := free)).prodMk measurable_id))
  have testMeasurable := originalMeasurable.indicator
    (measurableSet_copiedChildSet data wf site full free)
  have primitive : value = canonicalCopiedAngularSource data wf site full kind shape geometry
      epsilon free U := by
    cases geometry with
    | inl first =>
        dsimp only [value]
        rw [Section92CanonicalNormalCOriginalObservable.canonical_top_lintegral
          data wf site full kind shape first.1 first.2 d epsilon free U measurableU]
        have same : (∫⁻ child, U (recoverOriginalCutPair data wf S d (free, child))
            ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
              (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
              (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
              (copiedTop data wf site full free)) =
            ∫⁻ child, (copiedChildSet data wf site full free).indicator
              (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child
                ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
                  (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
                  (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
                  (copiedTop data wf site full free) := by
          apply lintegral_congr_ae
          filter_upwards [Section92CanonicalNormalCOriginalObservable.canonical_top_native_ae_fixed
            data wf site full kind shape first.1 first.2 d epsilon free] with child copied
          change child ∈ copiedChildSet data wf site full free at copied
          exact (Set.indicator_of_mem copied
            (fun child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence =>
              U (recoverOriginalCutPair data wf S d (free, child)))).symm
        rw [same]
        exact top_copied_test_original_flux_integral data wf site dimension full kind shape
          first.1 first.2 epsilon positive free U support testMeasurable
    | inr last =>
        dsimp only [value]
        rw [Section92CanonicalNormalCOriginalObservable.canonical_bottom_lintegral
          data wf site full kind shape last.1 last.2 d epsilon free U measurableU]
        have same : (∫⁻ child, U (recoverOriginalCutPair data wf S d (free, child))
            ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
              (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
              (copiedBottom data wf site full free)) =
            ∫⁻ child, (copiedChildSet data wf site full free).indicator
              (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child
                ∂retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
                  (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
                  (copiedBottom data wf site full free) := by
          apply lintegral_congr_ae
          filter_upwards [Section92CanonicalNormalCOriginalObservable.canonical_bottom_native_ae_fixed
            data wf site full kind shape last.1 last.2 d epsilon free] with child copied
          change child ∈ copiedChildSet data wf site full free at copied
          exact (Set.indicator_of_mem copied
            (fun child : Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence =>
              U (recoverOriginalCutPair data wf S d (free, child)))).symm
        rw [same]
        exact bottom_copied_test_original_flux_integral data wf site dimension full kind shape
          last.1 last.2 epsilon positive free U support testMeasurable
  have bound := primitive.le.trans
    ((canonical_copied_angular_le_mass data wf site full kind shape geometry epsilon free
      U V paid).trans (canonical_copied_angular_gaussian_bound data wf site full kind shape
        geometry epsilon gamma a b free V D vSupport vPrevious
          (fun child nonzero => clocks child (vNonzero _ nonzero))))
  refine ⟨bound, ?_⟩
  have tailPositive : 0 < nativeUnpaidSpeed next d free :=
    zero_lt_one.trans_le (native_unpaid_speed_one next d free)
  have finiteD : D free ≠ ⊤ := ENNReal.div_ne_top finiteC
    (ne_of_gt (ENNReal.ofReal_pos.mpr tailPositive))
  have windowFinite : volume (Set.Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top windowFinite (collisionLocalizationMass_ne_top gammaPositive))
      (ENNReal.mul_ne_top finiteD ENNReal.ofReal_ne_top)) bound

-- The primitive test is the original current test on its OWN copied law.
-- Its bound keeps the fixed free tuple's Gaussian and unpaid speed tail.
private theorem canonical_copied_inventory_majorant {d : ℕ}
    (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (freeTree : ActualProfileCutTree.CutTree (Free)
      (generalCutOutputData_wellFormed data wf S true)) (next : CoSpine freeTree)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed
        (.kept S (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next) d parent)) :
    let test := (copiedChildSet data wf site full free).indicator
      (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
    let B := (C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
      ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))
    B ≠ ⊤ ∧ ∀ child, test child ≤ B := by
  intro test B
  have tailPositive : 0 < nativeUnpaidSpeed next d free :=
    zero_lt_one.trans_le (native_unpaid_speed_one next d free)
  have finiteB : B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.div_ne_top finiteC (ne_of_gt (ENNReal.ofReal_pos.mpr tailPositive)))
      ENNReal.ofReal_ne_top
  refine ⟨finiteB, ?_⟩
  intro child
  by_cases nonzero : test child ≠ 0
  · have copied : child ∈ copiedChildSet data wf site full free := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside _)
    have parentNonzero : U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 := by
      intro parentZero
      exact nonzero ((Set.indicator_of_mem copied _).trans parentZero)
    let parent := recoverOriginalCutPair data wf S d (free, child)
    have contacts := support parent parentNonzero
    have freeRead := ActualNativeKeptFreeReadback.freeReader_recover_of_full
      data wf S d full (free, child)
    have factor := native_unpaid_speed_factor_kept_singleton data wf site
      (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next d epsilon parent contacts
    rw [freeRead] at factor
    have tailLe : ENNReal.ofReal (nativeUnpaidSpeed next d free) ≤
        ENNReal.ofReal (nativeUnpaidSpeed
          (.kept S (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next) d parent) := by
      rw [factor]
      exact ENNReal.ofReal_le_ofReal (by
        have normNonnegative := norm_nonneg
          (((canonicalFamily wf site).incomingPhasePair parent.1).1.2 -
            ((canonicalFamily wf site).incomingPhasePair parent.1).2.2)
        nlinarith [tailPositive])
    let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
      (Fin.cast (fixed_one data wf site shape).symm (0 : Fin 1))
    have split := copied_c_parent_gaussian_split data wf site full kind shape geometry
      epsilon gamma atom free child copied contacts
    dsimp only at split
    have gaussianLe : ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ data.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2)) ≤
        ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ (Free).incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2)) := by
      rw [split]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaNonnegative) (sq_nonneg _)))
            (Real.exp_nonneg _)).trans_eq (mul_one _))
    have bound := (previous parent).trans
      (ENNReal.div_le_div (mul_le_mul_right gaussianLe C) tailLe)
    dsimp only [test]
    rw [Set.indicator_of_mem copied]
    exact bound.trans_eq (by
      dsimp only [B]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl)
  · rw [not_ne_iff.mp nonzero]
    exact bot_le

private theorem scaled_nonnegative_event_integral {α : Type*} [MeasurableSpace α]
    (mu : Measure α) (event : Set α) (test : α → ℝ≥0∞)
    (finiteTest : ∀ state, test state ≠ ⊤) (c : ℝ) (cNonnegative : 0 ≤ c)
    (integrable : Integrable (event.indicator (fun state => (test state).toReal)) mu) :
    ENNReal.ofReal c * (∫⁻ state, event.indicator test state ∂mu) =
      ENNReal.ofReal (c * ∫ state, event.indicator (fun state => (test state).toReal) state ∂mu) := by
  have nonnegative : ∀ state,
      0 ≤ event.indicator (fun state => (test state).toReal) state := by
    intro state
    by_cases member : state ∈ event
    · simpa only [Set.indicator_of_mem member] using ENNReal.toReal_nonneg
    · simp only [Set.indicator_of_notMem member, le_refl]
  rw [ENNReal.ofReal_mul cNonnegative,
    ofReal_integral_eq_lintegral_ofReal integrable (Filter.Eventually.of_forall nonnegative)]
  congr 1
  apply lintegral_congr
  intro state
  by_cases member : state ∈ event
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member,
      ENNReal.ofReal_toReal (finiteTest state)]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member, ENNReal.ofReal_zero]

-- Original composite event on the actual normal-C OWN primitive. The
-- Gaussian inventory is an actual-prefix IH; the full fold supplies it.
private theorem canonical_kept_composite_inventory_step {d : ℕ}
    (dimension : 2 ≤ d) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (Fixed).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site)
    (freeTree : ActualProfileCutTree.CutTree (Free)
      (generalCutOutputData_wellFormed data wf S true)) (next : CoSpine freeTree)
    (port : (Fixed).incidence.Port)
    (form : (Fixed).incidence.edgeForm ((Fixed).incidence.portEdge port) = .nonemptyEnd .fixed)
    (external : Option ((Free).incidence.Atom × (Free).incidence.Port))
    (epsilon gamma : ℝ) (positive : 0 < epsilon) (gammaNonnegative : 0 ≤ gamma)
    (tau : PositiveLayerWidth)
    (small : epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d tau))
    (upsilon : ℝ) (upsilonRange : 0 < upsilon ∧ upsilon < 1 / 2)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (free : Definition73AllEdgeRealAssociatedVariables d (Free).incidence)
    (Cx Cv : ℝ) (centers : (Fixed).incidence.Edge → Position d)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (measurableU : Measurable U)
    (measurableW : Measurable ((framePortEvent data wf site port external
      (epsilon ^ upsilon) (epsilon ^ (1 - upsilon))).indicator U))
    (support : ∀ parent, U parent ≠ 0 → ∀ atom, parent ∈
      (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed
        (.kept S (KeptStep.normalC (wf := wf) site kind shape geometry) freeTree next) d parent))
    (clocks : ∀ free child, U (recoverOriginalCutPair data wf S d (free, child)) ≠ 0 →
      child.2 ∈ definition73RealAssociatedTimeDomain (Fixed).layers tau)
    (boxes : ∀ parent, U parent ≠ 0 →
      let child := ActualNormalCFixedReadback.actualFixedReader data wf site parent
      ∀ edge, ‖(child.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
        ‖(child.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv) :
    let P := max (((d : ℝ) + 1) * Cv + 1)
      (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
        (((d : ℝ) + 1) * max 0 Cv + Sum.elim (fun _ => 3) (fun _ => 2) geometry))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
      (∫⁻ parent, (framePortEvent data wf site port external
        (epsilon ^ upsilon) (epsilon ^ (1 - upsilon))).indicator U parent
        ∂(KeptStep.normalC (wf := wf) site kind shape geometry).kernel full d epsilon free) ≤
      ENNReal.ofReal (epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)) *
        ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
          ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
            ‖(free.1 edge).2‖ ^ 2))) := by
  intro P
  let test := (copiedChildSet data wf site full free).indicator
    (fun child => U (recoverOriginalCutPair data wf S d (free, child)))
  let B := (C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
    ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ (Free).incidence.bottomEndEdges,
      ‖(free.1 edge).2‖ ^ 2))
  have amplitude := canonical_copied_inventory_majorant data wf site full kind shape
    geometry freeTree next epsilon gamma gammaNonnegative C finiteC free U support previous
  change B ≠ ⊤ ∧ ∀ child, test child ≤ B at amplitude
  have phase := canonical_copied_phase_source data wf site (by omega : 0 < d) full kind shape
    geometry epsilon positive tau centers (fun _ => |Real.log epsilon| ^ Cx)
      (|Real.log epsilon| ^ Cv) U measurableU support clocks boxes free
  let realTest := fun child => (test child).toReal
  have measurableReal : Measurable realTest := phase.1.ennreal_toReal
  have realBound : ∀ child, |realTest child| ≤ B.toReal := by
    intro child
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono amplitude.1 (amplitude.2 child)
  have finiteTest : ∀ child, test child ≠ ⊤ :=
    fun child => ne_top_of_le_ne_top amplitude.1 (amplitude.2 child)
  have realSupport : ∀ child, realTest child ≠ 0 →
      child.2 ∈ definition73RealAssociatedTimeDomain (Fixed).layers tau ∧
        ∀ edge, ‖(child.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cx ∧
          ‖(child.1 edge).2‖ ≤ |Real.log epsilon| ^ Cv := by
    intro child nonzero
    have testNonzero : test child ≠ 0 := by
      intro zeroTest
      exact nonzero (by dsimp only [realTest]; rw [zeroTest, ENNReal.toReal_zero])
    exact phase.2.1 child testNonzero
  have factorNonnegative : 0 ≤ definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon :=
    (zpow_pos positive _).le
  have coefficientNonnegative : 0 ≤ epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1) :=
    mul_nonneg (Real.rpow_nonneg positive.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  cases geometry with
  | inl first =>
      let one := fixed_one data wf site shape
      let atom := (ActualTopCFixedState.nativeSchedule data wf site).atomAt
        (Fin.cast one.symm (0 : Fin 1))
      let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
      let event : Set (Definition73AllEdgeRealAssociatedVariables d (Fixed).incidence) :=
        {child | |child.2 atom - (external.map fun pair => free.2 pair.1).getD 0| ≤ epsilon ^ upsilon ∨
          child ∈ OriginalWeakVelocityEvent.event atom (epsilon ^ upsilon) ∨
          (∃ edge, edge ∈ (Fixed).incidence.edgesAtAtom atom ∧ edge ≠ p.topEdgeAtSlot 0 ∧
            ‖(child.1 edge).1 - (external.map fun pair =>
              (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0‖ ≤ epsilon ^ (1 - upsilon)) ∨
          ∃ edge edge', edge ∈ (Fixed).incidence.edgesAtAtom atom ∧
            edge' ∈ (Fixed).incidence.edgesAtAtom atom ∧ edge ≠ edge' ∧
            ‖(child.1 edge).1 - (child.1 edge').1‖ ≤ epsilon ^ (1 - upsilon)}
      let law := retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedTop data wf site full free)
      have facts := ActualFixedTopCCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_C_composite_event_log
        dimension (ActualTopCFixedState.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) one
        (ActualTopCNativeGeometry.topShape data wf site full kind shape (canonicalFamily wf) atom)
        (ActualTopCNativeGeometry.fixedShape data wf site full kind shape first.1 first.2
          (canonicalFamily wf) atom) (fixed_kind data wf site kind atom) (Fixed).layers tau
        positive small upsilon upsilonRange (copiedTop data wf site full free)
        ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0)
        Cx Cv centers realTest measurableReal B.toReal ENNReal.toReal_nonneg realBound realSupport
      change Integrable (event.indicator realTest) law ∧
        |definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon *
          ∫ child, event.indicator realTest child ∂law| ≤
            epsilon ^ upsilon * B.toReal * |Real.log epsilon| ^ (P + 1) at facts
      have conversion := scaled_nonnegative_event_integral law event test finiteTest
        (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) factorNonnegative facts.1
      have primitive := top_head_primitive_lintegral_le data wf site full kind shape first.1 first.2
        port form external epsilon (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) U measurableW free
      change _ ≤ ∫⁻ child, event.indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ∂law at primitive
      have masked := phase.2.2.1 event
      calc
        _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
            (∫⁻ child, event.indicator test child ∂law) :=
          (mul_le_mul_right primitive _).trans_eq (congrArg (fun z =>
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) * z) masked)
        _ = _ := conversion
        _ ≤ ENNReal.ofReal (epsilon ^ upsilon * B.toReal * |Real.log epsilon| ^ (P + 1)) :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans facts.2)
        _ = _ := by
          have rearrange : epsilon ^ upsilon * B.toReal * |Real.log epsilon| ^ (P + 1) =
              (epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)) * B.toReal := by ring
          rw [rearrange, ENNReal.ofReal_mul coefficientNonnegative,
            ENNReal.ofReal_toReal amplitude.1]
  | inr last =>
      let one := fixed_one data wf site shape
      let atom := (ActualNormalCNativeSource.nativeSchedule data wf site).atomAt
        (Fin.cast one.symm (0 : Fin 1))
      let p := nativePresentations data wf site full kind shape (canonicalFamily wf) atom
      let event := ActualCompositeWeakEvent.event p (epsilon ^ upsilon) (epsilon ^ (1 - upsilon))
        ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0)
      let law := retainedFixedBottomKernel (ActualNormalCNativeSource.nativeSchedule data wf site)
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedBottom data wf site full free)
      have facts := ActualCompositeWeakEventGain.integrable_and_abs_normalizedIntegral_le_composite_event_log
        dimension (ActualNormalCNativeSource.nativeSchedule data wf site)
        (generalCutOutputData_wellFormed data wf S false).linePathWellFormed
        (nativePresentations data wf site full kind shape (canonicalFamily wf)) one
        (bottomShape data wf site full kind shape (canonicalFamily wf) atom)
        (fixedShape data wf site full kind shape last.1 last.2 (canonicalFamily wf) atom)
        (fixed_kind data wf site kind atom) (Fixed).layers tau positive small upsilon upsilonRange
        (copiedBottom data wf site full free) ((external.map fun pair => free.2 pair.1).getD 0)
        ((external.map fun pair => (free.1 ((Free).incidence.portEdge pair.2)).1).getD 0)
        Cx Cv centers realTest measurableReal B.toReal ENNReal.toReal_nonneg realBound realSupport
      change Integrable (event.indicator realTest) law ∧
        |definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon *
          ∫ child, event.indicator realTest child ∂law| ≤
            epsilon ^ upsilon * B.toReal * |Real.log epsilon| ^ (P + 1) at facts
      have conversion := scaled_nonnegative_event_integral law event test finiteTest
        (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) factorNonnegative facts.1
      have primitive := bottom_head_primitive_lintegral_le data wf site full kind shape last.1 last.2
        port form external epsilon (epsilon ^ upsilon) (epsilon ^ (1 - upsilon)) U measurableW free
      change _ ≤ ∫⁻ child, event.indicator
        (fun child => U (recoverOriginalCutPair data wf S d (free, child))) child ∂law at primitive
      have masked := phase.2.2.1 event
      calc
        _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) *
            (∫⁻ child, event.indicator test child ∂law) :=
          (mul_le_mul_right primitive _).trans_eq (congrArg (fun z =>
            ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Fixed).incidence epsilon) * z) masked)
        _ = _ := conversion
        _ ≤ ENNReal.ofReal (epsilon ^ upsilon * B.toReal * |Real.log epsilon| ^ (P + 1)) :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans facts.2)
        _ = _ := by
          have rearrange : epsilon ^ upsilon * B.toReal * |Real.log epsilon| ^ (P + 1) =
              (epsilon ^ upsilon * |Real.log epsilon| ^ (P + 1)) * B.toReal := by ring
          rw [rearrange, ENNReal.ofReal_mul coefficientNonnegative,
            ENNReal.ofReal_toReal amplitude.1]

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

private def restoredOriginalAtomSpeed
    (output : Output constants input) (leaf : Leaf output.word)
    (site : (output.word.target leaf.1).incidence.Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) : ℝ :=
  let original := ActualODeletionContactReconstruction.prefixContactExpansion
    (output.word.trace leaf.1) input.presentations p.epsilon state
  let pair := (input.presentations
    ((output.word.trace leaf.1).retainedAtomEmbedding site)).incomingPhasePair original.1
  1 + ‖pair.1.2 - pair.2.2‖

/-- The actual complete weighted J has its unchanged initial gain or owned
links, or the original event head on the SAME canonical C native law. Its
primitive restriction keeps the current free tuple and scalar, and the
original epsilon factor. No numerical amplitude or rate is a premise. -/
theorem actual_weighted_c_three_supported_J_native_primitive_restriction
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∃ (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                  (free : ActualProfileCutTree.CutTree
                    (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                    (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                  (next : CoSpine free),
                  actualComponentSpine output leaf no33B i =
                    ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                      CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                  ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence → ℝ≥0∞,
                    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                    ∀ scalar : ℝ≥0∞,
                      let U := fun current => lift (fun b original => restored original * H b original) scalar current
                      let c := ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon)
                      canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                        port external p.epsilon (farThreshold d p.epsilon)
                        (nearThreshold d p.epsilon) U c := by
  intro restored
  rcases restored_weighted_covered_c_three_supported_event_or_original_payment
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot,
      external, ownsExternal, support, tailChoices, tailTheta, lift, clockSupport, measurableLift, sameJ⟩
    refine Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot,
      external, ownsExternal, support, tailChoices, tailTheta, lift, clockSupport, measurableLift, sameJ, ?_⟩)
    let R := actualComponentFreeRemainder output leaf no33B i
    obtain ⟨s', read', _kind', _shape', free, next, head⟩ :=
      actual_unselected_c_three_frame_head output leaf no33B i X site
        lookup atoms three kind unselected
    have sameSite : s' = s := R.atom.injective (read'.trans read.symm)
    subst s'
    let geometry := Classical.choice (exists_collisionGeometry R.data R.wf s R.full kindR shape)
    have actualHead : actualComponentSpine output leaf no33B i =
        ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
          CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ := by
      exact head
    refine ⟨geometry, free, next, actualHead, ?_⟩
    intro H hH scalar U c
    have pairMeas : Measurable
        (fun current : Definition73AllEdgeRealAssociatedVariables d R.data.incidence =>
          (scalar, current)) := measurable_const.prodMk measurable_id
    have sliced := (measurableLift H hH).comp pairMeas
    have measurableW : Measurable ((framePortEvent R.data R.wf s port external
        (farThreshold d p.epsilon) (nearThreshold d p.epsilon)).indicator U) := by
      simpa only [framePortEvent, Function.comp_def, U, R, restored,
        FreeRemainder.peel] using sliced
    exact canonical_primitive_restriction R.data R.wf s R.full kindR shape geometry
      port fixedPort external p.epsilon (farThreshold d p.epsilon)
      (nearThreshold d p.epsilon) U measurableW c

/-- The old primitive-restriction arity forgets only the same-lift physical clock support. -/
theorem actual_weighted_c_three_J_native_primitive_restriction
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∃ (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                  (free : ActualProfileCutTree.CutTree
                    (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                    (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                  (next : CoSpine free),
                  actualComponentSpine output leaf no33B i =
                    ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                      CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                  ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence → ℝ≥0∞,
                    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                    ∀ scalar : ℝ≥0∞,
                      let U := fun current => lift (fun b original => restored original * H b original) scalar current
                      let c := ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon)
                      canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                        port external p.epsilon (farThreshold d p.epsilon)
                        (nearThreshold d p.epsilon) U c := by
  intro restored
  rcases actual_weighted_c_three_supported_J_native_primitive_restriction
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, _clockSupport,
      measurableLift, sameJ, geometry, free, next, actualHead, primitive⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, measurableLift, sameJ,
      geometry, free, next, actualHead, primitive⟩)

/-- The SAME primitive source has the original physical child domain at every copied tuple.
No clock alignment or time-domain qualification is supplied by the caller. -/
theorem actual_weighted_c_three_physical_J_native_primitive_restriction
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar
                    (freeState : Definition73AllEdgeRealAssociatedVariables d F.data.incidence)
                    (child : Definition73AllEdgeRealAssociatedVariables d fixed.incidence),
                    lift (fun b original => restored original * H b original) scalar
                      (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d
                        (freeState, child)) ≠ 0 →
                    child.2 ∈ definition73RealAssociatedTimeDomain fixed.layers input.tau) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∃ (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                  (free : ActualProfileCutTree.CutTree
                    (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                    (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                  (next : CoSpine free),
                  actualComponentSpine output leaf no33B i =
                    ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                      CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                  ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence → ℝ≥0∞,
                    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                    ∀ scalar : ℝ≥0∞,
                      let U := fun current => lift (fun b original => restored original * H b original) scalar current
                      let c := ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon)
                      canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                        port external p.epsilon (farThreshold d p.epsilon)
                        (nearThreshold d p.epsilon) U c := by
  intro restored
  rcases actual_weighted_c_three_supported_J_native_primitive_restriction
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, clockSupport,
      measurableLift, sameJ, geometry, free, next, actualHead, primitive⟩
    refine Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, clockSupport, ?_,
      measurableLift, sameJ, geometry, free, next, actualHead, primitive⟩)
    intro H scalar freeState child nonzero
    let R := actualComponentFreeRemainder output leaf no33B i
    let n := (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))).length
    have bound : n < (refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length := by
      simpa only [Nat.zero_add, refinePlan] using
        refined_three_suffix_shorter (normalThreeSelect output leaf)
          (outputMolecule output.word leaf) 0 i X lookup three
    have layer : ∀ atom, (R.data.layers.atomLayer atom).val =
        (source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val :=
      ActualWordCanonicalPrefixPhysicalLayers.actual_build_prefix_atomLayer_original
        output leaf no33B n (Or.inr bound)
    have window := (clockSupport H scalar
      (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d (freeState, child)) nonzero).2 s
    rw [← layer s] at window
    exact recovered_child_timeDomain_of_site_window R.data R.wf s shape input.tau
      freeState child window

/-- The SAME primitive source has the original physical child domain at every copied tuple.
No clock alignment or time-domain qualification is supplied by the caller. -/
theorem actual_weighted_c_three_sector_joint_physical_J_native_primitive_restriction
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
                    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current,
                    lift (fun b original => restored original *
                      H b (actualComponentState output leaf no33B i d original) original) scalar current =
                    lift (fun b original => restored original * H b current original) scalar current) ∧
                (∀ F G, (∀ b original, F b original ≤ G b original) →
                  ∀ scalar current, lift F scalar current ≤ lift G scalar current) ∧
                (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar current,
                  lift (fun b original => a * F b original) scalar current = a * lift F scalar current) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current,
                    definition73IncomingFlux p.epsilon
                      (current.2 s, (canonicalFamily R.wf s).incomingPhasePair current.1) *
                        lift (fun b original => restored original * H b original) scalar current ≤
                    lift (fun b original => restored original * (H b original *
                      ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site original))) scalar current) ∧
                (output.word.trace leaf.1).retainedAtomEmbedding (R.atom s) ∈
                  Finset.univ \ sourceSelectedAtoms output leaf no33B ∧
                ∃ originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge,
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar
                    (freeState : Definition73AllEdgeRealAssociatedVariables d F.data.incidence)
                    (child : Definition73AllEdgeRealAssociatedVariables d fixed.incidence),
                    lift (fun b original => restored original * H b original) scalar
                      (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d
                        (freeState, child)) ≠ 0 →
                    child.2 ∈ definition73RealAssociatedTimeDomain fixed.layers input.tau) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∃ (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                  (free : ActualProfileCutTree.CutTree
                    (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                    (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                  (next : CoSpine free),
                  actualComponentSpine output leaf no33B i =
                    ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                      CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                  (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence → ℝ≥0∞,
                    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                    ∀ scalar : ℝ≥0∞,
                      let U := fun current => lift (fun b original => restored original * H b original) scalar current
                      let c := ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon)
                      canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                        port external p.epsilon (farThreshold d p.epsilon)
                        (nearThreshold d p.epsilon) U c) ∧
                  (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
                    (V : ℝ), 0 ≤ V →
                    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence → ℝ≥0∞,
                      Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                      ∀ scalar : ℝ≥0∞,
                        canonicalCopiedPhaseSource R.data R.wf s R.full kindR shape geometry
                          p.epsilon input.tau
                          (fun edge => latticePosition
                            (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                              (source.molecule.data.incidence.lineOfEdge (originalEdge edge)))))
                          (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d
                            source.molecule.data source.molecule.wellFormed.linePathWellFormed input.tau V
                              (source.molecule.data.incidence.lineOfEdge (originalEdge edge))) V
                          (fun current => lift (fun b original => restored original *
                            plusSectorCapTest p output leaf alpha V H b original) scalar current)) ∧
                  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
                    (V : ℝ), 0 ≤ V →
                    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence → ℝ≥0∞,
                      Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                      ∀ (scalar : ℝ≥0∞)
                        (freeState : Definition73AllEdgeRealAssociatedVariables d F.data.incidence),
                        canonicalCopiedPrimitiveSpeedPayment R.data R.wf s R.full kindR shape geometry
                          p.epsilon freeState
                          (fun current => lift (fun b original => restored original *
                            plusSectorCapTest p output leaf alpha V H b original) scalar current)
                          (fun current => lift (fun b original => restored original *
                            (plusSectorCapTest p output leaf alpha V H b original *
                              ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site original)))
                            scalar current) := by
  intro restored
  rcases restored_weighted_covered_c_three_sector_joint_event_or_original_payment
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, joint, monotoneLift, finiteMul,
      originalEdge, boxSupport, clockSupport, rawMeasurableLift, measurableLift, sameJ⟩
    let R := actualComponentFreeRemainder output leaf no33B i
    have childDomain : ∀ (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞) (scalar : ℝ≥0∞)
        (freeState : Definition73AllEdgeRealAssociatedVariables d
          (R.peel (Finset.univ.erase s)).data.incidence)
        (child : Definition73AllEdgeRealAssociatedVariables d
          (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence),
        lift (fun b original => restored original * H b original) scalar
          (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d (freeState, child)) ≠ 0 →
        child.2 ∈ definition73RealAssociatedTimeDomain
          (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).layers input.tau := by
      intro H scalar freeState child nonzero
      let n := (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
        ((outputMolecule output.word leaf).drop (i + 1))).length
      have bound : n < (refinePlan (normalThreeSelect output leaf)
          (outputMolecule output.word leaf)).length := by
        simpa only [Nat.zero_add, refinePlan] using
          refined_three_suffix_shorter (normalThreeSelect output leaf)
            (outputMolecule output.word leaf) 0 i X lookup three
      have layer : ∀ atom, (R.data.layers.atomLayer atom).val =
          (source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val :=
        ActualWordCanonicalPrefixPhysicalLayers.actual_build_prefix_atomLayer_original
          output leaf no33B n (Or.inr bound)
      have window := (clockSupport H scalar
        (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d (freeState, child)) nonzero).2 s
      rw [← layer s] at window
      exact recovered_child_timeDomain_of_site_window R.data R.wf s shape input.tau
        freeState child window
    have speedPayment : ∀ (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞) (scalar : ℝ≥0∞)
        (current : Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
        definition73IncomingFlux p.epsilon
          (current.2 s, (canonicalFamily R.wf s).incomingPhasePair current.1) *
            lift (fun b original => restored original * H b original) scalar current ≤
          lift (fun b original => restored original * (H b original *
            ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site original))) scalar current := by
      intro H scalar current
      let weight (state : Definition73AllEdgeRealAssociatedVariables d R.data.incidence) : ℝ :=
        let pair := (canonicalFamily R.wf s).incomingPhasePair state.1
        1 + ‖pair.1.2 - pair.2.2‖
      let originalWeight := restoredOriginalAtomSpeed p output leaf site
      let n := (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
        ((outputMolecule output.word leaf).drop (i + 1))).length
      have bound : n < (refinePlan (normalThreeSelect output leaf)
          (outputMolecule output.word leaf)).length := by
        simpa only [Nat.zero_add, refinePlan] using
          refined_three_suffix_shorter (normalThreeSelect output leaf)
            (outputMolecule output.word leaf) 0 i X lookup three
      have weights : (fun b original => restored original * (H b original *
          ENNReal.ofReal (weight (actualComponentState output leaf no33B i d original)))) =
          (fun b original => restored original * (H b original *
            ENNReal.ofReal (originalWeight original))) := by
        funext b original
        by_cases sourceNonzero : restored original ≠ 0
        · obtain ⟨_, graph, transported⟩ :=
            Section92ActualCoveredRestoredWordGaussian.restored_coveredWeightedPlusPayload_nonzero_readback
              p hd two f0 finite input beta q ell before highest output leaf no33B choices
                orientations theta schedule original sourceNonzero
          let expanded := ActualODeletionContactReconstruction.prefixContactExpansion
            (output.word.trace leaf.1) input.presentations p.epsilon original
          have speed := Section92ActualCanonicalOriginalHeadSpeed.actual_build_prefix_original_incoming_speed
            output leaf no33B choices orientations theta n (Or.inr bound) expanded graph s
          rw [transported] at speed
          change ‖((canonicalFamily R.wf s).incomingPhasePair
            (actualComponentState output leaf no33B i d original).1).1.2 -
            ((canonicalFamily R.wf s).incomingPhasePair
              (actualComponentState output leaf no33B i d original).1).2.2‖ =
            ‖((input.presentations ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom s))).incomingPhasePair expanded.1).1.2 -
              ((input.presentations ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom s))).incomingPhasePair expanded.1).2.2‖ at speed
          rw [read] at speed
          dsimp only [weight, originalWeight, restoredOriginalAtomSpeed, expanded]
          rw [speed]
        · rw [not_ne_iff.mp sourceNonzero, zero_mul, zero_mul]
      have pull := same_q_lift_current_weight restored
        (actualComponentState output leaf no33B i d) lift joint finiteMul weight H scalar current
      rw [weights] at pull
      by_cases zeroLift : lift (fun b original => restored original * H b original)
          scalar current = 0
      · rw [zeroLift, mul_zero]
        exact bot_le
      · have flux := current_flux_le_speed (canonicalFamily R.wf) p.epsilon
          p.epsilon_positive current (clockSupport H scalar current zeroLift).1 s
        exact (mul_le_mul' flux le_rfl).trans_eq pull.symm
    refine Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, joint, monotoneLift, finiteMul,
      speedPayment, ?_, originalEdge, clockSupport, childDomain, measurableLift, sameJ, ?_⟩)
    · rw [read]
      exact Section92ActualOriginalKeptSpeedAtoms.actual_unselected_three_original_speed_atom
        output leaf no33B i X site lookup atoms three unselected
    · obtain ⟨s', read', _kind', _shape', free, next, head⟩ :=
        actual_unselected_c_three_frame_head output leaf no33B i X site
          lookup atoms three kind unselected
      have sameSite : s' = s := R.atom.injective (read'.trans read.symm)
      subst s'
      let geometry := Classical.choice (exists_collisionGeometry R.data R.wf s R.full kindR shape)
      have actualHead : actualComponentSpine output leaf no33B i =
          ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
            CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ := by
        exact head
      refine ⟨geometry, free, next, actualHead, ?_, ?_, ?_⟩
      · intro H hH scalar U c
        have pairMeas : Measurable
            (fun current : Definition73AllEdgeRealAssociatedVariables d R.data.incidence =>
              (scalar, current)) := measurable_const.prodMk measurable_id
        have sliced := (measurableLift H hH).comp pairMeas
        have measurableW : Measurable ((framePortEvent R.data R.wf s port external
            (farThreshold d p.epsilon) (nearThreshold d p.epsilon)).indicator U) := by
          simpa only [framePortEvent, Function.comp_def, U, R, restored,
            FreeRemainder.peel] using sliced
        exact canonical_primitive_restriction R.data R.wf s R.full kindR shape geometry
          port fixedPort external p.epsilon (farThreshold d p.epsilon)
          (nearThreshold d p.epsilon) U measurableW c
      · intro alpha V nonnegativeV H hH scalar
        have hCap := measurable_plusSectorCapTest p output leaf alpha V H hH
        have sliced := (rawMeasurableLift (plusSectorCapTest p output leaf alpha V H) hCap).comp
          ((measurable_const (a := scalar)).prodMk measurable_id)
        exact canonical_copied_phase_source R.data R.wf s (by omega) R.full kindR shape geometry
          p.epsilon p.epsilon_positive input.tau _ _ V _ sliced
          (fun current nonzero =>
            (clockSupport (plusSectorCapTest p output leaf alpha V H) scalar current nonzero).1)
          (childDomain (plusSectorCapTest p output leaf alpha V H) scalar)
          (boxSupport alpha V nonnegativeV H scalar)

      · intro alpha V nonnegativeV H hH scalar freeState
        have hCap := measurable_plusSectorCapTest p output leaf alpha V H hH
        have sliced := (rawMeasurableLift (plusSectorCapTest p output leaf alpha V H) hCap).comp
          ((measurable_const (a := scalar)).prodMk measurable_id)
        have phaseSource := canonical_copied_phase_source R.data R.wf s (by omega) R.full
          kindR shape geometry p.epsilon p.epsilon_positive input.tau
          (fun edge => latticePosition
            (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
              (source.molecule.data.incidence.lineOfEdge (originalEdge edge)))))
          (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d
            source.molecule.data source.molecule.wellFormed.linePathWellFormed input.tau V
              (source.molecule.data.incidence.lineOfEdge (originalEdge edge))) V _ sliced
          (fun current nonzero =>
            (clockSupport (plusSectorCapTest p output leaf alpha V H) scalar current nonzero).1)
          (childDomain (plusSectorCapTest p output leaf alpha V H) scalar)
          (boxSupport alpha V nonnegativeV H scalar)
        exact (phaseSource freeState).2.2.2.le.trans
          (canonical_copied_angular_le_mass R.data R.wf s R.full kindR shape geometry
            p.epsilon freeState _ _
            (speedPayment (plusSectorCapTest p output leaf alpha V H) scalar))

/-- The original actual sector primitive interface is obtained by forgetting
only the SAME lift's joint/monotonicity/finite-scalar payment fields. -/
theorem actual_weighted_c_three_sector_physical_J_native_primitive_restriction
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let restored := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence) :=
                {current |
                  let value := ActualNativeKeptFreeReadback.freeReader R.data R.wf
                    (Finset.univ.erase s) d current
                  let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
                  ∀ atom : fixed.incidence.Atom,
                    q1217ThreePortEvent atom port (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      ((external.map fun pair => value.2 pair.1).getD 0)
                      ((external.map fun pair =>
                        (value.1 (F.data.incidence.portEdge pair.2)).1).getD 0) child}
              (∀ state, restored state ≠ 0 →
                actualComponentState output leaf no33B i d state ∈ event) ∧
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞),
                ∃ originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge,
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current, lift (fun b original => restored original * H b original)
                    scalar current ≠ 0 →
                  (∀ atom, current ∈
                    (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
                      p.epsilon) ∧
                  ∀ atom, current.2 atom ∈ Set.Ioo
                    ((((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                      (input.tau.1 : ℝ))
                    (((source.molecule.data.layers.atomLayer
                      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                      (input.tau.1 : ℝ))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar
                    (freeState : Definition73AllEdgeRealAssociatedVariables d F.data.incidence)
                    (child : Definition73AllEdgeRealAssociatedVariables d fixed.incidence),
                    lift (fun b original => restored original * H b original) scalar
                      (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d
                        (freeState, child)) ≠ 0 →
                    child.2 ∈ definition73RealAssociatedTimeDomain fixed.layers input.tau) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => restored obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => restored original * H b original) obs.1 current) obs.2)) ∧
                ∃ (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                  (free : ActualProfileCutTree.CutTree
                    (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                    (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                  (next : CoSpine free),
                  actualComponentSpine output leaf no33B i =
                    ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                      CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                  (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence → ℝ≥0∞,
                    Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                      (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                    ∀ scalar : ℝ≥0∞,
                      let U := fun current => lift (fun b original => restored original * H b original) scalar current
                      let c := ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon)
                      canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                        port external p.epsilon (farThreshold d p.epsilon)
                        (nearThreshold d p.epsilon) U c) ∧
                  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
                    (V : ℝ), 0 ≤ V →
                    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence → ℝ≥0∞,
                      Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                        (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                      ∀ scalar : ℝ≥0∞,
                        canonicalCopiedPhaseSource R.data R.wf s R.full kindR shape geometry
                          p.epsilon input.tau
                          (fun edge => latticePosition
                            (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                              (source.molecule.data.incidence.lineOfEdge (originalEdge edge)))))
                          (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d
                            source.molecule.data source.molecule.wellFormed.linePathWellFormed input.tau V
                              (source.molecule.data.incidence.lineOfEdge (originalEdge edge))) V
                          (fun current => lift (fun b original => restored original *
                            plusSectorCapTest p output leaf alpha V H b original) scalar current) := by
  intro restored
  rcases actual_weighted_c_three_sector_joint_physical_J_native_primitive_restriction
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected
    choices orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, _joint, _mono, _finiteMul, _speedPayment, _remainingAtom,
      originalEdge, clockSupport, childDomain, measurableLift, sameJ,
      geometry, free, next, actualHead, primitive, phaseSource, _angularPayment⟩
    exact Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, support, tailChoices, tailTheta, lift, originalEdge, clockSupport,
      childDomain, measurableLift, sameJ, geometry, free, next, actualHead, primitive, phaseSource⟩)


/-- The actual common-B Gaussian test enters the SAME original native
primitive and copied tuple through density reweighting. Gain and owned-link
alternatives remain. This changes no old public head or kernel and asserts
no finite angular mass, finite CPS or full-word numerical rate. -/
theorem actual_c_three_sector_speed_gaussian_native_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    let V := |Real.log p.epsilon| ^ Cv
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event := framePortEvent R.data R.wf s port external
                (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞)
                (originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge)
                (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                (free : ActualProfileCutTree.CutTree
                  (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                  (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                (next : CoSpine free),
                actualComponentSpine output leaf no33B i =
                  ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                    CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                (output.word.trace leaf.1).retainedAtomEmbedding (R.atom s) ∈
                  Finset.univ \ sourceSelectedAtoms output leaf no33B ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
                    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current,
                    lift (fun b original => G original *
                      H b (actualComponentState output leaf no33B i d original) original) scalar current =
                    lift (fun b original => G original * H b current original) scalar current) ∧
                (∀ F G, (∀ b original, F b original ≤ G b original) →
                  ∀ scalar current, lift F scalar current ≤ lift G scalar current) ∧
                (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar current,
                  lift (fun b original => a * F b original) scalar current = a * lift F scalar current) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => G original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => G obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => G original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  ∀ scalar : ℝ≥0∞,
                    canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                      port external p.epsilon (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      (fun current => lift (fun b original => G original * H b original)
                        scalar current)
                      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  ∀ scalar : ℝ≥0∞,
                    canonicalCopiedPhaseSource R.data R.wf s R.full kindR shape geometry
                      p.epsilon input.tau
                      (fun edge => latticePosition
                        (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                          (source.molecule.data.incidence.lineOfEdge (originalEdge edge)))))
                      (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d
                        source.molecule.data source.molecule.wellFormed.linePathWellFormed input.tau V
                          (source.molecule.data.incidence.lineOfEdge (originalEdge edge))) V
                      (fun current => lift (fun b original => G original * H b original)
                        scalar current)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  ∀ (scalar : ℝ≥0∞)
                    (freeState : Definition73AllEdgeRealAssociatedVariables d F.data.incidence),
                    canonicalCopiedPrimitiveSpeedPayment R.data R.wf s R.full kindR shape geometry
                      p.epsilon freeState
                      (fun current => lift (fun b original => G original * H b original) scalar current)
                      (fun current => lift (fun b original => G original *
                        (H b original * ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf
                          site original))) scalar current) := by
  intro G V
  let Q := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta
  obtain ⟨qMeas, gMeas, ratio, sector⟩ := covered_speed_gaussian_reweight_data
    p hd two f0 finite output leaf no33B choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv
  let ratioH (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞) :=
    fun b state => (G state / Q state) * H b state
  have ratioHMeas (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
      (hH : Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence => H obs.1 obs.2)) :
      Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence => ratioH H obs.1 obs.2) :=
    ((gMeas.div qMeas).comp measurable_snd).mul hH
  have bare (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞) (b : ℝ≥0∞) (state) :
      Q state * ratioH H b state = G state * H b state := by
    dsimp only [ratioH]
    rw [← mul_assoc, ratio state]
  have capped (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞) (b : ℝ≥0∞) (state) :
      Q state * plusSectorCapTest p output leaf alpha V (ratioH H) b state =
        G state * H b state := by
    unfold plusSectorCapTest
    dsimp only
    split_ifs with inside
    · exact bare H b state
    · have vanishes : G state = 0 := by
        by_contra nonzero
        exact inside (sector state nonzero)
      rw [vanishes, mul_zero, zero_mul]
  have bareFunction (H) : (fun b original => Q original * ratioH H b original) =
      (fun b original => G original * H b original) := by
    funext b original
    exact bare H b original
  have cappedFunction (H) : (fun b original => Q original *
      plusSectorCapTest p output leaf alpha V (ratioH H) b original) =
      (fun b original => G original * H b original) := by
    funext b original
    exact capped H b original
  have speedFunction (H) : (fun b original => Q original *
      (plusSectorCapTest p output leaf alpha V (ratioH H) b original *
        ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site original))) =
      (fun b original => G original * (H b original *
        ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site original))) := by
    funext b original
    rw [← mul_assoc, capped H b original, mul_assoc]
  have vNonnegative : 0 ≤ V := Real.rpow_nonneg (abs_nonneg _) _
  rcases actual_weighted_c_three_sector_joint_physical_J_native_primitive_restriction
    p hd two f0 finite output leaf no33B i X site lookup atoms three kind unselected choices
      orientations schedule theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, _support, tailChoices, tailTheta, lift, joint, monotoneLift, finiteMul,
      _speedPayment, remainingAtom, originalEdge, _clockSupport, _childDomain,
      measurableLift, sameJ, geometry, free, next, actualHead, primitive, phaseSource,
      angularPayment⟩
    refine Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, tailChoices, tailTheta, lift, originalEdge, geometry, free, next,
      actualHead, remainingAtom, ?_, monotoneLift, finiteMul, ?_, ?_, ?_, ?_, ?_⟩)
    · intro H scalar current
      have originalJoint := joint (fun b state original =>
        (G original / Q original) * H b state original) scalar current
      have bareCurrent (b : ℝ≥0∞) (state) (original) :
          coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
            orientations schedule theta beta original *
              ((G original / Q original) * H b state original) =
                G original * H b state original := by
        change Q original * ((G original / Q original) * H b state original) = _
        rw [← mul_assoc, ratio original]
      simpa only [bareCurrent] using originalJoint
    · intro H hH
      have measurable := measurableLift (ratioH H) (ratioHMeas H hH)
      rw [bareFunction H] at measurable
      simpa only [framePortEvent, FreeRemainder.peel] using measurable
    · intro H
      have integral := sameJ (ratioH H)
      have bareOriginal (b : ℝ≥0∞) (state) :
          coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
            orientations schedule theta beta state * ratioH H b state =
              G state * H b state := bare H b state
      simpa only [bareOriginal, bareFunction H, framePortEvent, FreeRemainder.peel] using integral
    · intro H hH scalar
      have restricted := primitive (ratioH H) (ratioHMeas H hH) scalar
      rw [bareFunction H] at restricted
      exact restricted
    · intro H hH scalar
      have phase := phaseSource alpha V vNonnegative (ratioH H) (ratioHMeas H hH) scalar
      rw [cappedFunction H] at phase
      exact phase
    · intro H hH scalar freeState
      have payment := angularPayment alpha V vNonnegative (ratioH H) (ratioHMeas H hH)
        scalar freeState
      rw [cappedFunction H, speedFunction H] at payment
      exact payment

open ActualODeletionPrefixClockBlock

/-- The literal original Gaussian test after THIS kept atom is paid,
restored through the same contact prefix and original leaf cell. -/
def coveredGaussianAfterAtomRestoredTest
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (site : (output.word.target leaf.1).incidence.Atom) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    ((allEdgeCell output leaf).indicator fun original =>
      Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianAfterAtomTest
        p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv
          ((output.word.trace leaf.1).retainedAtomEmbedding site) (0, original))

private theorem restored_gaussian_unpaid_atom
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
        orientations schedule theta beta Bq alpha Cv state *
          ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site state) =
      coveredGaussianAfterAtomRestoredTest p hd two f0 finite output leaf no33B choices
        orientations schedule theta beta Bq alpha Cv site state := by
  let Q := coveredSpeedGaussianGraphOriginalTest p hd two f0 finite output leaf no33B
    choices orientations theta beta Bq alpha Cv
  let speed := fun original : Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence =>
    let pair := (input.presentations
      ((output.word.trace leaf.1).retainedAtomEmbedding site)).incomingPhasePair original.1
    1 + ‖pair.1.2 - pair.2.2‖
  let A := (allEdgeCell output leaf).indicator fun original =>
    Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianAfterAtomTest
      p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv
        ((output.word.trace leaf.1).retainedAtomEmbedding site) (0, original)
  have originalPayment (original) : Q original * ENNReal.ofReal (speed original) =
      A original := by
    dsimp only [Q, coveredSpeedGaussianGraphOriginalTest, A]
    by_cases cell : original ∈ allEdgeCell output leaf
    · rw [Set.indicator_of_mem cell, Set.indicator_of_mem cell]
      exact Section92ActualCoveredWordSpeedGaussian.actual_unselected_three_gaussian_source_speed_payment
        p hd two f0 finite output leaf no33B i X site lookup atoms three unselected choices
          orientations theta beta Bq alpha Cv (0, original)
    · rw [Set.indicator_of_notMem cell, Set.indicator_of_notMem cell, zero_mul]
  have qMeas : Measurable Q := by
    exact ((Section92ActualCoveredWordSpeedGaussian.measurable_sector_tests
      p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv
        q ell before highest).2.comp (measurable_const.prodMk measurable_id)).indicator
          (measurableSet_allEdgeCell output leaf)
  have speedMeas : Measurable (fun original => ENNReal.ofReal (speed original)) := by
    dsimp only [speed]
    unfold RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair
    fun_prop
  have aMeas : Measurable A := by
    have eq : A = fun original => Q original * ENNReal.ofReal (speed original) := by
      funext original
      exact (originalPayment original).symm
    rw [eq]
    exact qMeas.mul speedMeas
  change restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon Q
      state * ENNReal.ofReal (restoredOriginalAtomSpeed p output leaf site state) =
    restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon A state
  rw [restoredObservable_eq_indicator _ _ _ _ _ qMeas,
    restoredObservable_eq_indicator _ _ _ _ _ aMeas]
  by_cases contact : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations p.epsilon
  · rw [Set.indicator_of_mem contact, Set.indicator_of_mem contact]
    exact originalPayment (ActualODeletionContactReconstruction.prefixContactExpansion
      (output.word.trace leaf.1) input.presentations p.epsilon state)
  · rw [Set.indicator_of_notMem contact, Set.indicator_of_notMem contact, zero_mul]

/-- The SAME native angular mass consumes exactly the actual head's
original unpaid speed. The remaining original denominator, Gaussian,
contact support, leaf cell and all witnesses stay in the same packet. -/
theorem actual_c_three_sector_unpaid_speed_native_payment
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    let A := coveredGaussianAfterAtomRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv site
    let V := |Real.log p.epsilon| ^ Cv
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          let F := R.peel (Finset.univ.erase s)
          ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
            (port : fixed.incidence.Port),
            fixed.incidence.edgeForm (fixed.incidence.portEdge port) = .nonemptyEnd .fixed ∧
            (∀ atom : fixed.incidence.Atom,
              let p := nativePresentations R.data R.wf s R.full kindR shape
                (ActualNativeFreeSpine.canonicalFamily R.wf) atom
              (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                else p.topPortAtSlot 0) = port) ∧
            ∃ external : Option (F.data.incidence.Atom × F.data.incidence.Port),
              (∀ a p, external = some (a, p) →
                F.data.incidence.portAtom p = a ∧
                GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i)
                  (F.atom a) (F.port p)) ∧
              let event := framePortEvent R.data R.wf s port external
                (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
              ∃ (tailChoices : Choices (actualComponentSpine output leaf no33B i).2)
                (tailTheta : Angles (actualComponentSpine output leaf no33B i).2 d)
                (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞) →
                  ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence → ℝ≥0∞)
                (originalEdge : fixed.incidence.Edge → source.molecule.data.incidence.Edge)
                (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
                (free : ActualProfileCutTree.CutTree
                  (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
                  (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
                (next : CoSpine free),
                actualComponentSpine output leaf no33B i =
                  ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
                    CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) free next⟩ ∧
                (output.word.trace leaf.1).retainedAtomEmbedding (R.atom s) ∈
                  Finset.univ \ sourceSelectedAtoms output leaf no33B ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d R.data.incidence →
                    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
                  ∀ scalar current,
                    lift (fun b original => G original *
                      H b (actualComponentState output leaf no33B i d original) original) scalar current =
                    lift (fun b original => G original * H b current original) scalar current) ∧
                (∀ F G, (∀ b original, F b original ≤ G b original) →
                  ∀ scalar current, lift F scalar current ≤ lift G scalar current) ∧
                (∀ a : ℝ≥0∞, a ≠ ⊤ → ∀ F scalar current,
                  lift (fun b original => a * F b original) scalar current = a * lift F scalar current) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    R.data.incidence => event.indicator (fun current =>
                      lift (fun b original => G original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d
                      p.epsilon theta (fun obs => G obs.2 * H obs.1 obs.2) =
                    unweighted (actualComponentSpine output leaf no33B i).2 tailChoices R.full d
                      p.epsilon tailTheta (fun obs => event.indicator (fun current =>
                        lift (fun b original => G original * H b original) obs.1 current) obs.2)) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  ∀ scalar : ℝ≥0∞,
                    canonicalPrimitiveRestriction R.data R.wf s R.full kindR shape geometry
                      port external p.epsilon (farThreshold d p.epsilon) (nearThreshold d p.epsilon)
                      (fun current => lift (fun b original => G original * H b original)
                        scalar current)
                      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d fixed.incidence p.epsilon))) ∧
                (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  ∀ scalar : ℝ≥0∞,
                    canonicalCopiedPhaseSource R.data R.wf s R.full kindR shape geometry
                      p.epsilon input.tau
                      (fun edge => latticePosition
                        (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
                          (source.molecule.data.incidence.lineOfEdge (originalEdge edge)))))
                      (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d
                        source.molecule.data source.molecule.wellFormed.linePathWellFormed input.tau V
                          (source.molecule.data.incidence.lineOfEdge (originalEdge edge))) V
                      (fun current => lift (fun b original => G original * H b original)
                        scalar current)) ∧
                ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence → ℝ≥0∞,
                  Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                    (output.word.target leaf.1).incidence => H obs.1 obs.2) →
                  ∀ (scalar : ℝ≥0∞)
                    (freeState : Definition73AllEdgeRealAssociatedVariables d F.data.incidence),
                    canonicalCopiedPrimitiveSpeedPayment R.data R.wf s R.full kindR shape geometry
                      p.epsilon freeState
                      (fun current => lift (fun b original => G original * H b original) scalar current)
                      (fun current => lift (fun b original => A original * H b original)
                        scalar current) := by
  intro G A V
  have paid (state) : G state * ENNReal.ofReal
      (restoredOriginalAtomSpeed p output leaf site state) = A state :=
    restored_gaussian_unpaid_atom p hd two f0 finite output leaf no33B i X site lookup
      atoms three unselected choices orientations schedule theta beta Bq alpha Cv q ell
        before highest state
  have density (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞) :
      (fun b original => G original * (H b original * ENNReal.ofReal
        (restoredOriginalAtomSpeed p output leaf site original))) =
      (fun b original => A original * H b original) := by
    funext b original
    rw [mul_comm (H b original), ← mul_assoc, paid original]
  rcases actual_c_three_sector_speed_gaussian_native_payment p hd two f0 finite output
    leaf no33B i X site lookup atoms three kind unselected choices orientations schedule
      theta tau_same beta betaPositive q ell before highest T horizon Bq BqNonnegative
        solutionBound alpha Cv with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, tailChoices, tailTheta, lift, originalEdge, geometry, free, next,
      actualHead, remainingAtom, joint, monotoneLift, finiteMul, measurableLift, sameJ,
      primitive, phaseSource, angularPayment⟩
    refine Or.inr (Or.inr ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, tailChoices, tailTheta, lift, originalEdge, geometry, free, next,
      actualHead, remainingAtom, joint, monotoneLift, finiteMul, measurableLift, sameJ,
      primitive, phaseSource, ?_⟩)
    intro H hH scalar freeState
    have payment := angularPayment H hH scalar freeState
    rw [density H] at payment
    exact payment

/-- The actual masked restored source starts the SAME fixed-gamma
numerical induction with a finite original coefficient.  Its future
unpaid product is produced by the real trace; no density estimate is a
caller premise. This statement concerns the initial source, not an
integrated prefix. -/
theorem actual_restored_initial_gaussian_inventory
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq gamma : ℝ)
    (nonnegative : 0 ≤ beta) (gammaUpper : gamma ≤ beta / 10)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B 0
    let S0 := actualBuildPrefixSpine output leaf no33B 0
    let read := actualBuildPrefixState output leaf no33B 0 d state
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    let C := ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount)
    G state ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed S0.2 d read) ∧ G state ≠ ⊤ := by
  intro R S0 read G C
  let original := ActualODeletionContactReconstruction.prefixContactExpansion
    (output.word.trace leaf.1) input.presentations p.epsilon state
  have initial := covered_speed_gaussian_actual_prefix_unpaid_bound p hd two f0 finite
    output leaf no33B choices orientations schedule theta beta Bq nonnegative alpha Cv q ell
      before highest 0 (Or.inl rfl) state
  have endNonnegative : 0 ≤ ∑ edge ∈ source.molecule.data.incidence.endEdges,
      ‖(original.1 edge).2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have endDecay : ENNReal.ofReal (Real.exp (-(beta / 40) *
      ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg nonnegative (by norm_num))) endNonnegative
  have energyNonnegative : 0 ≤ ∑ edge ∈ R.data.incidence.bottomEndEdges,
      ‖(read.1 edge).2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have gammaBound : ENNReal.ofReal (Real.exp (-(beta / 10) *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have scale := mul_le_mul_of_nonneg_right gammaUpper energyNonnegative
    linarith
  have bound : G state ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed S0.2 d read) := by
    apply initial.trans
    apply ENNReal.div_le_div_right
    exact (mul_le_mul' (mul_le_mul' le_rfl endDecay) gammaBound).trans_eq
      (by rw [mul_one])
  refine ⟨bound, ?_⟩
  have tailPositive : 0 < nativeUnpaidSpeed S0.2 d read :=
    zero_lt_one.trans_le (native_unpaid_speed_one S0.2 d read)
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ne_of_gt (ENNReal.ofReal_pos.mpr tailPositive))) bound



section OriginalBottomMass

attribute [local instance] Fintype.ofFinite

private theorem original_bottom_box_gaussian_mass
    {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (center : M.BottomEnd → Position d) (radius : M.BottomEnd → ℝ) :
    let factors := fun bottom : M.BottomEnd => fun phase : PhasePoint d =>
      (Metric.closedBall (center bottom) (radius bottom)).indicator
        (fun _ => (1 : ℝ≥0∞)) phase.1 *
          ENNReal.ofReal (Real.exp (-gamma * ‖phase.2‖ ^ 2))
    (∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
      ∏ edge : M.BottomEnd, factors edge (bottom edge) ∂volume) =
      ∏ edge : M.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall (center edge) (radius edge)) *
          gaussianMass gamma d := by
  intro factors
  have measurableFactors (edge : M.BottomEnd) : Measurable (factors edge) := by
    exact (((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (by fun_prop))
  rw [volume_pi, FinitePiDensity.lintegral_pi_prod _ factors measurableFactors]
  apply Finset.prod_congr rfl
  intro edge _
  rw [phasePoint_volume_eq_prod]
  calc
    _ = (∫⁻ position : Position d,
          (Metric.closedBall (center edge) (radius edge)).indicator
            (fun _ => (1 : ℝ≥0∞)) position ∂volume) *
        ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) ∂volume :=
      lintegral_prod_mul
        (measurable_const.indicator measurableSet_closedBall).aemeasurable
        (by fun_prop)
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_closedBall, one_mul]
      rfl

private theorem original_source_box_gaussian_bound
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed) (epsilon gamma : ℝ)
    (gammaPositive : 0 < gamma) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (center : data.incidence.Edge → Position d) (radius : data.incidence.Edge → ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (box : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox data.incidence center radius)
    (density : ∀ state, U state ≤ C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, U state ∂actualSource data wf d epsilon) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (C * ∏ edge : data.incidence.BottomEnd,
          (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
            gaussianMass gamma d) ∧
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, U state ∂actualSource data wf d epsilon) ≠ ⊤ := by
  let factors := fun edge : data.incidence.BottomEnd => fun phase : PhasePoint d =>
    (Metric.closedBall (center edge.1) (radius edge.1)).indicator
      (fun _ => (1 : ℝ≥0∞)) phase.1 *
        ENNReal.ofReal (Real.exp (-gamma * ‖phase.2‖ ^ 2))
  let weight : Definition73BottomEndPhaseConfiguration d data.incidence → ℝ≥0∞ :=
    fun bottom => ∏ edge : data.incidence.BottomEnd, factors edge (bottom edge)
  have measurableFactor (edge : data.incidence.BottomEnd) : Measurable (factors edge) := by
    dsimp only [factors]
    exact (((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (by fun_prop))
  have measurableWeight : Measurable weight :=
    Finset.measurable_prod Finset.univ (fun edge _ =>
      (measurableFactor edge).comp (measurable_pi_apply edge))
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73BottomEndPhaseRestriction state.1
  have measurableReader : Measurable reader :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  let extensions := definition73RegularExtensionBottomSet (canonicalFamily wf) epsilon
    (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
  have bottomMap : (actualSource data wf d epsilon).map reader =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
        extensions := by
    have originalMap := (canonicalSchedule wf).definition73ScheduledRegularJointMeasure_restrict_map_bottom
      wf.linePathWellFormed (canonicalFamily wf) epsilon
      (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
      MeasurableSet.univ
    have sameFintype : Fintype.ofFinite data.incidence.BottomEnd =
        (inferInstance : Fintype data.incidence.BottomEnd) := Subsingleton.elim _ _
    rw [sameFintype] at originalMap
    simpa only [Measure.restrict_univ, actualSource, reader, extensions] using originalMap
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      U state ≤ C * weight (reader state) := by
    by_cases nonzero : U state = 0
    · rw [nonzero]
      exact bot_le
    · have inside := box state nonzero
      have weightEquals : weight (reader state) = ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
        have factorEquals (edge : data.incidence.BottomEnd) :
            factors edge (reader state edge) =
              ENNReal.ofReal (Real.exp (-gamma * ‖(state.1 edge.1).2‖ ^ 2)) := by
          have member : (state.1 edge.1).1 ∈ Metric.closedBall (center edge.1) (radius edge.1) := by
            simpa only [Metric.mem_closedBall, dist_eq_norm] using inside edge.1
          change (Metric.closedBall (center edge.1) (radius edge.1)).indicator
            (fun _ => (1 : ℝ≥0∞)) (state.1 edge.1).1 * _ = _
          rw [Set.indicator_of_mem member, one_mul]
          rfl
        change (∏ edge : data.incidence.BottomEnd, factors edge (reader state edge)) = _
        simp_rw [factorEquals]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
          ← Real.exp_sum, ← Finset.mul_sum]
        have sumEquals : (∑ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2) =
            ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
          letI : Fintype data.incidence.BottomEnd :=
            Finset.fintypeCoeSort data.incidence.bottomEndEdges
          calc
            _ = ∑ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2 := by
              apply Finset.sum_congr
              · ext edge
                simp only [Finset.mem_univ]
              · intro edge _
                rfl
            _ = _ := Finset.sum_coe_sort data.incidence.bottomEndEdges
              (fun edge : data.incidence.Edge => ‖(state.1 edge).2‖ ^ 2)
        exact congrArg (fun energy : ℝ => ENNReal.ofReal (Real.exp (-gamma * energy))) sumEquals
      exact (density state).trans_eq (congrArg (C * ·) weightEquals.symm)
  have rawBound : (∫⁻ state, U state ∂actualSource data wf d epsilon) ≤
      C * ∏ edge : data.incidence.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
          gaussianMass gamma d := by
    calc
      _ ≤ ∫⁻ state, C * weight (reader state) ∂actualSource data wf d epsilon :=
        lintegral_mono pointwise
      _ = C * ∫⁻ state, weight (reader state) ∂actualSource data wf d epsilon :=
        lintegral_const_mul' C _ finiteC
      _ = C * ∫⁻ bottom, weight bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
            extensions := by
        rw [← bottomMap, lintegral_map measurableWeight measurableReader]
      _ ≤ C * ∫⁻ bottom, weight bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
        mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) C
      _ = _ := congrArg (C * ·) (original_bottom_box_gaussian_mass data.incidence gamma
        (fun edge => center edge.1) (fun edge => radius edge.1))
  have finiteMass : (∏ edge : data.incidence.BottomEnd,
      (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
        gaussianMass gamma d) ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive d)
  have normalized := mul_le_mul_right rawBound
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
  exact ⟨normalized, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top finiteC finiteMass)) normalized⟩

/-- The literal initial Gaussian test has finite actual source mass. Its
spatial support is produced by the SAME original weighted prefix current,
not an added box indicator or a replacement measure. Every original empty
bottom coordinate and the exact associated epsilon factor remain. This is
the initial/base numerical value, not a whole-word or uniform rate. -/
theorem actual_restored_initial_gaussian_mass
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B 0
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    let C := ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount)
    let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
      (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdge p output leaf no33B 0 edge))))
    let radius := fun edge : R.data.incidence.Edge =>
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
          (source.molecule.data.incidence.lineOfEdge
            (actualPrefixSourceEdge p output leaf no33B 0 edge))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        (∫⁻ state, G state ∂actualSource R.data R.wf d p.epsilon) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        (C * ∏ edge : R.data.incidence.BottomEnd,
          (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
            gaussianMass gamma d) ∧
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        (∫⁻ state, G state ∂actualSource R.data R.wf d p.epsilon) ≠ ⊤ := by
  intro R G C center radius
  apply original_source_box_gaussian_bound R.data R.wf p.epsilon gamma gammaPositive
    C ENNReal.ofReal_ne_top center radius G
  · intro state nonzero
    have initialLiftNonzero :
        (coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
          orientations schedule theta beta q ell before highest 0 (Or.inr rfl)).1.lift
            (fun _ original => G original * 1) 0 state ≠ 0 := by
      change G state * 1 ≠ 0
      simpa only [mul_one] using nonzero
    exact covered_speed_gaussian_actual_prefix_position_box p hd two f0 finite output leaf
      no33B choices orientations schedule theta tau_same beta betaPositive q ell before highest
        T horizon Bq BqNonnegative solutionBound alpha Cv 0 (Or.inr rfl)
          (fun _ _ => 1) 0 state initialLiftNonzero
  · intro state
    have initial := (actual_restored_initial_gaussian_inventory p hd two f0 finite output leaf
      no33B choices orientations schedule theta beta Bq gamma betaPositive.le gammaUpper
        alpha Cv q ell before highest state).1
    have inverseBound :
        (ENNReal.ofReal (nativeUnpaidSpeed (actualBuildPrefixSpine output leaf no33B 0).2 d state))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_one (actualBuildPrefixSpine output leaf no33B 0).2 d state))
    exact initial.trans ((mul_le_mul_right inverseBound _).trans_eq (mul_one _))

end OriginalBottomMass


-- For an unaffected cut, the existing raw inverse reads BOTH supplied
-- outputs pointwise. The proof uses this exact cut's old inverse law;
-- no own-source AE fact is promoted to an arbitrary fixed fiber.
private theorem isolated_output_readback
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) (dimension : ℕ)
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
      (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection original) = pair := by
    rw [inverse]
    exact Prod.ext (MixedFixedRootComposition.outputState_wholeOf_true M path selection pair)
      (MixedFixedRootComposition.outputState_wholeOf_false M path selection pair)
  have recover := recoverOriginalCutPair_read M path selection dimension original
  rw [outputs] at recover
  rw [recover]
  exact outputs

private def isolatedFixedOriginalEdge
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection))
    (edge : (generalCutOutputData M path selection false).incidence.Edge) : M.incidence.Edge :=
  (MixedFixedRootComposition.unaffectedEdgeEquiv M path selection unaffected).symm
    (generalCutOutputEdgeEquiv M path selection false edge).val

-- The isolated child's ALL edges inherit the actual parent box, including
-- empty edges. The representatives and fields are fixed before states.
private theorem isolated_fixed_position_box
    (M : MoleculeData) (path : M.WellFormed) (selection : Finset M.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      path.linePathWellFormed selection)) (dimension : ℕ)
    (center : M.incidence.Edge → Position dimension) (radius : M.incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension M.incidence)
    (member : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox M.incidence center radius) :
    generalCutOutputState M path selection false
        (generalCutOriginalState path.linePathWellFormed path.parentAcyclic selection state) ∈
      ActualFreeSpatialBoxDescent.edgePositionBox
        (generalCutOutputData M path selection false).incidence
        (center ∘ isolatedFixedOriginalEdge M path selection unaffected)
        (radius ∘ isolatedFixedOriginalEdge M path selection unaffected) := by
  intro edge
  have read := MixedFixedRootComposition.phaseReader_unaffectedEdgeEquiv M path selection
    unaffected dimension state.1 (isolatedFixedOriginalEdge M path selection unaffected edge)
  dsimp only [isolatedFixedOriginalEdge] at read
  rw [Equiv.apply_symm_apply] at read
  change ‖((RawIncidence.OvSegment.GeneralCutPhaseReader.generalCutPhaseReader
      path.linePathWellFormed path.parentAcyclic selection dimension state.1)
      (generalCutOutputEdgeEquiv M path selection false edge).val).1 -
    center (isolatedFixedOriginalEdge M path selection unaffected edge)‖ ≤
      radius (isolatedFixedOriginalEdge M path selection unaffected edge)
  rw [read]
  exact member (isolatedFixedOriginalEdge M path selection unaffected edge)


section SelectedNumericalStep

-- A selected head is already removed from the unpaid inventory. The
-- SAME free reader preserves every remaining incoming-relative norm.
private theorem selected_unpaid_speed_le
    (M : MoleculeData) (path : M.WellFormed) (atom : M.incidence.Atom)
    {tree : ActualProfileCutTree.CutTree M path} (parentSpine : CoSpine tree)
    (freeTree : ActualProfileCutTree.CutTree
      (generalCutOutputData M path (Finset.univ.erase atom) true)
      (generalCutOutputData_wellFormed M path (Finset.univ.erase atom) true))
    (next : CoSpine freeTree)
    (selected : selectedAtoms parentSpine = insert atom
      ((selectedAtoms next).map (outputAtomEmbedding M path (Finset.univ.erase atom) true)))
    (dimension : ℕ) (epsilon : ℝ)
    (parent : Definition73AllEdgeRealAssociatedVariables dimension M.incidence)
    (regular : ∀ site, parent ∈
      (canonicalFamily path site).definition73RegularContactStateSet epsilon) :
    nativeUnpaidSpeed next dimension
      (ActualNativeKeptFreeReadback.freeReader M path (Finset.univ.erase atom) dimension parent) ≤
        nativeUnpaidSpeed parentSpine dimension parent := by
  let e := outputAtomEmbedding M path (Finset.univ.erase atom) true
  let inventory := (Finset.univ \ selectedAtoms next).map e
  have imageDifferent (site) : e site ≠ atom := by
    have member := (generalCutOutputAtomEquiv M path (Finset.univ.erase atom) true site).property
    change decide (e site ∈ Finset.univ.erase atom) = true at member
    exact (Finset.mem_erase.mp (of_decide_eq_true member)).1
  have subset : inventory ⊆ Finset.univ \ selectedAtoms parentSpine := by
    intro original member
    obtain ⟨site, unpaid, rfl⟩ := Finset.mem_map.mp member
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [selected]
    intro paid
    rcases Finset.mem_insert.mp paid with same | paid
    · exact imageDifferent site same
    · obtain ⟨other, paid, same⟩ := Finset.mem_map.mp paid
      have sameAtom : other = site := e.injective same
      exact (Finset.mem_sdiff.mp unpaid).2 (sameAtom ▸ paid)
  calc
    _ = ∏ site ∈ inventory,
        (1 + ‖((canonicalFamily path site).incomingPhasePair parent.1).1.2 -
          ((canonicalFamily path site).incomingPhasePair parent.1).2.2‖) := by
      dsimp only [nativeUnpaidSpeed, inventory]
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro site _
      exact congrArg (fun r : ℝ => 1 + r)
        (Section92ActualCanonicalOriginalHeadSpeed.actual_free_reader_incoming_relative_norm
          M path (Finset.univ.erase atom) dimension epsilon parent regular site)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ subset
      (fun _ _ => zero_le_one.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (fun _ _ _ => le_add_of_nonneg_right (norm_nonneg _))

-- This local step is used inside the actual numerical induction. Its
-- previous estimate is an IH; no whole-word rate or finite CPS is assumed.
private theorem selected_parent_gaussian_inventory_bound
    (M : MoleculeData) (path : M.WellFormed) (full : M.IsFull)
    (atom : M.incidence.Atom)
    {tree : ActualProfileCutTree.CutTree M path} (parentSpine : CoSpine tree)
    (freeTree : ActualProfileCutTree.CutTree
      (generalCutOutputData M path (Finset.univ.erase atom) true)
      (generalCutOutputData_wellFormed M path (Finset.univ.erase atom) true))
    (next : CoSpine freeTree)
    (selected : selectedAtoms parentSpine = insert atom
      ((selectedAtoms next).map (outputAtomEmbedding M path (Finset.univ.erase atom) true)))
    (node : PeelNode M path) (nodeCases : ActualPrefixNodeCases M path node)
    (sameSelection : node.selection = Finset.univ.erase atom)
    (dimension : ℕ) (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (C : ℝ≥0∞)
    (U : Definition73AllEdgeRealAssociatedVariables dimension M.incidence → ℝ≥0∞)
    (supported : ∀ parent, U parent ≠ 0 → ∀ site, parent ∈
      (canonicalFamily path site).definition73RegularContactStateSet epsilon)
    (previous : ∀ parent, U parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ M.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeed parentSpine dimension parent))
    (parent : Definition73AllEdgeRealAssociatedVariables dimension M.incidence)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData M path (Finset.univ.erase atom) true).incidence)
    (readback : (∀ site, parent ∈
      (canonicalFamily path site).definition73RegularContactStateSet epsilon) →
      ActualNativeKeptFreeReadback.freeReader M path (Finset.univ.erase atom) dimension parent = free) :
    U parent ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (generalCutOutputData M path (Finset.univ.erase atom) true).incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed next dimension free) := by
  by_cases nonzero : U parent ≠ 0
  · have contacts := supported parent nonzero
    have energy := Section92ActualOriginalPrefixBottomEnergy.actual_node_free_bottom_energy_le_of_cases
      M path full node nodeCases epsilon parent contacts
    rw [sameSelection, readback contacts] at energy
    have inventory := selected_unpaid_speed_le M path atom parentSpine freeTree next selected
      dimension epsilon parent contacts
    rw [readback contacts] at inventory
    have exponential : Real.exp (-gamma *
        ∑ edge ∈ M.incidence.bottomEndEdges, ‖(parent.1 edge).2‖ ^ 2) ≤
      Real.exp (-gamma *
        ∑ edge ∈ (generalCutOutputData M path (Finset.univ.erase atom) true).incidence.bottomEndEdges,
          ‖(free.1 edge).2‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      simpa only [neg_mul] using neg_le_neg
        (mul_le_mul_of_nonneg_left energy gammaNonnegative)
    exact (previous parent).trans
      ((ENNReal.div_le_div_right
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal exponential)) _).trans
          (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal inventory) _))
  · rw [not_ne_iff.mp nonzero]
    exact bot_le

theorem selected_o_gaussian_inventory_step {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma) (C : ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ site, parent ∈ (canonicalFamily R.wf site).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.normalSelect deletion shape next.1 next.2) dimension parent))
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence) :
    (current.afterSelectedO R deletion shape next epsilon).lift (fun _ original => G original)
        scalar free ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence.bottomEndEdges,
          ‖(free.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) := by
  let parent := restore deletion current.choices.1 epsilon free current.theta.1
  let b := flux deletion current.choices.1 free current.theta.1 * scalar
  let node : PeelNode R.data R.wf := ⟨Finset.univ.erase deletion.site.atom,
    fun tree next => .normalSelect deletion shape tree next⟩
  exact selected_parent_gaussian_inventory_bound R.data R.wf R.full deletion.site.atom
    (.normalSelect deletion shape next.1 next.2) next.1 next.2 rfl node
    (Or.inr (Or.inl ⟨child, deletion, shape, rfl⟩)) rfl dimension epsilon gamma gammaNonnegative C
    (fun state => current.lift (fun _ original => G original) b state)
    (supported b) (previous b) parent free
    (fun regular => ActualSelectedOReadback.freeReader_restore_of_original_regular deletion
      (canonicalFamily R.wf) current.choices.1 epsilon free current.theta.1 regular)

theorem selected_c_gaussian_inventory_step {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma) (C : ℝ≥0∞)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.collisionSelect R.wf site kind shape next.1 next.2) dimension parent))
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel (Finset.univ.erase site)).data.incidence) :
    (current.afterSelectedC R site kind shape next epsilon).lift (fun _ original => G original)
        scalar free ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ (R.peel (Finset.univ.erase site)).data.incidence.bottomEndEdges,
          ‖(free.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) := by
  let parent := ActualNormalCStepAngular.restore R.data R.wf site R.full kind shape
    current.choices.1 epsilon free current.theta.1
  let b := ActualNormalCStepAngular.flux R.data R.wf site R.full kind shape
    current.choices.1 free current.theta.1 * scalar
  let node : PeelNode R.data R.wf := ⟨Finset.univ.erase site,
    fun tree next => .collisionSelect R.wf site kind shape tree next⟩
  exact selected_parent_gaussian_inventory_bound R.data R.wf R.full site
    (.collisionSelect R.wf site kind shape next.1 next.2) next.1 next.2 rfl node
    (Or.inr (Or.inr ⟨site, kind, shape, rfl⟩)) rfl dimension epsilon gamma gammaNonnegative C
    (fun state => current.lift (fun _ original => G original) b state)
    (supported b) (previous b) parent free
    (fun regular => Section92ActualCanonicalPrefixJoint.selected_c_restore_reader R.data R.wf
      site R.full kind shape current.choices.1 epsilon free current.theta.1 regular)


-- The three kept {2} constructors consume their own published unit-mass
-- law inside THIS continuation. The structural case proof will be supplied
-- by the actual node dispatch; no unit bound or new kernel is a premise.
theorem two_kept_gaussian_inventory_step {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection)
    (two : match step with
      | .sameSideTwo _ _ _ => True
      | .mixedTwo _ _ _ _ _ _ _ _ => True
      | .twoC _ _ _ _ _ => True
      | _ => False)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeed (.kept selection step next.1 next.2) dimension parent))
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence) :
    let value := (current.afterKept R selection step next epsilon).lift
      (fun _ original => G original) scalar free
    value ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ value ≠ ⊤ := by
  intro value
  have unit : ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon) *
      step.kernel R.full dimension epsilon free Set.univ ≤ 1 := by
    cases step with
    | normalThree deletion shape => exact False.elim two
    | normalC site kind shape geometry => exact False.elim two
    | isolated selection unaffected => exact False.elim two
    | sameSideTwo deletion shape sameSide =>
        exact MixedFixedRootComposition.sameSideTwo_normalizedMass_le_one deletion shape sameSide R.full
          dimension epsilon free
    | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
        exact MixedFixedRootComposition.mixedTwo_normalizedMass_le_one deletion shape upper lower upperSide
          lowerSide upperFixed lowerFixed R.full dimension epsilon free
    | twoC site kind shape side sideShape =>
        exact MixedFixedRootComposition.twoC_normalizedMass_le_one site kind shape side sideShape R.full
          dimension epsilon free
  have bound := Section92ActualCanonicalPrefixJoint.own_unit_kernel_gaussian_inventory_step
    R.data R.wf R.full selection step next.1 next.2 dimension epsilon gamma gammaNonnegative
      C (fun parent => current.lift (fun _ original => G original) scalar parent)
        (supported scalar) (previous scalar) free unit
  change value ≤ _ at bound
  refine ⟨bound, ne_top_of_le_ne_top ?_ bound⟩
  apply ENNReal.div_ne_top
  · exact ENNReal.mul_ne_top finiteC ENNReal.ofReal_ne_top
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (zero_lt_one.trans_le (native_unpaid_speed_one next.2 dimension free)))


-- Literal canonical C kept operation in the actual numerical fold. Its
-- measurable integrand, support and previous bound are the local IH of
-- THIS current; no second lift or standalone chosen source is introduced.
theorem normal_c_kept_gaussian_inventory_step
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data site)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase site) (.normalC site kind shape geometry) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase site)).data.incidence) :
    let Cnext := volume (Set.Ioo a b) * collisionLocalizationMass gamma dimension * C
    let value := (current.afterKept R (Finset.univ.erase site)
      (.normalC site kind shape geometry) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ (Cnext * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase site)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ Cnext ≠ ⊤ ∧ value ≠ ⊤ := by
  intro Cnext value
  have measurableU : Measurable (fun parent =>
      current.lift (fun _ original => G original) scalar parent) :=
    (measurableCurrent (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have clocks (child : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence)
      (nonzero : current.lift (fun _ original => G original) scalar
        (recoverOriginalCutPair R.data R.wf (Finset.univ.erase site) dimension (free, child)) ≠ 0)
      (atom : (generalCutOutputData R.data R.wf (Finset.univ.erase site) false).incidence.Atom) :
      child.2 atom ∈ Set.Ioo a b := by
    have sameClock := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time R.data R.wf
      (Finset.univ.erase site) (free, child) atom
    rw [ActualNormalCFixedReadback.fixedAtom_original R.data R.wf site atom] at sameClock
    exact sameClock ▸ clock scalar _ nonzero
  have estimate := canonical_kept_gaussian_inventory_step (data := R.data) (wf := R.wf)
    (site := site) positiveDimension R.full kind shape geometry next.1 next.2
      epsilon gamma a b positive gammaPositive C finiteC free
        (fun parent => current.lift (fun _ original => G original) scalar parent)
          measurableU (supported scalar) (previous scalar) clocks
  refine ⟨estimate.1.trans_eq ?_, ?_, estimate.2⟩
  · dsimp only [Cnext]
    simp only [div_eq_mul_inv]
    ac_rfl
  · have windowFinite : volume (Set.Ioo a b) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top windowFinite (collisionLocalizationMass_ne_top gammaPositive)) finiteC


-- Literal normal O-three kept operation in the actual numerical fold. Its
-- measurable integrand, support and previous bound are the local IH of
-- THIS current; no second lift or standalone chosen source is introduced.
theorem normal_o_three_kept_gaussian_inventory_step
    {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma a b : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) / ENNReal.ofReal (nativeUnpaidSpeed
          (.kept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) next.1 next.2)
            dimension parent))
    (clock : ∀ scalar parent,
      current.lift (fun _ original => G original) scalar parent ≠ 0 →
        parent.2 deletion.site.atom ∈ Set.Ioo a b)
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension
      (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence) :
    let Cnext := volume (Set.Ioo a b) * collisionLocalizationMass gamma dimension * C
    let value := (current.afterKept R (Finset.univ.erase deletion.site.atom)
      (.normalThree deletion shape) next epsilon).lift
        (fun _ original => G original) scalar free
    value ≤ (Cnext * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel (Finset.univ.erase deletion.site.atom)).data.incidence.bottomEndEdges,
        ‖(free.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ Cnext ≠ ⊤ ∧ value ≠ ⊤ := by
  intro Cnext value
  have measurableU : Measurable (fun parent =>
      current.lift (fun _ original => G original) scalar parent) :=
    (measurableCurrent (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have clocks (child : Definition73AllEdgeRealAssociatedVariables dimension
      (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence)
      (nonzero : current.lift (fun _ original => G original) scalar
        (recoverOriginalCutPair R.data R.wf (Finset.univ.erase deletion.site.atom) dimension (free, child)) ≠ 0)
      (atom : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom) false).incidence.Atom) :
      child.2 atom ∈ Set.Ioo a b := by
    have sameClock := GeneralCutRecoveredOutputCoordinates.recoverOriginalCutPair_fixed_time R.data R.wf
      (Finset.univ.erase deletion.site.atom) (free, child) atom
    rw [ActualNormalCFixedReadback.fixedAtom_original R.data R.wf deletion.site.atom atom] at sameClock
    exact sameClock ▸ clock scalar _ nonzero
  have estimate := Section92ActualOriginalNormalThreeGaussianInventory.normal_three_gaussian_inventory_step
    deletion R.full shape next.1 next.2 positiveDimension
      epsilon gamma a b positive gammaPositive C finiteC free
        (fun parent => current.lift (fun _ original => G original) scalar parent)
          measurableU (supported scalar) (previous scalar) clocks
  refine ⟨estimate.1.trans_eq ?_, ?_, estimate.2⟩
  · dsimp only [Cnext]
    simp only [div_eq_mul_inv]
    ac_rfl
  · have windowFinite : volume (Set.Ioo a b) ≠ ⊤ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top windowFinite (collisionLocalizationMass_ne_top gammaPositive)) finiteC


-- Actual unaffected kept component: the fixed source carries its exact
-- missing bottom energy, including every empty bottom coordinate.
theorem isolated_kept_gaussian_inventory_step
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      R.wf.linePathWellFormed selection))
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection (.isolated selection unaffected) next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaPositive : 0 < gamma)
    (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (previous : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≤
      (C * ENNReal.ofReal (Real.exp (-gamma * ∑ edge ∈ R.data.incidence.bottomEndEdges,
        ‖(parent.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeed
          (.kept selection (.isolated selection unaffected) next.1 next.2) dimension parent))
    (scalar : ℝ≥0∞)
    (free : Definition73AllEdgeRealAssociatedVariables dimension (R.peel selection).data.incidence) :
    let B := generalCutOutputData R.data R.wf selection false
    let edgeOf := fun edge : B.incidence.Edge =>
      (MixedFixedRootComposition.unaffectedEdgeEquiv R.data R.wf selection unaffected).symm
        (generalCutOutputEdgeEquiv R.data R.wf selection false edge).val
    let mass := ∏ edge : B.incidence.BottomEnd,
      (volume : Measure (Position dimension))
        (Metric.closedBall (center (edgeOf edge.1)) (radius (edgeOf edge.1))) *
          gaussianMass gamma dimension
    let Cnext := ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      B.incidence epsilon) * (C * mass)
    let value := (current.afterKept R selection (.isolated selection unaffected) next epsilon).lift
      (fun _ original => G original) scalar free
    value ≤ (Cnext * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free) ∧ Cnext ≠ ⊤ ∧ value ≠ ⊤ := by
  intro B edgeOf mass Cnext value
  let U := fun parent => current.lift (fun _ original => G original) scalar parent
  let recover := fun child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence =>
    recoverOriginalCutPair R.data R.wf selection dimension (free, child)
  let tail := ENNReal.ofReal (nativeUnpaidSpeed next.2 dimension free)
  let freeGaussian := ENNReal.ofReal (Real.exp (-gamma *
    ∑ edge ∈ (R.peel selection).data.incidence.bottomEndEdges, ‖(free.1 edge).2‖ ^ 2))
  let D := (C * freeGaussian) / tail
  have measurableU : Measurable U :=
    (measurableCurrent (fun _ original => G original)
      (measurableG.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
  have tailPositive : 0 < nativeUnpaidSpeed next.2 dimension free :=
    zero_lt_one.trans_le (native_unpaid_speed_one next.2 dimension free)
  have finiteD : D ≠ ⊤ := ENNReal.div_ne_top
    (ENNReal.mul_ne_top finiteC ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_ne_zero_iff.mpr tailPositive)
  have reads (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :=
    isolated_output_readback R.data R.wf selection unaffected dimension (free, child)
  have fixedRead (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :
      generalCutOutputState R.data R.wf selection false
        (generalCutOriginalState R.wf.linePathWellFormed R.wf.parentAcyclic selection
          (recover child)) = child := congrArg Prod.snd (reads child)
  have freeRead (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :
      ActualNativeKeptFreeReadback.freeReader R.data R.wf selection dimension (recover child) = free :=
    ActualNativeKeptFreeReadback.freeReader_recover_of_full R.data R.wf selection dimension
      R.full (free, child)
  have childBox (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence)
      (nonzero : U (recover child) ≠ 0) :
      child ∈ ActualFreeSpatialBoxDescent.edgePositionBox B.incidence
        (center ∘ edgeOf) (radius ∘ edgeOf) := by
    have bound := isolated_fixed_position_box R.data R.wf selection unaffected dimension
      center radius (recover child) (boxed scalar _ nonzero)
    rw [fixedRead child] at bound
    exact bound
  have density (child : Definition73AllEdgeRealAssociatedVariables dimension B.incidence) :
      U (recover child) ≤ D * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ B.incidence.bottomEndEdges, ‖(child.1 edge).2‖ ^ 2)) := by
    by_cases nonzero : U (recover child) = 0
    · rw [nonzero]
      exact bot_le
    · have contact := supported scalar (recover child) nonzero
      have inventory := Section92ActualCanonicalPrefixJoint.native_unpaid_speed_after_kept_le
        R.data R.wf selection (.isolated selection unaffected) next.1 next.2
          dimension epsilon (recover child) contact
      rw [freeRead child] at inventory
      have energy := Section92ActualOriginalPrefixBottomEnergy.actual_isolated_bottom_energy_add
        R.data R.wf selection unaffected dimension (recover child)
      rw [freeRead child, fixedRead child] at energy
      have gaussianSplit : ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖((recover child).1 edge).2‖ ^ 2)) =
          freeGaussian * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ B.incidence.bottomEndEdges, ‖(child.1 edge).2‖ ^ 2)) := by
        rw [energy, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        rfl
      calc
        _ ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖((recover child).1 edge).2‖ ^ 2))) /
              ENNReal.ofReal (nativeUnpaidSpeed
                (.kept selection (.isolated selection unaffected) next.1 next.2)
                  dimension (recover child)) := previous scalar (recover child)
        _ ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖((recover child).1 edge).2‖ ^ 2))) / tail :=
          ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal inventory) _
        _ = _ := by
          rw [gaussianSplit]
          simp only [D, div_eq_mul_inv]
          ac_rfl
  have normalized := original_source_box_gaussian_bound B
    (generalCutOutputData_wellFormed R.data R.wf selection false) epsilon gamma gammaPositive
      D finiteD (center ∘ edgeOf) (radius ∘ edgeOf) (fun child => U (recover child))
        childBox density
  have pullback : value = ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      B.incidence epsilon) * (∫⁻ child, U (recover child) ∂actualSource B
        (generalCutOutputData_wellFormed R.data R.wf selection false) dimension epsilon) := by
    change ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
      (∫⁻ parent, U parent ∂(.isolated selection unaffected : KeptStep R.data R.wf selection).kernel
        R.full dimension epsilon free) = _
    rw [KeptStep.kernel, lintegral_recoveredStepKernel R.data R.wf selection R.full dimension
      (isolatedKernel B (generalCutOutputData_wellFormed R.data R.wf selection false)
        dimension epsilon) free measurableU]
    rfl
  have finiteMass : mass ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive dimension)
  refine ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top finiteC finiteMass), ?_⟩
  · rw [pullback]
    refine normalized.1.trans_eq ?_
    simp only [D, Cnext, mass, freeGaussian, tail, div_eq_mul_inv]
    ac_rfl
  · rw [pullback]
    exact normalized.2

-- Private helpers for the actualPrefix fold; no standalone rate interface.
private def GaussianInventory {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {spine : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R spine) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ scalar state,
    current.lift (fun _ original => G original) scalar state ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeed spine.2 dimension state)

private theorem gaussian_inventory_reindex {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {spine spine' : CoSpineOn R.data R.wf}
    (same : spine = spine') (current : CPSAt dimension R spine) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (inventory : GaussianInventory current gamma G) :
    GaussianInventory (current.reindexSpine same) gamma G := by
  cases same
  exact inventory

private theorem gaussian_inventory_undo_cast {target : MoleculeData} {dimension : ℕ}
    {R' R : FreeRemainder target} (same : R' = R) (spine' : CoSpineOn R'.data R'.wf)
    (current : CPSAt dimension R (Eq.mp (congrArg
      (fun R : FreeRemainder target => CoSpineOn R.data R.wf) same) spine')) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (inventory : GaussianInventory current gamma G) :
    GaussianInventory (current.undoRemainderCast same spine') gamma G := by
  cases same
  exact inventory

private theorem kept_gaussian_inventory_finite {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : R.data.incidence.Atom → ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom))
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (previous : GaussianInventory current gamma G) :
    GaussianInventory (current.afterKept R selection step next epsilon) gamma G := by
  rcases previous with ⟨C, finiteC, previous⟩
  cases step with
  | normalThree deletion shape =>
      let coefficient := volume (Set.Ioo (a deletion.site.atom) (b deletion.site.atom)) *
        collisionLocalizationMass gamma dimension * C
      have estimate := normal_o_three_kept_gaussian_inventory_step R deletion shape next current
        positiveDimension epsilon gamma (a deletion.site.atom) (b deletion.site.atom)
          positive gammaPositive C finiteC G measurableG measurableCurrent supported previous
            (fun scalar parent nonzero => clock scalar parent nonzero deletion.site.atom)
      refine ⟨coefficient, (estimate 0 (0, 0)).2.1, ?_⟩
      intro scalar state
      exact (estimate scalar state).1
  | normalC site kind shape geometry =>
      let coefficient := volume (Set.Ioo (a site) (b site)) *
        collisionLocalizationMass gamma dimension * C
      have estimate := normal_c_kept_gaussian_inventory_step R site kind shape geometry next current
        positiveDimension epsilon gamma (a site) (b site) positive gammaPositive C finiteC G
          measurableG measurableCurrent supported previous
            (fun scalar parent nonzero => clock scalar parent nonzero site)
      refine ⟨coefficient, (estimate 0 (0, 0)).2.1, ?_⟩
      intro scalar state
      exact (estimate scalar state).1
  | sameSideTwo deletion shape sameSide =>
      refine ⟨C, finiteC, ?_⟩
      intro scalar state
      exact (two_kept_gaussian_inventory_step R _ (.sameSideTwo deletion shape sameSide)
        (by trivial) next current epsilon gamma gammaPositive.le C finiteC G supported previous
          scalar state).1
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      refine ⟨C, finiteC, ?_⟩
      intro scalar state
      exact (two_kept_gaussian_inventory_step R _
        (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
          (by trivial) next current epsilon gamma gammaPositive.le C finiteC G supported previous
            scalar state).1
  | twoC site kind shape side sideShape =>
      refine ⟨C, finiteC, ?_⟩
      intro scalar state
      exact (two_kept_gaussian_inventory_step R _ (.twoC site kind shape side sideShape)
        (by trivial) next current epsilon gamma gammaPositive.le C finiteC G supported previous
          scalar state).1
  | isolated selection unaffected =>
      let B := generalCutOutputData R.data R.wf selection false
      let edgeOf := fun edge : B.incidence.Edge =>
        (MixedFixedRootComposition.unaffectedEdgeEquiv R.data R.wf selection unaffected).symm
          (generalCutOutputEdgeEquiv R.data R.wf selection false edge).val
      let mass := ∏ edge : B.incidence.BottomEnd,
        (volume : Measure (Position dimension))
          (Metric.closedBall (center (edgeOf edge.1)) (radius (edgeOf edge.1))) *
            gaussianMass gamma dimension
      let coefficient := ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
        B.incidence epsilon) * (C * mass)
      have estimate := isolated_kept_gaussian_inventory_step R selection unaffected next current
        epsilon gamma gammaPositive C finiteC G measurableG measurableCurrent center radius
          supported boxed previous
      refine ⟨coefficient, (estimate 0 (0, 0)).2.1, ?_⟩
      intro scalar state
      exact (estimate scalar state).1

private theorem selected_o_gaussian_inventory_finite {target child : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (deletion : ODeletion R.data child)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
      (R.peel (Finset.univ.erase deletion.site.atom)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase deletion.site.atom) next.1 (.leaf _ _),
        .normalSelect deletion shape next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ site, parent ∈ (canonicalFamily R.wf site).definition73RegularContactStateSet epsilon)
    (previous : GaussianInventory current gamma G) :
    GaussianInventory (current.afterSelectedO R deletion shape next epsilon) gamma G := by
  rcases previous with ⟨C, finiteC, previous⟩
  exact ⟨C, finiteC, selected_o_gaussian_inventory_step R deletion shape next current
    epsilon gamma gammaNonnegative C G supported previous⟩

private theorem selected_c_gaussian_inventory_finite {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (site : R.data.incidence.Atom)
    (kind : R.data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
      false).incidence.PieceIsThree Finset.univ Finset.univ)
    (next : CoSpineOn (R.peel (Finset.univ.erase site)).data
      (R.peel (Finset.univ.erase site)).wf)
    (current : CPSAt dimension R
      ⟨.cut (Finset.univ.erase site) next.1 (.leaf _ _),
        .collisionSelect R.wf site kind shape next.1 next.2⟩)
    (epsilon gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (previous : GaussianInventory current gamma G) :
    GaussianInventory (current.afterSelectedC R site kind shape next epsilon) gamma G := by
  rcases previous with ⟨C, finiteC, previous⟩
  exact ⟨C, finiteC, selected_c_gaussian_inventory_step R site kind shape next current
    epsilon gamma gammaNonnegative C G supported previous⟩

private theorem actual_prefix_zero_gaussian_inventory
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d) (beta Bq gamma : ℝ)
    (nonnegative : 0 ≤ beta) (gammaUpper : gamma ≤ beta / 10)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest 0 (Or.inr rfl)
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    GaussianInventory packet.1 gamma G := by
  intro packet G
  refine ⟨ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount), ENNReal.ofReal_ne_top, ?_⟩
  intro scalar state
  change G state ≤ _
  exact (actual_restored_initial_gaussian_inventory p hd two f0 finite output leaf no33B
    choices orientations schedule theta beta Bq gamma nonnegative gammaUpper alpha Cv
      q ell before highest state).1

-- Numeric consumption of the original chosen-operation readback.
-- This stays private to the actualPrefix fold; no new factory is defined.
private theorem gaussian_inventory_transport {target : MoleculeData} {dimension : ℕ}
    {R R' : FreeRemainder target} {spine : CoSpineOn R.data R.wf}
    {spine' : CoSpineOn R'.data R'.wf}
    {current : CPSAt dimension R spine} {current' : CPSAt dimension R' spine'}
    (sameR : R = R') (sameSpine : HEq spine spine') (sameCurrent : HEq current current')
    (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (inventory : GaussianInventory current gamma G) :
    GaussianInventory current' gamma G := by
  cases sameR
  have sameSpine' : spine = spine' := eq_of_heq sameSpine
  cases sameSpine'
  have sameCurrent' : current = current' := eq_of_heq sameCurrent
  cases sameCurrent'
  exact inventory

private theorem node_spine_readback
    {target : MoleculeData} (R : FreeRemainder target)
    (node' node : PeelNode R.data R.wf) (sameNode : node' = node)
    (next' : CoSpineOn (R.peel node'.selection).data (R.peel node'.selection).wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (sameNext : HEq next' next) :
    HEq (⟨.cut node'.selection next'.1 (.leaf _ _), node'.node next'.1 next'.2⟩ :
      CoSpineOn R.data R.wf)
      (⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ :
        CoSpineOn R.data R.wf) := by
  cases sameNode
  have nextEq : next' = next := eq_of_heq sameNext
  cases nextEq
  exact HEq.rfl

private theorem same_head_lift
    {target : MoleculeData} {dimension : ℕ} {R : FreeRemainder target}
    {spine' spine : CoSpineOn R.data R.wf}
    (head' : CPSAt dimension R spine') (head : CPSAt dimension R spine)
    (sameSpine : HEq spine' spine) (sameHead : HEq head' head) :
    head'.lift = head.lift := by
  have spineEq : spine' = spine := eq_of_heq sameSpine
  cases spineEq
  have headEq : head' = head := eq_of_heq sameHead
  cases headEq
  rfl

private theorem actual_node_gaussian_inventory_finite
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAt dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineOn afterR.data afterR.wf}
    (after : CPSAt dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : R.data.incidence.Atom → ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom))
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (previous : GaussianInventory current gamma G)
    (readback : Section92ActualOriginalPrefixTransitionReadback.AfterActualNodeReadback
      R node next epsilon current after) : GaussianInventory after gamma G := by
  classical
  unfold Section92ActualOriginalPrefixTransitionReadback.AfterActualNodeReadback at readback
  rcases readback with kept | selectedO | selectedC
  · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let selection := Classical.choose certificate
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec certificate)
    change node = PeelNode.ofKept selection step at nodeEq
    have spineRead := node_spine_readback R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_lift head' current spineRead headRead
    have headMeasurable : head'.JointMeasurable := by
      intro F measurableF
      change Measurable (fun state : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
        head'.lift F state.1 state.2)
      rw [liftEq]
      exact measurableCurrent F measurableF
    have headSupported : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        ∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon := by
      simpa only [liftEq] using supported
    have headClock : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        ∀ atom, state.2 atom ∈ Set.Ioo (a atom) (b atom) := by
      simpa only [liftEq] using clock
    have headBox : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
      simpa only [liftEq] using boxed
    have headInventory : GaussianInventory head' gamma G :=
      gaussian_inventory_transport rfl spineRead.symm headRead.symm gamma G previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNode R.data R.wf => R.peel n.selection) nodeEq).symm.trans sameR.symm
    have inventory := kept_gaussian_inventory_finite R selection step next' head'
      positiveDimension epsilon gamma positive gammaPositive G measurableG headMeasurable
        headSupported a b headClock center radius headBox headInventory
    exact gaussian_inventory_transport remainderEq (nextRead.trans sameNext) afterRead.symm gamma G inventory
  · rcases selectedO with
      ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let child := Classical.choose certificate
    let deletion : ODeletion R.data child :=
      Classical.choose (Classical.choose_spec certificate)
    let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
    change node = ⟨Finset.univ.erase deletion.site.atom,
      fun free tail => .normalSelect deletion shape free tail⟩ at nodeEq
    have spineRead := node_spine_readback R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_lift head' current spineRead headRead
    have headMeasurable : head'.JointMeasurable := by
      intro F measurableF
      change Measurable (fun state : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
        head'.lift F state.1 state.2)
      rw [liftEq]
      exact measurableCurrent F measurableF
    have headSupported : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        ∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon := by
      simpa only [liftEq] using supported
    have headClock : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        ∀ atom, state.2 atom ∈ Set.Ioo (a atom) (b atom) := by
      simpa only [liftEq] using clock
    have headBox : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
      simpa only [liftEq] using boxed
    have headInventory : GaussianInventory head' gamma G :=
      gaussian_inventory_transport rfl spineRead.symm headRead.symm gamma G previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNode R.data R.wf => R.peel n.selection) nodeEq).symm.trans sameR.symm
    have inventory := selected_o_gaussian_inventory_finite R deletion shape next' head'
      epsilon gamma gammaPositive.le G headSupported headInventory
    exact gaussian_inventory_transport remainderEq (nextRead.trans sameNext) afterRead.symm gamma G inventory
  · rcases selectedC with
      ⟨notKept, notSelectedO, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let site := Classical.choose certificate
    let kind : R.data.incidence.atomKind site = .C :=
      Classical.choose (Classical.choose_spec certificate)
    let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
        false).incidence.PieceIsThree Finset.univ Finset.univ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
    change node = ⟨Finset.univ.erase site,
      fun free tail => .collisionSelect R.wf site kind shape free tail⟩ at nodeEq
    have spineRead := node_spine_readback R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_lift head' current spineRead headRead
    have headMeasurable : head'.JointMeasurable := by
      intro F measurableF
      change Measurable (fun state : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
        head'.lift F state.1 state.2)
      rw [liftEq]
      exact measurableCurrent F measurableF
    have headSupported : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        ∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon := by
      simpa only [liftEq] using supported
    have headClock : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        ∀ atom, state.2 atom ∈ Set.Ioo (a atom) (b atom) := by
      simpa only [liftEq] using clock
    have headBox : ∀ scalar state,
        head'.lift (fun _ original => G original) scalar state ≠ 0 →
        state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
      simpa only [liftEq] using boxed
    have headInventory : GaussianInventory head' gamma G :=
      gaussian_inventory_transport rfl spineRead.symm headRead.symm gamma G previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNode R.data R.wf => R.peel n.selection) nodeEq).symm.trans sameR.symm
    have inventory := selected_c_gaussian_inventory_finite R site kind shape next' head'
      epsilon gamma gammaPositive.le G headSupported headInventory
    exact gaussian_inventory_transport remainderEq (nextRead.trans sameNext) afterRead.symm gamma G inventory



-- This source fragment consumes the unique same-choice NATIVE readback.
-- It is not compiled or installed until its fixed INPUT arrives.

-- A numerical inventory of THIS current, with a specified scalar cost.
-- The full actual-prefix consumer below produces the cost from the
-- original chosen operations before choices, theta and state are read.
private def GaussianInventoryAt {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {spine : CoSpineOn R.data R.wf}
    (current : CPSAt dimension R spine) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) : Prop :=
  C ≠ ⊤ ∧ ∀ scalar state,
    current.lift (fun _ original => G original) scalar state ≤
      (C * ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeed spine.2 dimension state)

private theorem gaussian_inventory_at_reindex {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {spine spine' : CoSpineOn R.data R.wf}
    (same : spine = spine') (current : CPSAt dimension R spine) (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) (inventory : GaussianInventoryAt current gamma G C) :
    GaussianInventoryAt (current.reindexSpine same) gamma G C := by
  cases same
  exact inventory

private def keptGaussianCost {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) : ℝ≥0∞ :=
  match step with
  | .normalThree deletion _ =>
      volume (Set.Ioo (a deletion.site.atom) (b deletion.site.atom)) *
        collisionLocalizationMass gamma dimension
  | .normalC site _ _ _ =>
      volume (Set.Ioo (a site) (b site)) * collisionLocalizationMass gamma dimension
  | .sameSideTwo _ _ _ => 1
  | .mixedTwo _ _ _ _ _ _ _ _ => 1
  | .twoC _ _ _ _ _ => 1
  | .isolated selected unaffected =>
      let B := generalCutOutputData R.data R.wf selected false
      let edgeOf := fun edge : B.incidence.Edge =>
        (MixedFixedRootComposition.unaffectedEdgeEquiv R.data R.wf selected unaffected).symm
          (generalCutOutputEdgeEquiv R.data R.wf selected false edge).val
      ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension B.incidence epsilon) *
        ∏ edge : B.incidence.BottomEnd,
          (volume : Measure (Position dimension))
            (Metric.closedBall (center (edgeOf edge.1)) (radius (edgeOf edge.1))) *
              gaussianMass gamma dimension

private theorem keptGaussianCost_ne_top {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection) (epsilon gamma : ℝ)
    (gammaPositive : 0 < gamma) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) :
    keptGaussianCost R selection step epsilon gamma a b center radius ≠ ⊤ := by
  cases step with
  | normalThree deletion shape =>
      exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (collisionLocalizationMass_ne_top gammaPositive)
  | normalC site kind shape geometry =>
      exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (collisionLocalizationMass_ne_top gammaPositive)
  | sameSideTwo deletion shape sameSide => exact ENNReal.one_ne_top
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      exact ENNReal.one_ne_top
  | twoC site kind shape side sideShape => exact ENNReal.one_ne_top
  | isolated selected unaffected =>
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      apply ENNReal.prod_ne_top
      intro edge _
      exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
        (gaussianMass_ne_top gammaPositive dimension)

private theorem kept_gaussian_inventory_at_cost {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection)
    (next : CoSpineOn (R.peel selection).data (R.peel selection).wf)
    (current : CPSAt dimension R
      ⟨.cut selection next.1 (.leaf _ _), .kept selection step next.1 next.2⟩)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : R.data.incidence.Atom → ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom))
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (C : ℝ≥0∞) (previous : GaussianInventoryAt current gamma G C) :
    GaussianInventoryAt (current.afterKept R selection step next epsilon) gamma G
      (keptGaussianCost R selection step epsilon gamma a b center radius * C) := by
  have finiteCost := keptGaussianCost_ne_top R selection step epsilon gamma gammaPositive
    a b center radius
  refine ⟨ENNReal.mul_ne_top finiteCost previous.1, ?_⟩
  intro scalar state
  cases step with
  | normalThree deletion shape =>
      exact (normal_o_three_kept_gaussian_inventory_step R deletion shape next current
        positiveDimension epsilon gamma (a deletion.site.atom) (b deletion.site.atom)
          positive gammaPositive C previous.1 G measurableG measurableCurrent supported previous.2
            (fun scalar parent nonzero => clock scalar parent nonzero deletion.site.atom)
              scalar state).1
  | normalC site kind shape geometry =>
      exact (normal_c_kept_gaussian_inventory_step R site kind shape geometry next current
        positiveDimension epsilon gamma (a site) (b site) positive gammaPositive C previous.1 G
          measurableG measurableCurrent supported previous.2
            (fun scalar parent nonzero => clock scalar parent nonzero site) scalar state).1
  | sameSideTwo deletion shape sameSide =>
      simpa only [keptGaussianCost, one_mul] using
        (two_kept_gaussian_inventory_step R _ (.sameSideTwo deletion shape sameSide)
          (by trivial) next current epsilon gamma gammaPositive.le C previous.1 G supported
            previous.2 scalar state).1
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed =>
      simpa only [keptGaussianCost, one_mul] using
        (two_kept_gaussian_inventory_step R _
          (.mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed)
            (by trivial) next current epsilon gamma gammaPositive.le C previous.1 G supported
              previous.2 scalar state).1
  | twoC site kind shape side sideShape =>
      simpa only [keptGaussianCost, one_mul] using
        (two_kept_gaussian_inventory_step R _ (.twoC site kind shape side sideShape)
          (by trivial) next current epsilon gamma gammaPositive.le C previous.1 G supported
            previous.2 scalar state).1
  | isolated selected unaffected =>
      refine (isolated_kept_gaussian_inventory_step R selection unaffected next current
        epsilon gamma gammaPositive C previous.1 G measurableG measurableCurrent center radius
          supported boxed previous.2 scalar state).1.trans_eq ?_
      dsimp only [keptGaussianCost]
      simp only [div_eq_mul_inv]
      ac_rfl


private def nodeGaussianCost {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) : ℝ≥0∞ :=
  if kept : ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), node = PeelNode.ofKept selection step then
    keptGaussianCost R (Classical.choose kept) (Classical.choose (Classical.choose_spec kept))
      epsilon gamma a b center radius
  else 1

private theorem nodeGaussianCost_ne_top {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf) (epsilon gamma : ℝ)
    (gammaPositive : 0 < gamma) (a b : R.data.incidence.Atom → ℝ)
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) :
    nodeGaussianCost R node epsilon gamma a b center radius ≠ ⊤ := by
  unfold nodeGaussianCost
  split_ifs with kept
  · exact keptGaussianCost_ne_top R _ _ epsilon gamma gammaPositive a b center radius
  · exact ENNReal.one_ne_top

private theorem keptGaussianCost_center_eq {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center center' : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) :
    keptGaussianCost R selection step epsilon gamma a b center radius =
      keptGaussianCost R selection step epsilon gamma a b center' radius := by
  cases step with
  | normalThree deletion shape => rfl
  | normalC site kind shape geometry => rfl
  | sameSideTwo deletion shape sameSide => rfl
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed => rfl
  | twoC site kind shape side sideShape => rfl
  | isolated selected unaffected =>
      simp only [keptGaussianCost]
      simp_rw [Measure.addHaar_closedBall_center]

private theorem nodeGaussianCost_center_eq {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center center' : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) :
    nodeGaussianCost R node epsilon gamma a b center radius =
      nodeGaussianCost R node epsilon gamma a b center' radius := by
  unfold nodeGaussianCost
  split_ifs with kept
  · exact keptGaussianCost_center_eq R _ _ epsilon gamma a b center center' radius
  · rfl

private theorem gaussian_inventory_at_transport {target : MoleculeData} {dimension : ℕ}
    {R R' : FreeRemainder target} {spine : CoSpineOn R.data R.wf}
    {spine' : CoSpineOn R'.data R'.wf}
    {current : CPSAt dimension R spine} {current' : CPSAt dimension R' spine'}
    (sameR : R = R') (sameSpine : HEq spine spine') (same : HEq current current')
    (gamma : ℝ)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (C : ℝ≥0∞) (inventory : GaussianInventoryAt current gamma G C) :
    GaussianInventoryAt current' gamma G C := by
  cases sameR
  cases (eq_of_heq sameSpine)
  cases (eq_of_heq same)
  exact inventory

private theorem actual_node_gaussian_inventory_at_cost
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAt dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineOn afterR.data afterR.wf}
    (after : CPSAt dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (positiveDimension : 0 < dimension) (epsilon gamma : ℝ)
    (positive : 0 < epsilon) (gammaPositive : 0 < gamma)
    (G : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableG : Measurable G) (measurableCurrent : current.JointMeasurable)
    (supported : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon)
    (a b : R.data.incidence.Atom → ℝ)
    (clock : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom))
    (center : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ)
    (boxed : ∀ scalar parent, current.lift (fun _ original => G original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius)
    (C : ℝ≥0∞) (previous : GaussianInventoryAt current gamma G C)
    (readback : Section92ActualOriginalPrefixTransitionReadback.AfterActualNodeReadback
      R node next epsilon current after) :
    GaussianInventoryAt after gamma G
      (nodeGaussianCost R node epsilon gamma a b center radius * C) := by
  classical
  unfold Section92ActualOriginalPrefixTransitionReadback.AfterActualNodeReadback at readback
  rcases readback with kept | selectedO | selectedC
  · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let selection := Classical.choose certificate
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec certificate)
    change node = PeelNode.ofKept selection step at nodeEq
    have spineRead := node_spine_readback R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_lift head' current spineRead headRead
    have headMeasurable : head'.JointMeasurable := by
      intro F measurableF
      change Measurable (fun state : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence =>
        head'.lift F state.1 state.2)
      rw [liftEq]
      exact measurableCurrent F measurableF
    have headInventory : GaussianInventoryAt head' gamma G C :=
      gaussian_inventory_at_transport rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNode R.data R.wf => R.peel n.selection) nodeEq).symm.trans sameR.symm
    have bound := kept_gaussian_inventory_at_cost R selection step next' head'
      positiveDimension epsilon gamma positive gammaPositive G measurableG headMeasurable
        (by simpa only [liftEq] using supported) a b (by simpa only [liftEq] using clock)
          center radius (by simpa only [liftEq] using boxed) C headInventory
    have transported := gaussian_inventory_at_transport remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G _ bound
    simpa only [nodeGaussianCost, dite_eq_left certificate, selection, step] using transported
  · rcases selectedO with
      ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let child := Classical.choose certificate
    let deletion : ODeletion R.data child := Classical.choose (Classical.choose_spec certificate)
    let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase deletion.site.atom)
        false).incidence.PieceIsThree Finset.univ Finset.univ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
    change node = ⟨Finset.univ.erase deletion.site.atom,
      fun free tail => .normalSelect deletion shape free tail⟩ at nodeEq
    have spineRead := node_spine_readback R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_lift head' current spineRead headRead
    have headInventory : GaussianInventoryAt head' gamma G C :=
      gaussian_inventory_at_transport rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNode R.data R.wf => R.peel n.selection) nodeEq).symm.trans sameR.symm
    have bound : GaussianInventoryAt (head'.afterSelectedO R deletion shape next' epsilon)
        gamma G C := by
      refine ⟨previous.1, ?_⟩
      exact selected_o_gaussian_inventory_step R deletion shape next' head' epsilon gamma
        gammaPositive.le C G (by simpa only [liftEq] using supported) headInventory.2
    have transported := gaussian_inventory_at_transport remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G C bound
    simpa only [nodeGaussianCost, dite_eq_right notKept, one_mul] using transported
  · rcases selectedC with
      ⟨notKept, notSelectedO, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    let site := Classical.choose certificate
    let kind : R.data.incidence.atomKind site = .C := Classical.choose (Classical.choose_spec certificate)
    let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
        false).incidence.PieceIsThree Finset.univ Finset.univ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec certificate))
    change node = ⟨Finset.univ.erase site,
      fun free tail => .collisionSelect R.wf site kind shape free tail⟩ at nodeEq
    have spineRead := node_spine_readback R _ node nodeEq.symm next' next nextRead
    have liftEq := same_head_lift head' current spineRead headRead
    have headInventory : GaussianInventoryAt head' gamma G C :=
      gaussian_inventory_at_transport rfl spineRead.symm headRead.symm gamma G C previous
    have remainderEq : R.peel _ = afterR :=
      (congrArg (fun n : PeelNode R.data R.wf => R.peel n.selection) nodeEq).symm.trans sameR.symm
    have bound : GaussianInventoryAt (head'.afterSelectedC R site kind shape next' epsilon)
        gamma G C := by
      refine ⟨previous.1, ?_⟩
      exact selected_c_gaussian_inventory_step R site kind shape next' head' epsilon gamma
        gammaPositive.le C G (by simpa only [liftEq] using supported) headInventory.2
    have transported := gaussian_inventory_at_transport remainderEq (nextRead.trans sameNext)
      afterRead.symm gamma G C bound
    simpa only [nodeGaussianCost, dite_eq_right notKept, one_mul] using transported


private def actualPrefixGaussianStepCost
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (gamma : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  if more : n + 1 < (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length then
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let node := Classical.choose (actual_build_prefix_head output leaf no33B n more)
    let a := fun atom : R.data.incidence.Atom =>
      (((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
          (input.tau.1 : ℝ)
    let b := fun atom : R.data.incidence.Atom =>
      ((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
          (input.tau.1 : ℝ)
    let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
      (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdge p output leaf no33B n edge))))
    let radius := fun edge : R.data.incidence.Edge =>
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
          (source.molecule.data.incidence.lineOfEdge
            (actualPrefixSourceEdge p output leaf no33B n edge))
    nodeGaussianCost R node p.epsilon gamma a b center radius
  else 1

private theorem actualPrefixGaussianStepCost_ne_top
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (gamma : ℝ) (gammaPositive : 0 < gamma)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (n : ℕ) :
    actualPrefixGaussianStepCost p output leaf no33B gamma alpha Cv n ≠ ⊤ := by
  unfold actualPrefixGaussianStepCost
  split_ifs with more
  · exact nodeGaussianCost_ne_top _ _ _ _ gammaPositive _ _ _ _
  · exact ENNReal.one_ne_top

private def actualPrefixGaussianCost
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (Bq gamma : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      ∏ j ∈ Finset.range n, actualPrefixGaussianStepCost p output leaf no33B gamma alpha Cv j

private theorem actualPrefixGaussianCost_ne_top
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (Bq gamma : ℝ) (gammaPositive : 0 < gamma)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (n : ℕ) :
    actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n ≠ ⊤ := by
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.prod_ne_top
  intro j _
  exact actualPrefixGaussianStepCost_ne_top p output leaf no33B gamma gammaPositive alpha Cv j

private theorem actualPrefixGaussianCost_succ
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (Bq gamma : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) :
    actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv (n + 1) =
      actualPrefixGaussianStepCost p output leaf no33B gamma alpha Cv n *
        actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n := by
  simp only [actualPrefixGaussianCost, Finset.prod_range_succ]
  ac_rfl


private theorem actualPrefixGaussianStepCost_alpha_eq
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (gamma : ℝ)
    (alpha alpha' : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) :
    actualPrefixGaussianStepCost p output leaf no33B gamma alpha Cv n =
      actualPrefixGaussianStepCost p output leaf no33B gamma alpha' Cv n := by
  unfold actualPrefixGaussianStepCost
  split_ifs with more
  · exact nodeGaussianCost_center_eq _ _ _ _ _ _ _ _ _
  · rfl

private theorem actualPrefixGaussianCost_alpha_eq
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (Bq gamma : ℝ)
    (alpha alpha' : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) :
    actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n =
      actualPrefixGaussianCost p output leaf no33B Bq gamma alpha' Cv n := by
  unfold actualPrefixGaussianCost
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount) * value)
  apply Finset.prod_congr rfl
  intro j _
  exact actualPrefixGaussianStepCost_alpha_eq p output leaf no33B gamma alpha alpha' Cv j

private theorem gaussian_inventory_actual_prefix_cost
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (guard : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n guard
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    GaussianInventoryAt packet.1 gamma G
      (actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n) := by
  intro packet G
  let Q := coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta
  let originalSupport := fun original nonzero =>
    covered_weighted_graph_restored_nonzero_regular p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta q ell before highest original nonzero
  let actualRun := actualPrefix p output leaf no33B choices theta Q originalSupport
  change GaussianInventoryAt (actualRun n guard).1 gamma G
    (actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n)
  have allPrefixes : ∀ n bound, GaussianInventoryAt (actualRun n bound).1 gamma G
      (actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n) := by
    intro index
    induction index with
    | zero =>
        intro bound
        refine ⟨actualPrefixGaussianCost_ne_top p output leaf no33B Bq gamma
          gammaPositive alpha Cv 0, ?_⟩
        intro scalar state
        change G state ≤ _
        have initial := (actual_restored_initial_gaussian_inventory p hd two f0 finite output
          leaf no33B choices orientations schedule theta beta Bq gamma betaPositive.le
            gammaUpper alpha Cv q ell before highest state).1
        rw [(actual_build_prefix_zero output leaf no33B).2 d state] at initial
        simpa only [actualPrefixGaussianCost, Finset.range_zero, Finset.prod_empty, mul_one,
          G] using initial
    | succ index previousInventory =>
        intro bound
        have more : index + 1 <
            (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
              (outputMolecule output.word leaf)).length := bound.resolve_right (by omega)
        let previous := actualRun index (Or.inl (by omega))
        let R := actualBuildPrefixFreeRemainder output leaf no33B index
        let exposed := actual_build_prefix_head output leaf no33B index more
        let node := Classical.choose exposed
        let remainder := Classical.choose_spec exposed
        let sameR := Classical.choose remainder
        let facts := Classical.choose_spec remainder
        let next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
            CoSpineOn R.data R.wf) sameR)
              (actualBuildPrefixSpine output leaf no33B (index + 1))
        let head := previous.1.reindexSpine facts.2.1
        have nodeRead := Section92ActualOriginalPrefixTransitionReadback.actual_prefix_step_readback
          p output leaf no33B choices theta Q originalSupport index more
        change ActualPrefixNodeCases R.data R.wf node ∧
          HEq next (actualBuildPrefixSpine output leaf no33B (index + 1)) ∧
          HEq head previous.1 ∧ _ ∧
          Section92ActualOriginalPrefixTransitionReadback.AfterActualNodeReadback
            R node next p.epsilon head (actualRun (index + 1) (Or.inl more)).1 at nodeRead
        have liftEq : head.lift = previous.1.lift := by
          funext F scalar state
          exact CPSAt.reindexSpine_lift facts.2.1 previous.1 F scalar state
        have measurableG : Measurable G :=
          (covered_speed_gaussian_same_lift_joint p hd two f0 finite output leaf no33B
            choices orientations schedule theta tau_same beta betaPositive q ell before highest
              T horizon Bq BqNonnegative solutionBound alpha Cv index previous.1.lift
                previous.2.joint).1
        have measurableHead : head.JointMeasurable := by
          intro F measurableF
          change Measurable (fun state : ℝ≥0∞ ×
              Definition73AllEdgeRealAssociatedVariables d R.data.incidence =>
            head.lift F state.1 state.2)
          rw [liftEq]
          exact previous.2.joint_measurable F measurableF
        have sourceSupport : ∀ scalar state,
            head.lift (fun _ original => G original) scalar state ≠ 0 →
            (∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet
              p.epsilon) ∧
            ∀ atom, state.2 atom ∈ Set.Ioo
              ((((source.molecule.data.layers.atomLayer
                ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
                  (input.tau.1 : ℝ))
              (((source.molecule.data.layers.atomLayer
                ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
                  (input.tau.1 : ℝ)) := by
          intro scalar state nonzero
          rw [liftEq] at nonzero
          exact covered_speed_gaussian_actual_prefix_source_support p hd two f0 finite output
            leaf no33B choices orientations schedule theta tau_same beta betaPositive q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (by omega)) (fun _ _ => 1) scalar state
                  (by simpa only [mul_one, previous, actualRun, Q, originalSupport, G,
                    coveredWeightedActualPrefix] using nonzero)
        let a := fun atom : R.data.incidence.Atom =>
          (((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
              (input.tau.1 : ℝ)
        let b := fun atom : R.data.incidence.Atom =>
          ((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
              (input.tau.1 : ℝ)
        let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
          (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
            (source.molecule.data.incidence.lineOfEdge
              (actualPrefixSourceEdge p output leaf no33B index edge))))
        let radius := fun edge : R.data.incidence.Edge =>
          ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
            source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
              (source.molecule.data.incidence.lineOfEdge
                (actualPrefixSourceEdge p output leaf no33B index edge))
        have boxed : ∀ scalar state,
            head.lift (fun _ original => G original) scalar state ≠ 0 →
            state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
          intro scalar state nonzero
          rw [liftEq] at nonzero
          exact covered_speed_gaussian_actual_prefix_position_box p hd two f0 finite output
            leaf no33B choices orientations schedule theta tau_same beta betaPositive q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (by omega)) (fun _ _ => 1) scalar state
                  (by simpa only [mul_one, previous, actualRun, Q, originalSupport, G,
                    coveredWeightedActualPrefix] using nonzero)
        have headInventory : GaussianInventoryAt head gamma G
            (actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv index) :=
          gaussian_inventory_at_reindex facts.2.1 previous.1 gamma G
            (actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv index)
              (previousInventory (Or.inl (by omega)))
        have folded := actual_node_gaussian_inventory_at_cost R node next head
          (actualRun (index + 1) (Or.inl more)).1 sameR nodeRead.2.1
            (by omega) p.epsilon gamma p.epsilon_positive gammaPositive G measurableG measurableHead
              (fun scalar state nonzero => (sourceSupport scalar state nonzero).1)
              a b (fun scalar state nonzero => (sourceSupport scalar state nonzero).2)
              center radius boxed
              (actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv index)
                headInventory nodeRead.2.2.2.2
        rw [actualPrefixGaussianCost_succ]
        simpa only [actualPrefixGaussianStepCost, dite_eq_left more, R, exposed, node,
          a, b, center, radius] using folded
  exact allPrefixes n guard

private theorem gaussian_inventory_actual_prefix_finite
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (guard : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n guard
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    GaussianInventory packet.1 gamma G := by
  intro packet G
  let cost := actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n
  have produced := gaussian_inventory_actual_prefix_cost p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard
  exact ⟨cost, produced.1, produced.2⟩


-- This consumes the same actualPrefix finite inventory, once its unique
-- chosen-operation INPUT is fixed. It is a sector integral, not a uniform
-- whole-Q estimate: original high tails and lattice summation remain.
theorem covered_speed_gaussian_actual_word_sector_finite
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B
      choices orientations schedule theta beta Bq alpha Cv
    unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf) d p.epsilon
      theta (fun obs => G obs.2) ≠ ⊤ := by
  intro G
  let n := (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
    (outputMolecule output.word leaf)).length - 1
  have guard : n < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0 := by dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainder output leaf no33B n
  let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta q ell before highest n guard
  obtain ⟨C, finiteC, inventory⟩ := gaussian_inventory_actual_prefix_finite p hd two f0 finite
    output leaf no33B choices orientations schedule theta tau_same beta betaPositive gamma
      gammaPositive gammaUpper q ell before highest T horizon Bq BqNonnegative
        solutionBound alpha Cv n guard
  let U := fun state => packet.1.lift (fun _ original => G original) 1 state
  let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdge p output leaf no33B n edge))))
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdge p output leaf no33B n edge))
  have boxed : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro state nonzero
    exact covered_speed_gaussian_actual_prefix_position_box p hd two f0 finite output
      leaf no33B choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard (fun _ _ => 1)
          1 state (by simpa only [mul_one] using nonzero)
  have density : ∀ state, U state ≤ C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    intro state
    have inverse : (ENNReal.ofReal
        (nativeUnpaidSpeed (actualBuildPrefixSpine output leaf no33B n).2 d state))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_one (actualBuildPrefixSpine output leaf no33B n).2 d state))
    refine (inventory 1 state).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul_right inverse _).trans_eq (mul_one _)
  have integralFinite := (original_source_box_gaussian_bound R.data R.wf p.epsilon gamma
    gammaPositive C finiteC center radius U boxed density).2
  have terminal := covered_speed_gaussian_actual_terminal_integral p hd two f0 finite
    output leaf no33B choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ _ => 1)
  have final : unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf)
      d p.epsilon theta (fun obs => G obs.2 * 1) ≠ ⊤ := by
    rw [terminal]
    simpa only [mul_one, U] using integralFinite
  simpa only [mul_one] using final

/-- The real same-current C-three event consumes the finite inventory
produced by the actualPrefix fold. Its original gain/links alternatives
remain, and the Gaussian and unpaid tail remain at the original free
value. The two original source families supply the logarithmic box. -/
theorem covered_speed_gaussian_actual_c_three_primitive_event_gain
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false)
    (choices : Choices (wordSpine output leaf no33B).2)
    (orientations : Orientations (wordSpine output leaf no33B).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (fixedWidth : PositiveLayerWidth)
    (widthHorizon : (p.L : ℝ) * (fixedWidth.1 : ℝ) = T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (sourceIndex : PositiveCumulantLayerIndex p.L)
    (sourceMember : source.ExactIsFRepresentative (p.fParameters sourceIndex) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters sourceIndex))
    (dimensionSame : p.scaleDimension = d) (finalTime : (p.finalTime : ℝ) ≤ T)
    (radiusSmall : p.epsilon ≤ Classical.choose
      (Section92ActualOriginalPlusLogTubeRadius.exists_uniform_original_plus_log_tube_radius
        d p.L p.Gamma T Cv (by omega : 1 ≤ d)))
    (small : p.epsilon ≤ Real.exp (-ActualCompositeWeakEventGain.thresholdCoefficient d fixedWidth)) :
    InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms ∨
      ((∃ (old : (output.word.target leaf.1).incidence.Atom)
          (q p e1 : (output.word.target leaf.1).incidence.Port),
          GoodnessContext.EarlierLivePort ((outputMolecule output.word leaf).take i) old q ∧
          X.IsFixedPort e1 ∧ X.IsFreePort p ∧
          (output.word.target leaf.1).incidence.portAtom p = site ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
        ∃ p q : (output.word.target leaf.1).incidence.Port,
          X.EndPairAt site p q ∧
          LinksEdges (goodnessContext input output.word leaf).links
            ((output.word.target leaf.1).incidence.portEdge p)
            ((output.word.target leaf.1).incidence.portEdge q)) ∨
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ (kindR : R.data.incidence.atomKind s = .C)
          (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.PieceIsThree
            Finset.univ Finset.univ)
          (geometry : ActualMixedNormalAngularPrefix.CGeometry R.data s)
          (freeTree : ActualProfileCutTree.CutTree
            (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
            (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
          (next : CoSpine freeTree),
          actualComponentSpine output leaf no33B i =
            ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) freeTree (.leaf _ _),
              .kept (Finset.univ.erase s) (.normalC s kindR shape geometry) freeTree next⟩ ∧
          let n := (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
            ((outputMolecule output.word leaf).drop (i + 1))).length
          let guard : n < (refinePlan (normalThreeSelect output leaf)
            (outputMolecule output.word leaf)).length ∨ n = 0 :=
            Or.inl (by simpa only [n, Nat.zero_add, refinePlan] using
              (refined_three_suffix_shorter (normalThreeSelect output leaf)
                (outputMolecule output.word leaf) 0 i X lookup three))
          let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
            orientations schedule theta beta q ell before highest n guard
          let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
            orientations schedule theta beta Bq alpha Cv
          let P := max (((d : ℝ) + 1) * Cv + 1)
            (max (max 1 (max ((d : ℝ) * Cv + 1) (2 * Cv + 1)) + 1)
              (((d : ℝ) + 1) * max 0 Cv + Sum.elim (fun _ => 3) (fun _ => 2) geometry))
          ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
            ∀ (scalar : ℝ≥0∞)
              (free : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData R.data R.wf (Finset.univ.erase s) true).incidence),
              ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                  (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence p.epsilon) *
                (∫⁻ current, packet.1.lift (fun _ original => G original) scalar current
                  ∂(KeptStep.normalC (wf := R.wf) s kindR shape geometry).kernel R.full d p.epsilon free) ≤
                ENNReal.ofReal (p.epsilon ^ initialLinkUpsilon d * |Real.log p.epsilon| ^ (P + 1)) *
                  ((C / ENNReal.ofReal (nativeUnpaidSpeed next d free)) *
                    ENNReal.ofReal (Real.exp (-gamma *
                      ∑ edge ∈ (generalCutOutputData R.data R.wf (Finset.univ.erase s) true).incidence.bottomEndEdges,
                        ‖(free.1 edge).2‖ ^ 2))) := by
  have positiveL : (0 : ℝ) < (p.L : ℝ) := Nat.cast_pos.mpr (by have := p.L_positive; omega)
  have tauBound : (input.tau.1 : ℝ) ≤ (fixedWidth.1 : ℝ) := by
    rw [tau_same]
    exact _root_.le_of_mul_le_mul_left (horizon.trans_eq widthHorizon.symm) positiveL
  have actualSmall : p.epsilon ≤ Real.exp
      (-ActualCompositeWeakEventGain.thresholdCoefficient d input.tau) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg
      (ActualCompositeWeakEventGain.thresholdCoefficient_mono d input.tau fixedWidth tauBound)))
  rcases restored_weighted_covered_c_three_fixed_event_or_original_payment p hd two f0 finite
    output leaf no33B i X site lookup atoms three kind unselected choices orientations schedule
      theta beta q ell before highest with marked | linked | native
  · exact Or.inl marked
  · exact Or.inr (Or.inl linked)
  · rcases native with ⟨s, read, kindR, shape, port, fixedPort, nativeSlot, external,
      ownsExternal, originalEvent, _otherLift⟩
    let R := actualComponentFreeRemainder output leaf no33B i
    let n := (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))).length
    have shorter : n < (refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length := by
      simpa only [n, Nat.zero_add, refinePlan] using
        refined_three_suffix_shorter (normalThreeSelect output leaf)
          (outputMolecule output.word leaf) 0 i X lookup three
    let guard : n < (refinePlan (normalThreeSelect output leaf)
        (outputMolecule output.word leaf)).length ∨ n = 0 := Or.inl shorter
    let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta q ell before highest n guard
    let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
      orientations schedule theta beta Bq alpha Cv
    obtain ⟨s', read', _kind', _shape', freeTree, next, head⟩ :=
      actual_unselected_c_three_frame_head output leaf no33B i X site lookup atoms three kind unselected
    have sameSite : s' = s := R.atom.injective (read'.trans read.symm)
    subst s'
    let geometry := Classical.choice (exists_collisionGeometry R.data R.wf s R.full kindR shape)
    have actualHead : actualBuildPrefixSpine output leaf no33B n =
        ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) freeTree (.leaf _ _),
          CoSpine.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) freeTree next⟩ := head
    refine Or.inr (Or.inr ⟨s, read, kindR, shape, geometry, freeTree, next, actualHead, ?_⟩)
    have remainderSame : actualBuildPrefixFreeRemainder output leaf no33B n = R :=
      (actual_component_remainder_eq_build_prefix output leaf no33B i).symm
    obtain ⟨C, finiteC, inventory⟩ := gaussian_inventory_reindex actualHead packet.1 gamma G
      (gaussian_inventory_actual_prefix_finite p hd two f0 finite output leaf no33B choices
        orientations schedule theta tau_same beta betaPositive gamma gammaPositive gammaUpper q ell
          before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard)
    refine ⟨C, finiteC, ?_⟩
    intro scalar free
    let U := fun current => packet.1.lift (fun _ original => G original) scalar current
    have previous : ∀ current, U current ≤
        (C * ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(current.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeed
            (.kept (Finset.univ.erase s) (.normalC s kindR shape geometry) freeTree next) d current) := by
      intro current
      have bound := inventory scalar current
      rw [CPSAt.reindexSpine_lift] at bound
      convert bound using 1; rfl
    obtain ⟨qMeas, gMeas, ratio, sector⟩ := covered_speed_gaussian_reweight_data p hd two f0 finite
      output leaf no33B choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
    have gQNonzero : ∀ original, G original ≠ 0 →
        coveredWeightedGraphRestoredTest p hd two f0 finite output leaf no33B choices orientations
          schedule theta beta original ≠ 0 := by
      intro original nonzero zeroQ
      have cancel := ratio original
      rw [zeroQ, zero_mul] at cancel
      exact nonzero cancel.symm
    have joint := (covered_speed_gaussian_same_lift_joint p hd two f0 finite output leaf no33B
      choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
        Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
    have eventSupport : ∀ current, U current ≠ 0 →
        current ∈ framePortEvent R.data R.wf s port external
          (farThreshold d p.epsilon) (nearThreshold d p.epsilon) := by
      intro current nonzero
      exact packet.1.support packet.2.zero G (actualBuildPrefixState output leaf no33B n d) joint
        (fun current => current ∈ framePortEvent R.data R.wf s port external
          (farThreshold d p.epsilon) (nearThreshold d p.epsilon))
        (fun original nonzero => originalEvent original (gQNonzero original nonzero))
        (fun _ _ => 1) scalar current (by simpa only [mul_one, U] using nonzero)
    have eventSame : (framePortEvent R.data R.wf s port external
        (farThreshold d p.epsilon) (nearThreshold d p.epsilon)).indicator U = U := by
      funext current
      by_cases nonzero : U current ≠ 0
      · exact Set.indicator_of_mem (eventSupport current nonzero) _
      · rw [not_ne_iff.mp nonzero]
        exact Set.indicator_apply_eq_zero.mpr (fun _ => not_ne_iff.mp nonzero)
    have measurableU : Measurable U :=
      (packet.2.joint_measurable (fun _ original => G original)
        (gMeas.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
    have measurableW : Measurable ((framePortEvent R.data R.wf s port external
        (p.epsilon ^ initialLinkUpsilon d) (p.epsilon ^ (1 - initialLinkUpsilon d))).indicator U) := by
      have base : Measurable ((framePortEvent R.data R.wf s port external
          (farThreshold d p.epsilon) (nearThreshold d p.epsilon)).indicator U) := by
        rw [eventSame]
        exact measurableU
      simpa only [farThreshold, initialLinkFarFactor, nearThreshold, Real.rpow_eq_pow] using base
    have sourceSupport : ∀ current, U current ≠ 0 →
        (∀ atom, current ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
        ∀ atom, current.2 atom ∈ Set.Ioo
          ((((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
              (input.tau.1 : ℝ))
          (((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
              (input.tau.1 : ℝ)) := by
      intro current nonzero
      exact covered_speed_gaussian_actual_prefix_source_support p hd two f0 finite output leaf no33B
        choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
          Bq BqNonnegative solutionBound alpha Cv n guard (fun _ _ => 1) scalar current
            (by simpa only [mul_one, U] using nonzero)
    have clocks : ∀ free child, U (recoverOriginalCutPair R.data R.wf (Finset.univ.erase s) d
        (free, child)) ≠ 0 → child.2 ∈ definition73RealAssociatedTimeDomain
          (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).layers input.tau := by
      intro free child nonzero
      have window := (sourceSupport _ nonzero).2 s
      have layer : (R.data.layers.atomLayer s).val =
          (source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom s))).val := by
        convert ActualWordCanonicalPrefixPhysicalLayers.actual_build_prefix_atomLayer_original
          output leaf no33B n (Or.inr shorter) s using 1 <;> rfl
      rw [← layer] at window
      exact recovered_child_timeDomain_of_site_window R.data R.wf s shape input.tau free child window
    obtain ⟨originalEdge, originalBox⟩ := actual_weighted_component_sector_box p hd two f0 finite
      output leaf no33B i X site lookup atoms three kind unselected choices orientations schedule
        theta beta q ell before highest s read
    let Cx := Section92ActualOriginalPlusLogTubeRadius.originalPlusLogTubeExponent d p.L Cv
    let centers := fun edge => latticePosition (alpha
      (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
        (source.molecule.data.incidence.lineOfEdge (originalEdge edge))))
    have radiusBound := (Classical.choose_spec
      (Section92ActualOriginalPlusLogTubeRadius.exists_uniform_original_plus_log_tube_radius
        d p.L p.Gamma T Cv (by omega : 1 ≤ d))).2.2 p dimensionSame rfl rfl radiusSmall
          finalTime sourceIndex source sourceMember source.molecule.wellFormed.linePathWellFormed
    have boxes : ∀ current, U current ≠ 0 →
        let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
        ∀ edge, ‖(child.1 edge).1 - centers edge‖ ≤ |Real.log p.epsilon| ^ Cx ∧
          ‖(child.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
      intro current nonzero
      apply packet.1.support packet.2.zero G (actualBuildPrefixState output leaf no33B n d) joint
        (fun current => let child := ActualNormalCFixedReadback.actualFixedReader R.data R.wf s current
          ∀ edge, ‖(child.1 edge).1 - centers edge‖ ≤ |Real.log p.epsilon| ^ Cx ∧
            ‖(child.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) _
        (fun _ _ => 1) scalar current (by simpa only [mul_one, U] using nonzero)
      intro original gNonzero child edge
      have box := originalBox alpha (|Real.log p.epsilon| ^ Cv)
        (Real.rpow_nonneg (abs_nonneg _) _) original (gQNonzero original gNonzero)
          (sector original gNonzero).1 (sector original gNonzero).2 edge
      refine ⟨box.1.trans ?_, box.2⟩
      simpa only [← tau_same, Cx] using radiusBound
        (source.molecule.data.incidence.lineOfEdge (originalEdge edge))
    have upsilonUpper : initialLinkUpsilon d ≤ (1 / 3 : ℝ) := by
      calc
        _ = (3 : ℝ) ^ (-(d : ℤ) - 1) := rfl
        _ ≤ (3 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = (1 / 3 : ℝ) := by norm_num
    have gain := canonical_kept_composite_inventory_step R.data R.wf s hd R.full kindR shape
      geometry freeTree next port fixedPort external p.epsilon gamma p.epsilon_positive
        gammaPositive.le input.tau actualSmall (initialLinkUpsilon d)
          ⟨initialLinkUpsilon_pos d, by linarith⟩ C finiteC free Cx Cv centers U measurableU
            measurableW (fun current nonzero => (sourceSupport current nonzero).1) previous clocks boxes
    rw [show (framePortEvent R.data R.wf s port external
        (p.epsilon ^ initialLinkUpsilon d) (p.epsilon ^ (1 - initialLinkUpsilon d))).indicator U = U by
      simpa only [farThreshold, initialLinkFarFactor, nearThreshold, Real.rpow_eq_pow] using eventSame] at gain
    simpa only [U, packet, G, n, guard, R] using gain



private def actualWordSectorGaussianCost
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (Bq gamma Cv : ℝ) : ℝ≥0∞ :=
  let n := (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length - 1
  let R := actualBuildPrefixFreeRemainder output leaf no33B n
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdge p output leaf no33B n edge))
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
    (actualPrefixGaussianCost p output leaf no33B Bq gamma (fun _ => 0) Cv n *
      ∏ edge : R.data.incidence.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall 0 (radius edge.1)) * gaussianMass gamma d)

private theorem actualWordSectorGaussianCost_ne_top
    (output : Output constants input) (leaf : Leaf output.word) (no33B : NoThirtyThreeB output)
    (Bq gamma Cv : ℝ) (gammaPositive : 0 < gamma) :
    actualWordSectorGaussianCost p output leaf no33B Bq gamma Cv ≠ ⊤ := by
  unfold actualWordSectorGaussianCost
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.mul_ne_top
  · exact actualPrefixGaussianCost_ne_top p output leaf no33B Bq gamma gammaPositive
      (fun _ => 0) Cv _
  · apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive d)

private theorem actual_word_sector_le_constructed_cost
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    ∀ (choices : Choices (wordSpine output leaf no33B).2)
        (orientations : Orientations (wordSpine output leaf no33B).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : Angles (wordSpine output leaf no33B).2 d),
        wordPairing output leaf no33B choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
            p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv) ≤ actualWordSectorGaussianCost p output leaf no33B Bq gamma Cv := by
  let n := (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length ∨ n = 0 := by dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainder output leaf no33B n
  let cost := actualPrefixGaussianCost p output leaf no33B Bq gamma alpha Cv n
  let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdge p output leaf no33B n edge))))
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdge p output leaf no33B n edge))
  let mass := ∏ edge : R.data.incidence.BottomEnd,
    (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
      gaussianMass gamma d
  let C := ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
    (cost * mass)
  have finiteCost : cost ≠ ⊤ :=
    actualPrefixGaussianCost_ne_top p output leaf no33B Bq gamma gammaPositive alpha Cv n
  have coefficientSame : C = actualWordSectorGaussianCost p output leaf no33B Bq gamma Cv := by
    dsimp only [C, cost, mass, actualWordSectorGaussianCost]
    rw [actualPrefixGaussianCost_alpha_eq p output leaf no33B Bq gamma alpha (fun _ => 0) Cv n]
    simp_rw [Measure.addHaar_closedBall_center]
    rfl
  intro choices orientations schedule theta
  rw [← coefficientSame]
  let packet := coveredWeightedActualPrefix p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTest p hd two f0 finite output leaf no33B choices
    orientations schedule theta beta Bq alpha Cv
  have inventory := gaussian_inventory_actual_prefix_cost p hd two f0 finite output leaf no33B
    choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard
  let U := fun state => packet.1.lift (fun _ original => G original) 1 state
  have boxed : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro state nonzero
    exact covered_speed_gaussian_actual_prefix_position_box p hd two f0 finite output
      leaf no33B choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard (fun _ _ => 1)
          1 state (by simpa only [mul_one] using nonzero)
  have density : ∀ state, U state ≤ cost * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    intro state
    have inverse : (ENNReal.ofReal
        (nativeUnpaidSpeed (actualBuildPrefixSpine output leaf no33B n).2 d state))⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_one (actualBuildPrefixSpine output leaf no33B n).2 d state))
    refine (inventory.2 1 state).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul_right inverse _).trans_eq (mul_one _)
  have normalized := (original_source_box_gaussian_bound R.data R.wf p.epsilon gamma
    gammaPositive cost finiteCost center radius U boxed density).1
  have terminal := covered_speed_gaussian_actual_terminal_integral p hd two f0 finite
    output leaf no33B choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ _ => 1)
  change unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf)
    d p.epsilon theta (fun obs => G obs.2) ≤ C
  have final : unweighted (wordSpine output leaf no33B).2 choices (targetFull output leaf)
      d p.epsilon theta (fun obs => G obs.2 * 1) ≤ C := by
    rw [terminal]
    simpa only [mul_one, U, C, mass] using normalized
  simpa only [mul_one] using final


/-- One actual full sector pairing has a finite numerical bound BEFORE
all selected choices, orientations, schedules and angles. Its coefficient
is constructed from the literal actualPrefix cost product and terminal
bottom mass, including empty coordinates and every original epsilon factor.
No sharp whole-word rate or absorption of logarithmic costs is asserted. -/
theorem covered_speed_gaussian_actual_word_sector_uniform_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (choices : Choices (wordSpine output leaf no33B).2)
        (orientations : Orientations (wordSpine output leaf no33B).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : Angles (wordSpine output leaf no33B).2 d),
        wordPairing output leaf no33B choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
            p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv) ≤ C := by
  refine ⟨actualWordSectorGaussianCost p output leaf no33B Bq gamma Cv,
    actualWordSectorGaussianCost_ne_top p output leaf no33B Bq gamma Cv gammaPositive, ?_⟩
  exact actual_word_sector_le_constructed_cost p hd two f0 finite output leaf no33B tau_same
    beta betaPositive gamma gammaPositive gammaUpper q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv


/-- One constructed coefficient precedes ALL original lattice labels,
choices, orientations, schedules and angles. Translation invariance removes
only the closed-ball centres of the already proved actual cost and terminal
mass. Physical radii, epsilon factors and empty coordinates stay literal;
no C^m or sharp/uniform-time rate is asserted. -/
theorem covered_speed_gaussian_actual_word_sector_uniform_lattice_bound
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : Choices (wordSpine output leaf no33B).2)
        (orientations : Orientations (wordSpine output leaf no33B).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : Angles (wordSpine output leaf no33B).2 d),
        wordPairing output leaf no33B choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussian.sectorSpeedGaussianTest
            p hd two f0 finite output leaf no33B choices orientations theta beta Bq alpha Cv) ≤ C := by
  refine ⟨actualWordSectorGaussianCost p output leaf no33B Bq gamma Cv,
    actualWordSectorGaussianCost_ne_top p output leaf no33B Bq gamma Cv gammaPositive, ?_⟩
  intro alpha
  exact actual_word_sector_le_constructed_cost p hd two f0 finite output leaf no33B tau_same
    beta betaPositive gamma gammaPositive gammaUpper q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv


end SelectedNumericalStep

end
end Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEvent
