module

public import Boltzmann.Molecule.ActualNestedRootSource

/-!
# Actual nested full-bond chain and copy families

The independently constructed FF family uses the actual second-free selected
chains. FX uses translated residual copies on FIRST-free bonds minus those
second-free bonds; classes with no second-free bond retain their first-free
selected chain and its one native root. The original first-fixed coordinates
do not occur in this FX carrier. Empty class groups and empty bond complements
are retained. Exact unit normalizations are proved from the residual measures,
not inferred from diagonal support or assumed source compatibility.

The pointwise full-parent join retains every supplied FF/FX bond coordinate.
Its root specialization agrees with the existing actual root join, so a later
consumer may keep the first-fixed fiber at the WHOLE reconstructed parent-free
tuple. This module does not claim the radial/printed-flux source identity,
independent canonical child-bond identification for old stars, or P8.18 closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedFullBondKernel

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open ActualUnionFirstSourceSplit ActualSecondUnionAllocation ActualSecondUnionChainProduct
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)

local notation "C" => OriginalClass data wf first child
local notation "CP" => FreeRootClass data wf first child
local notation "CZ" => FixedRootClass data wf first child
local notation "Seg" c => canonicalOriginalSegment wf.linePathWellFormed (Subtype.val c)
local notation "A" c => firstFreeBonds data wf first child c
local notation "B" c => secondFreeBonds data wf first child c
local notation "ABond" c => FirstFreeBond data wf first child c

/-- Literal original labels selected by the ACTUAL second-free output. -/
abbrev FFBond (edgeClass : C) := SelectedBond (Seg edgeClass) (B edgeClass)

/-- FX is inside the FIRST-free carrier, never all-original minus FF. -/
abbrev FXBond (edgeClass : C) := {bond : ABond edgeClass // bond.val ∉ B edgeClass}

/-- The nonempty actual second-free class itself supplies the copy anchor. -/
def secondFreeAnchor (edgeClass : CP) : FFBond data wf first child edgeClass.val :=
  ⟨Classical.choose edgeClass.property, Classical.choose_spec edgeClass.property⟩

/-- An empty-FF class still has a genuine first-free bond and native root. -/
def emptyFXAnchor (edgeClass : CZ) : FXBond data wf first child edgeClass.val :=
  ⟨firstFreeAnchor data wf first child edgeClass.val, by
    rw [secondFreeBonds_eq_empty data wf first child edgeClass]
    simp⟩

/-- Exact original-bond reindexing when the actual FF subset is empty. -/
def emptyBondEquiv (edgeClass : CZ) :
    (ABond edgeClass.val) ≃ FXBond data wf first child edgeClass.val where
  toFun bond := ⟨bond, by
    rw [secondFreeBonds_eq_empty data wf first child edgeClass]
    simp⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv bond := by
    apply Subtype.ext
    rfl

variable (d : ℕ)

abbrev FullFFPhases := ∀ edgeClass : CP,
  FFBond data wf first child edgeClass.val → PhasePoint d

abbrev FullFXPhases := ∀ edgeClass : C,
  FXBond data wf first child edgeClass → PhasePoint d

abbrev CopyPhases := ∀ edgeClass : CP,
  FXBond data wf first child edgeClass.val → PhasePoint d

abbrev EmptyPhases := ∀ edgeClass : CZ,
  FXBond data wf first child edgeClass.val → PhasePoint d

local notation "FF" => FullFFPhases data wf first child d
local notation "FX" => FullFXPhases data wf first child d
local notation "XP" => CopyPhases data wf first child d
local notation "XZ" => EmptyPhases data wf first child d
local notation "RF" => CP → PhasePoint d
local notation "RX" => CZ → PhasePoint d

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance fixedRootVolume_sigmaFinite : SigmaFinite (volume : Measure RX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

def constantFF (roots : RF) : FF := fun edgeClass _ => roots edgeClass

theorem measurable_constantFF : Measurable (constantFF data wf first child d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    measurable_pi_apply edgeClass

/-- Independent stable selected chain on each actual nonempty FF class. -/
def fullFFChain : Measure FF :=
  Measure.pi fun edgeClass : CP =>
    selectedChainMeasure (Seg edgeClass.val) (B edgeClass.val) d edgeClass.property

private theorem embedding_ff_constant (edgeClass : CP) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : FFBond data wf first child edgeClass.val => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (secondFreeAnchor data wf first child edgeClass)

/-- Exact one-native-root normalization of the independently formed FF family. -/
theorem fullFFChain_eq_root_map :
    fullFFChain data wf first child d =
      (volume : Measure RF).map (constantFF data wf first child d) := by
  letI : ∀ edgeClass : CP, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root => fun _ : FFBond data wf first child edgeClass.val => root)) :=
    fun edgeClass => (embedding_ff_constant data wf first child d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : CP => (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : FFBond data wf first child edgeClass.val => root)) := by
      unfold fullFFChain
      congr 1
      funext edgeClass
      exact selectedChainMeasure_eq_diagonal _ _ _ _
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : CP => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : CP) (root : PhasePoint d)
        (_ : FFBond data wf first child edgeClass.val) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

theorem sigmaFinite_fullFFChain : SigmaFinite (fullFFChain data wf first child d) := by
  letI : ∀ edgeClass : CP, SigmaFinite
      (selectedChainMeasure (Seg edgeClass.val) (B edgeClass.val) d edgeClass.property) :=
    fun edgeClass => by
      rw [selectedChainMeasure_eq_diagonal]
      exact (embedding_ff_constant data wf first child d edgeClass).sigmaFinite_map
  unfold fullFFChain
  infer_instance

def copies (free : FF) : XP :=
  fun edgeClass _ => free edgeClass (secondFreeAnchor data wf first child edgeClass)

theorem measurable_copies : Measurable (copies data wf first child d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply (secondFreeAnchor data wf first child edgeClass)).comp
      (measurable_pi_apply edgeClass)

/-- Genuine translated residuals on A minus B for classes rooted in FF. -/
def copyProduct (free : FF) : Measure XP :=
  Measure.pi fun edgeClass : CP => Measure.pi fun _ : FXBond data wf first child edgeClass.val =>
    definition814SerialResidualDirac
      (free edgeClass (secondFreeAnchor data wf first child edgeClass))

theorem copyProduct_eq_dirac (free : FF) :
    copyProduct data wf first child d free =
      Measure.dirac (copies data wf first child d free) := by
  unfold copyProduct
  simp_rw [definition814SerialResidualDirac_eq_dirac]
  have inner (edgeClass : CP) :
      Measure.pi (fun _ : FXBond data wf first child edgeClass.val => Measure.dirac
        (free edgeClass (secondFreeAnchor data wf first child edgeClass))) =
      Measure.dirac (fun _ : FXBond data wf first child edgeClass.val =>
        free edgeClass (secondFreeAnchor data wf first child edgeClass)) :=
    ActualCutClassProduct.finitePiDirac _
  simp_rw [inner]
  exact ActualCutClassProduct.finitePiDirac _

def emptyClassPhases (edgeClass : CZ) :
    ((ABond edgeClass.val) → PhasePoint d) ≃ᵐ
      (FXBond data wf first child edgeClass.val → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (emptyBondEquiv data wf first child edgeClass)

/-- The empty-FF class retains its independent selected chain on ALL A bonds. -/
def emptyClassChain (edgeClass : CZ) :
    Measure (FXBond data wf first child edgeClass.val → PhasePoint d) :=
  (selectedChainMeasure (Seg edgeClass.val) (A edgeClass.val) d
    (firstFreeBonds_nonempty data wf first child edgeClass.val)).map
      (emptyClassPhases data wf first child d edgeClass)

theorem emptyClassChain_eq_root_map (edgeClass : CZ) :
    emptyClassChain data wf first child d edgeClass =
      (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : FXBond data wf first child edgeClass.val => root) := by
  have hm : Measurable (fun root : PhasePoint d => fun _ : (ABond edgeClass.val) => root) :=
    measurable_pi_iff.mpr fun _ => measurable_id
  rw [emptyClassChain, selectedChainMeasure_eq_diagonal,
    Measure.map_map (emptyClassPhases data wf first child d edgeClass).measurable hm]
  rfl

def emptyRoots (roots : RX) : XZ := fun edgeClass _ => roots edgeClass

theorem measurable_emptyRoots : Measurable (emptyRoots data wf first child d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    measurable_pi_apply edgeClass

def emptyChainProduct : Measure XZ :=
  Measure.pi fun edgeClass : CZ => emptyClassChain data wf first child d edgeClass

private theorem embedding_empty_constant (edgeClass : CZ) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : FXBond data wf first child edgeClass.val => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (emptyFXAnchor data wf first child edgeClass)

theorem emptyChainProduct_eq_root_map :
    emptyChainProduct data wf first child d =
      (volume : Measure RX).map (emptyRoots data wf first child d) := by
  letI : ∀ edgeClass : CZ, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root => fun _ : FXBond data wf first child edgeClass.val => root)) :=
    fun edgeClass => (embedding_empty_constant data wf first child d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : CZ => (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : FXBond data wf first child edgeClass.val => root)) := by
      unfold emptyChainProduct
      congr 1
      funext edgeClass
      exact emptyClassChain_eq_root_map data wf first child d edgeClass
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : CZ => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : CZ) (root : PhasePoint d)
        (_ : FXBond data wf first child edgeClass.val) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

private instance emptyChainProduct_sigmaFinite :
    SigmaFinite (emptyChainProduct data wf first child d) := by
  letI : ∀ edgeClass : CZ, SigmaFinite (emptyClassChain data wf first child d edgeClass) :=
    fun edgeClass => by
      rw [emptyClassChain_eq_root_map]
      exact (embedding_empty_constant data wf first child d edgeClass).sigmaFinite_map
  unfold emptyChainProduct
  exact Measure.pi.sigmaFinite _

/-- Actual class partition of the full FX bond carrier, including empty groups. -/
def fxClassSplit : FX ≃ᵐ (XP × XZ) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun edgeClass : C => FXBond data wf first child edgeClass → PhasePoint d)
    (fun edgeClass => (B edgeClass).Nonempty)

/-- Independent residual-copy and retained-chain factors, reindexed only by
the actual class partition. This is not a source pushforward definition. -/
def fullFXFiber (free : FF) : Measure FX :=
  ((copyProduct data wf first child d free).prod
    (emptyChainProduct data wf first child d)).map
      (fxClassSplit data wf first child d).symm

theorem sigmaFinite_fullFXFiber (free : FF) :
    SigmaFinite (fullFXFiber data wf first child d free) := by
  letI : SigmaFinite (copyProduct data wf first child d free) := by
    rw [copyProduct_eq_dirac]
    infer_instance
  unfold fullFXFiber
  exact (fxClassSplit data wf first child d).symm.sigmaFinite_map

def mixedFXAssignment (free : FF) (roots : RX) : FX :=
  (fxClassSplit data wf first child d).symm
    (copies data wf first child d free, emptyRoots data wf first child d roots)

theorem measurable_mixedFXAssignment :
    Measurable (fun pair : FF × RX =>
      mixedFXAssignment data wf first child d pair.1 pair.2) :=
  (fxClassSplit data wf first child d).symm.measurable.comp
    (((measurable_copies data wf first child d).comp measurable_fst).prodMk
      ((measurable_emptyRoots data wf first child d).comp measurable_snd))

theorem mixedFXAssignment_nonempty (free : FF) (roots : RX) (edgeClass : CP)
    (bond : FXBond data wf first child edgeClass.val) :
    mixedFXAssignment data wf first child d free roots edgeClass.val bond =
      free edgeClass (secondFreeAnchor data wf first child edgeClass) := by
  change ((if h : (B edgeClass.val).Nonempty
    then copies data wf first child d free ⟨edgeClass.val, h⟩
    else emptyRoots data wf first child d roots ⟨edgeClass.val, h⟩) :
      FXBond data wf first child edgeClass.val → PhasePoint d) bond = _
  rw [dite_eq_left edgeClass.property]
  rfl

theorem mixedFXAssignment_empty (free : FF) (roots : RX) (edgeClass : CZ)
    (bond : FXBond data wf first child edgeClass.val) :
    mixedFXAssignment data wf first child d free roots edgeClass.val bond =
      roots edgeClass := by
  change ((if h : (B edgeClass.val).Nonempty
    then copies data wf first child d free ⟨edgeClass.val, h⟩
    else emptyRoots data wf first child d roots ⟨edgeClass.val, h⟩) :
      FXBond data wf first child edgeClass.val → PhasePoint d) bond = _
  rw [dite_eq_right edgeClass.property]
  rfl

/-- The full FX law has exactly the retained native roots, for every supplied
FF assignment. It is not generally a probability measure. -/
theorem fullFXFiber_eq_root_map (free : FF) :
    fullFXFiber data wf first child d free =
      (volume : Measure RX).map (mixedFXAssignment data wf first child d free) := by
  calc
    _ = (emptyChainProduct data wf first child d).map (fun phases : XZ =>
        (fxClassSplit data wf first child d).symm
          (copies data wf first child d free, phases)) := by
      rw [fullFXFiber, copyProduct_eq_dirac, Measure.dirac_prod,
        Measure.map_map (fxClassSplit data wf first child d).symm.measurable
          measurable_prodMk_left]
      rfl
    _ = _ := by
      have hm : Measurable (fun phases : XZ =>
          (fxClassSplit data wf first child d).symm
            (copies data wf first child d free, phases)) :=
        (fxClassSplit data wf first child d).symm.measurable.comp
          (measurable_prodMk_left : Measurable (fun phases : XZ =>
            (copies data wf first child d free, phases)))
      rw [emptyChainProduct_eq_root_map,
        Measure.map_map hm (measurable_emptyRoots data wf first child d)]
      rfl

/-- Reconstruct the WHOLE parent-free assignment from its actual disjoint
FF and FX original bond coordinates. No anchor collapse occurs in this map. -/
def fullParentJoin (free : FF) (fixed : FX) : FreeClasses data wf first child d :=
  fun edgeClass bond => if member : bond.val ∈ B edgeClass then
    free ⟨edgeClass, ⟨bond.val, member⟩⟩ ⟨bond.val, member⟩
  else fixed edgeClass ⟨bond, member⟩

theorem measurable_fullParentJoin :
    Measurable (fun pair : FF × FX => fullParentJoin data wf first child d pair.1 pair.2) := by
  refine measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond => ?_
  by_cases member : bond.val ∈ B edgeClass
  · have component : Measurable (fun pair : FF × FX =>
        pair.1 (⟨edgeClass, ⟨bond.val, member⟩⟩ : CP)
          (⟨bond.val, member⟩ : FFBond data wf first child edgeClass)) :=
      (measurable_pi_apply (⟨bond.val, member⟩ : FFBond data wf first child edgeClass)).comp
        ((measurable_pi_apply (⟨edgeClass, ⟨bond.val, member⟩⟩ : CP)).comp measurable_fst)
    simpa only [fullParentJoin, dite_eq_left member] using component
  · have component : Measurable (fun pair : FF × FX =>
        pair.2 edgeClass (⟨bond, member⟩ : FXBond data wf first child edgeClass)) :=
      (measurable_pi_apply (⟨bond, member⟩ : FXBond data wf first child edgeClass)).comp
        ((measurable_pi_apply edgeClass).comp measurable_snd)
    simpa only [fullParentJoin, dite_eq_right member] using component

theorem fullParentJoin_free (free : FF) (fixed : FX) (edgeClass : CP)
    (bond : FFBond data wf first child edgeClass.val) :
    fullParentJoin data wf first child d free fixed edgeClass.val
      ⟨bond.val, secondFreeBonds_subset data wf first child edgeClass.val bond.property⟩ =
      free edgeClass bond := by
  simp only [fullParentJoin, dite_eq_left bond.property]

theorem fullParentJoin_fixed (free : FF) (fixed : FX) (edgeClass : C)
    (bond : FXBond data wf first child edgeClass) :
    fullParentJoin data wf first child d free fixed edgeClass bond.val = fixed edgeClass bond := by
  simp only [fullParentJoin, dite_eq_right bond.property]

/-- The independent full-bond parametrization gives exactly the existing
actual parent-root reader, preserving the first-fixed fiber's whole input. -/
theorem fullParentJoin_roots (freeRoots : RF) (fixedRoots : RX) :
    fullParentJoin data wf first child d (constantFF data wf first child d freeRoots)
      (mixedFXAssignment data wf first child d (constantFF data wf first child d freeRoots)
        fixedRoots) =
      parentFreeFromRoots data wf first child d
        (rootJoin data wf first child d (freeRoots, fixedRoots)) := by
  funext edgeClass bond
  by_cases member : bond.val ∈ B edgeClass
  · let nonempty : CP := ⟨edgeClass, ⟨bond.val, member⟩⟩
    change (if h : bond.val ∈ B edgeClass then
      constantFF data wf first child d freeRoots ⟨edgeClass, ⟨bond.val, h⟩⟩ ⟨bond.val, h⟩
      else mixedFXAssignment data wf first child d
        (constantFF data wf first child d freeRoots) fixedRoots edgeClass ⟨bond, h⟩) = _
    rw [dite_eq_left member]
    exact (rootJoin_nonempty data wf first child d (freeRoots, fixedRoots) nonempty).symm
  · rw [fullParentJoin_fixed data wf first child d _ _ edgeClass ⟨bond, member⟩]
    by_cases hasFree : (B edgeClass).Nonempty
    · let nonempty : CP := ⟨edgeClass, hasFree⟩
      rw [mixedFXAssignment_nonempty data wf first child d _ fixedRoots nonempty ⟨bond, member⟩]
      exact (rootJoin_nonempty data wf first child d (freeRoots, fixedRoots) nonempty).symm
    · let empty : CZ := ⟨edgeClass, hasFree⟩
      rw [mixedFXAssignment_empty data wf first child d _ fixedRoots empty ⟨bond, member⟩]
      exact (rootJoin_empty data wf first child d (freeRoots, fixedRoots) empty).symm

end

end Boltzmann.Molecule.ActualNestedFullBondKernel
