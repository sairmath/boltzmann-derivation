module

public import Boltzmann.Molecule.OriginalUnionStarSource
public import Boltzmann.Molecule.Definition814ActualCutStarVectorSplit
public import Boltzmann.Molecule.Definition814ActualCutClassProduct
public import Boltzmann.Molecule.Definition814SelectedBondConditionalMeasure

/-!
# Actual first-side splitting of an arbitrary original union chain source

The two selections are on the SAME original atom carrier; the second need
not lie in the first free output. Classes with an actual first-free bond
use their genuine selected chain outside and translated complement copies
inside. Classes with NO first-free bond retain their EXISTING whole original
chain inside. No missing free anchor or extra native root is introduced.

The SAME jointly measurable test is preserved by a literal coordinate split
and its inverse. The independent measures are normalized using their proved
chain/copy laws and native root-volume splitting, not diagonal support.
Empty class groups, empty complements and dimension zero are included.
Untouched stars, physical events, contact/radial factors and arbitrary-tree
source refinement are separate; this is the bounded original class source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoSidedUnionClassSource

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open OriginalUnionClassMeasure ActualCutStarVectorSplit
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first second : Finset data.incidence.Atom)

abbrev OriginalClass := UnionClass wf.linePathWellFormed first second
local notation "C" => OriginalClass data wf first second
local notation "Seg" c => canonicalOriginalSegment wf.linePathWellFormed (Subtype.val c)

/-- Select original bonds by the FIRST actual output allocation. -/
def firstFreeBonds (edgeClass : C) : Finset (OriginalBond (Seg edgeClass)) :=
  Finset.univ.filter fun bond => OriginalStarSide data wf first
    (OriginalUnionStarSource.starBlockEquiv wf.linePathWellFormed first second
      (Sum.inr ⟨edgeClass, bond⟩)) = true

theorem mem_firstFreeBonds (edgeClass : C) (bond : OriginalBond (Seg edgeClass)) :
    bond ∈ firstFreeBonds data wf first second edgeClass ↔
      OriginalStarSide data wf first
        (OriginalUnionStarSource.starBlockEquiv wf.linePathWellFormed first second
          (Sum.inr ⟨edgeClass, bond⟩)) = true := by
  simp [firstFreeBonds]

abbrev FreeRootClass := {edgeClass : C // (firstFreeBonds data wf first second edgeClass).Nonempty}
abbrev FixedRootClass := {edgeClass : C // ¬ (firstFreeBonds data wf first second edgeClass).Nonempty}
local notation "CP" => FreeRootClass data wf first second
local notation "CZ" => FixedRootClass data wf first second
local notation "A" c => firstFreeBonds data wf first second c

abbrev FreeBond (edgeClass : C) := SelectedBond (Seg edgeClass) (A edgeClass)
abbrev CopyBond (edgeClass : C) := ComplementBond (Seg edgeClass) (A edgeClass)

/-- Only a nonempty actual selected class supplies this anchor. -/
def freeAnchor (edgeClass : CP) : FreeBond data wf first second edgeClass.val :=
  ⟨Classical.choose edgeClass.property, Classical.choose_spec edgeClass.property⟩

theorem fixedRoot_firstFreeBonds_eq_empty (edgeClass : CZ) : (A edgeClass.val) = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp edgeClass.property

variable (d : ℕ)

abbrev FreeClassPhases := ∀ edgeClass : CP, FreeBond data wf first second edgeClass.val → PhasePoint d
abbrev CopyClassPhases := ∀ edgeClass : CP, CopyBond data wf first second edgeClass.val → PhasePoint d
abbrev RetainedClassPhases := ∀ edgeClass : CZ, OriginalBond (Seg edgeClass.val) → PhasePoint d
abbrev FixedClassPhases := CopyClassPhases data wf first second d × RetainedClassPhases data wf first second d
local notation "F" => FreeClassPhases data wf first second d
local notation "X" => FixedClassPhases data wf first second d
local notation "XP" => CopyClassPhases data wf first second d
local notation "XZ" => RetainedClassPhases data wf first second d
local notation "RP" => CP → PhasePoint d
local notation "RZ" => CZ → PhasePoint d

instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

instance fixedRootVolume_sigmaFinite : SigmaFinite (volume : Measure RZ) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

instance freeRootVolume_sigmaFinite : SigmaFinite (volume : Measure RP) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

def constantFree (roots : RP) : F := fun edgeClass _ => roots edgeClass
def constantRetained (roots : RZ) : XZ := fun edgeClass _ => roots edgeClass

theorem measurable_constantFree : Measurable (constantFree data wf first second d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    measurable_pi_apply edgeClass

theorem measurable_constantRetained : Measurable (constantRetained data wf first second d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    measurable_pi_apply edgeClass

/-- Independent stable selected chains, only for nonempty actual subsets. -/
def freeChains : Measure F := Measure.pi fun edgeClass : CP =>
  selectedChainMeasure (Seg edgeClass.val) (A edgeClass.val) d edgeClass.property

private theorem embedding_free_constant (edgeClass : CP) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : FreeBond data wf first second edgeClass.val => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (freeAnchor data wf first second edgeClass)

theorem freeChains_eq_root_map : freeChains data wf first second d =
    (volume : Measure RP).map (constantFree data wf first second d) := by
  letI : ∀ edgeClass : CP, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root => fun _ : FreeBond data wf first second edgeClass.val => root)) :=
    fun edgeClass => (embedding_free_constant data wf first second d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : CP => (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : FreeBond data wf first second edgeClass.val => root)) := by
      unfold freeChains
      congr 1
      funext edgeClass
      exact selectedChainMeasure_eq_diagonal _ _ _ _
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : CP => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : CP) (root : PhasePoint d)
        (_ : FreeBond data wf first second edgeClass.val) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

theorem sigmaFinite_freeChains : SigmaFinite (freeChains data wf first second d) := by
  letI : ∀ edgeClass : CP, SigmaFinite
      (selectedChainMeasure (Seg edgeClass.val) (A edgeClass.val) d edgeClass.property) :=
    fun edgeClass => by
      rw [selectedChainMeasure_eq_diagonal]
      exact (embedding_free_constant data wf first second d edgeClass).sigmaFinite_map
  unfold freeChains
  infer_instance

def copies (free : F) : XP := fun edgeClass _ => free edgeClass (freeAnchor data wf first second edgeClass)

theorem measurable_copies : Measurable (copies data wf first second d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply (freeAnchor data wf first second edgeClass)).comp
      (measurable_pi_apply edgeClass)

/-- Translated residual-copy factors, not defined from the source image. -/
def copyProduct (free : F) : Measure XP := Measure.pi fun edgeClass : CP =>
  complementCopyFiber (Seg edgeClass.val) (A edgeClass.val) d
    (freeAnchor data wf first second edgeClass) (free edgeClass)

theorem copyProduct_eq_dirac (free : F) : copyProduct data wf first second d free =
    Measure.dirac (copies data wf first second d free) := by
  unfold copyProduct
  simp_rw [complementCopyFiber_eq_dirac]
  exact ActualCutClassProduct.finitePiDirac _

/-- The empty-selected classes retain their entire EXISTING original chain. -/
def retainedChains : Measure XZ := Measure.pi fun edgeClass : CZ =>
  chainMeasure wf.linePathWellFormed first second wf.parentAcyclic d edgeClass.val

theorem retainedChains_eq_root_map : retainedChains data wf first second d =
    (volume : Measure RZ).map (constantRetained data wf first second d) := by
  letI : ∀ edgeClass : CZ, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root => fun _ : OriginalBond (Seg edgeClass.val) => root)) :=
    fun edgeClass => (measurableEmbedding_constantPhases wf.linePathWellFormed first second
      wf.parentAcyclic d edgeClass.val).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : CZ => (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : OriginalBond (Seg edgeClass.val) => root)) := by
      unfold retainedChains
      congr 1
      funext edgeClass
      exact chainMeasure_eq_root_map _ _ _ _ _ _
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : CZ => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : CZ) (root : PhasePoint d)
        (_ : OriginalBond (Seg edgeClass.val)) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

/-- The fixed fiber includes genuine native retained roots; it is not Markov. -/
def fixedClassFiber (free : F) : Measure X :=
  (copyProduct data wf first second d free).prod (retainedChains data wf first second d)

theorem sigmaFinite_fixedClassFiber (free : F) :
    SigmaFinite (fixedClassFiber data wf first second d free) := by
  letI : SigmaFinite (copyProduct data wf first second d free) := by
    rw [copyProduct_eq_dirac]
    infer_instance
  letI : SigmaFinite (retainedChains data wf first second d) := by
    unfold retainedChains
    exact Measure.pi.sigmaFinite _
  unfold fixedClassFiber
  infer_instance

def fixedClassReader (free : F) (roots : RZ) : X :=
  (copies data wf first second d free, constantRetained data wf first second d roots)

theorem measurable_fixedClassReader : Measurable (fun pair : F × RZ =>
    fixedClassReader data wf first second d pair.1 pair.2) :=
  ((measurable_copies data wf first second d).comp measurable_fst).prodMk
    ((measurable_constantRetained data wf first second d).comp measurable_snd)

theorem fixedClassFiber_eq_root_map (free : F) : fixedClassFiber data wf first second d free =
    (volume : Measure RZ).map (fixedClassReader data wf first second d free) := by
  letI : SigmaFinite (retainedChains data wf first second d) := by
    unfold retainedChains
    exact Measure.pi.sigmaFinite _
  rw [fixedClassFiber, copyProduct_eq_dirac, Measure.dirac_prod,
    retainedChains_eq_root_map, Measure.map_map measurable_prodMk_left
      (measurable_constantRetained data wf first second d)]
  rfl

theorem lintegral_fixedClassFiber (free : F) {Q : X → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ fixed, Q fixed ∂fixedClassFiber data wf first second d free) =
      ∫⁻ roots : RZ, Q (fixedClassReader data wf first second d free roots) := by
  rw [fixedClassFiber_eq_root_map]
  exact lintegral_map hQ ((measurable_fixedClassReader data wf first second d).comp
    (measurable_const.prodMk measurable_id))

theorem measurable_fixedFiber_lintegral {Q : F × X → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun free => ∫⁻ fixed, Q (free, fixed)
      ∂fixedClassFiber data wf first second d free) := by
  have hm : Measurable (fun pair : F × RZ =>
      Q (pair.1, fixedClassReader data wf first second d pair.1 pair.2)) :=
    hQ.comp (measurable_fst.prodMk (measurable_fixedClassReader data wf first second d))
  have equal : (fun free => ∫⁻ fixed, Q (free, fixed)
      ∂fixedClassFiber data wf first second d free) =
      fun free => ∫⁻ roots : RZ, Q (free, fixedClassReader data wf first second d free roots) := by
    funext free
    exact lintegral_fixedClassFiber data wf first second d free
      (hQ.comp measurable_prodMk_left)
  rw [equal]
  exact hm.lintegral_prod_right'

/-- Literal restriction, retaining ALL bonds of every empty-selected class. -/
def classSplit (original : UnionBondPhases wf.linePathWellFormed first second d) : F × X :=
  ((fun edgeClass bond => original edgeClass.val bond.val),
    (fun edgeClass bond => original edgeClass.val bond.val), fun edgeClass => original edgeClass.val)

theorem measurable_classSplit : Measurable (classSplit data wf first second d) :=
  (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
    (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass.val)).prodMk
      ((measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
        (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass.val)).prodMk
          (measurable_pi_iff.mpr fun edgeClass => measurable_pi_apply edgeClass.val))

/-- Exact reassembly, with no collapse of off-diagonal supplied coordinates. -/
def classJoin (pair : F × X) : UnionBondPhases wf.linePathWellFormed first second d :=
  fun edgeClass bond => if nonempty : (A edgeClass).Nonempty then
    if member : bond ∈ A edgeClass then pair.1 ⟨edgeClass, nonempty⟩ ⟨bond, member⟩
    else pair.2.1 ⟨edgeClass, nonempty⟩ ⟨bond, member⟩
  else pair.2.2 ⟨edgeClass, nonempty⟩ bond

theorem measurable_classJoin : Measurable (classJoin data wf first second d) := by
  refine measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond => ?_
  by_cases nonempty : (A edgeClass).Nonempty
  · by_cases member : bond ∈ A edgeClass
    · have hm : Measurable (fun pair : F × X =>
          pair.1 (⟨edgeClass, nonempty⟩ : CP) (⟨bond, member⟩ : FreeBond data wf first second edgeClass)) :=
        (measurable_pi_apply (⟨bond, member⟩ : FreeBond data wf first second edgeClass)).comp
          ((measurable_pi_apply (⟨edgeClass, nonempty⟩ : CP)).comp measurable_fst)
      simpa only [classJoin, dite_eq_left nonempty, dite_eq_left member] using hm
    · have hm : Measurable (fun pair : F × X =>
          pair.2.1 (⟨edgeClass, nonempty⟩ : CP) (⟨bond, member⟩ : CopyBond data wf first second edgeClass)) :=
        (measurable_pi_apply (⟨bond, member⟩ : CopyBond data wf first second edgeClass)).comp
          ((measurable_pi_apply (⟨edgeClass, nonempty⟩ : CP)).comp
            (measurable_fst.comp measurable_snd))
      simpa only [classJoin, dite_eq_left nonempty, dite_eq_right member] using hm
  · have hm : Measurable (fun pair : F × X => pair.2.2 (⟨edgeClass, nonempty⟩ : CZ) bond) :=
      (measurable_pi_apply bond).comp
        ((measurable_pi_apply (⟨edgeClass, nonempty⟩ : CZ)).comp
          (measurable_snd.comp measurable_snd))
    simpa only [classJoin, dite_eq_right nonempty] using hm

theorem classJoin_split (original : UnionBondPhases wf.linePathWellFormed first second d) :
    classJoin data wf first second d (classSplit data wf first second d original) = original := by
  funext edgeClass bond
  simp only [classJoin, classSplit]
  split_ifs <;> rfl

theorem classSplit_join (pair : F × X) :
    classSplit data wf first second d (classJoin data wf first second d pair) = pair := by
  apply Prod.ext
  · funext edgeClass bond
    simp only [classSplit, classJoin, dite_eq_left edgeClass.property, dite_eq_left bond.property]
  · apply Prod.ext
    · funext edgeClass bond
      simp only [classSplit, classJoin, dite_eq_left edgeClass.property, dite_eq_right bond.property]
    · funext edgeClass bond
      simp only [classSplit, classJoin, dite_eq_right edgeClass.property]

def rootSplit : (C → PhasePoint d) ≃ᵐ (RP × RZ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : C => PhasePoint d)
    (fun edgeClass => (A edgeClass).Nonempty)

theorem measurePreserving_rootSplit : MeasurePreserving (rootSplit data wf first second d)
    (volume : Measure (C → PhasePoint d)) ((volume : Measure RP).prod (volume : Measure RZ)) :=
  volume_preserving_piEquivPiSubtypeProd (fun _ : C => PhasePoint d)
    (fun edgeClass => (A edgeClass).Nonempty)

/-- SAME arbitrary jointly measurable test; first-free chains are outer,
and genuine complement copies PLUS retained whole chains are inner. -/
theorem lintegral_originalUnionClasses_firstSplit {Q : F × X → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ original, Q (classSplit data wf first second d original)
      ∂chainProduct wf.linePathWellFormed first second wf.parentAcyclic d) =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂fixedClassFiber data wf first second d free ∂freeChains data wf first second d := by
  let H : RP × RZ → ℝ≥0∞ := fun roots =>
    Q (constantFree data wf first second d roots.1,
      fixedClassReader data wf first second d (constantFree data wf first second d roots.1) roots.2)
  have hH : Measurable H :=
    hQ.comp (((measurable_constantFree data wf first second d).comp measurable_fst).prodMk
      ((measurable_fixedClassReader data wf first second d).comp
        (((measurable_constantFree data wf first second d).comp measurable_fst).prodMk measurable_snd)))
  calc
    _ = ∫⁻ roots : C → PhasePoint d, H (rootSplit data wf first second d roots) :=
      lintegral_chainProduct wf.linePathWellFormed first second wf.parentAcyclic d
        (fun original => Q (classSplit data wf first second d original))
        (hQ.comp (measurable_classSplit data wf first second d))
    _ = ∫⁻ roots : RP, ∫⁻ other : RZ, H (roots, other) :=
      (measurePreserving_rootSplit data wf first second d).lintegral_comp hH
        |>.trans (lintegral_prod H hH.aemeasurable)
    _ = _ := by
      symm
      rw [freeChains_eq_root_map]
      rw [lintegral_map (measurable_fixedFiber_lintegral data wf first second d hQ)
        (measurable_constantFree data wf first second d)]
      apply lintegral_congr
      intro roots
      exact lintegral_fixedClassFiber data wf first second d
        (constantFree data wf first second d roots) (hQ.comp measurable_prodMk_left)

end

end Boltzmann.Molecule.ActualTwoSidedUnionClassSource
