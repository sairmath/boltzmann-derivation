module

public import Boltzmann.Molecule.ActualNestedUnionClassAllocation
public import Boltzmann.Molecule.Definition814ActualStarVectorMeasureGluing

/-!
# The original union source split at its first actual cut

The union includes classes first affected only at the actual child cut.
These classes retain their genuine original selected chain in the first
FREE block; they are not demoted to independent native bond volumes.
Their entire original class is first-free by the actual allocation theorem.
First-affected classes use the existing actual free anchor. Thus every
union class has a first-free bond, proved without a supplied witness.

Both measures are independently constructed: native untouched volume and
stable selected chains on the free side, native untouched volume and genuine
translated residual copies on the fixed side. Normalization and Tonelli
prove the same arbitrary measurable joint test identity. No right-hand
measure is defined as an image of the original union source. Fixed original
ends remain supplied parameters; empty integrated blocks remain native.

This is the FIRST split of the full union vector source, not iteration of
the old one-cut source. Child FF/FX canonical output alignment, radial and
printed-flux source composition, and the whole nested operator are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionFirstSourceSplit

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart
open RawIncidence.OvSegment.GeneralCutStarData
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation OriginalUnionClassMeasure
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "F" => MoleculeData.incidence (generalCutOutputData data wf first true)

variable (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)

local notation "second" => originalChildSelection data wf first child
local notation "Class" => UnionClass hp first second
local notation "Segment" c => canonicalOriginalSegment hp (Subtype.val c)
local notation "Untouched" => OriginalUnionStarSource.UnionUntouchedStar hp first second
local notation "bondStar" => fun c b => OriginalUnionStarSource.starBlockEquiv hp first second
  (Sum.inr (Sigma.mk c b))

/-- Selection of original union bonds by the FIRST actual output side. -/
def firstFreeBonds (edgeClass : Class) : Finset (OriginalBond (Segment edgeClass)) :=
  Finset.univ.filter fun bond => OriginalStarSide data wf first (bondStar edgeClass bond) = true

theorem mem_firstFreeBonds (edgeClass : Class) (bond : OriginalBond (Segment edgeClass)) :
    bond ∈ firstFreeBonds data wf first child edgeClass ↔
      OriginalStarSide data wf first (bondStar edgeClass bond) = true := by
  simp [firstFreeBonds]

private theorem newlyAffected_bond_side (edgeClass : NewlyAffectedClass data wf first child)
    (bond : OriginalBond (canonicalOriginalSegment hp edgeClass.val.val)) :
    OriginalStarSide data wf first (bondStar edgeClass.val bond) = true := by
  have actual := (newlyAffectedBondOnParentFree data wf first child edgeClass bond).property
  have labels : bondStar edgeClass.val bond =
      originalStarBlockEquiv hp first (Sum.inl
        (newlyAffectedBondUntouched data wf first child edgeClass bond)) := by
    apply Subtype.ext
    rfl
  rw [labels]
  exact actual

/-- Newly affected classes retain ALL original bonds in the enhanced free
source; none becomes an independent untouched native-volume coordinate. -/
theorem newlyAffected_firstFreeBonds_eq_univ
    (edgeClass : NewlyAffectedClass data wf first child) :
    firstFreeBonds data wf first child edgeClass.val = Finset.univ := by
  apply Finset.ext
  intro bond
  simp only [mem_firstFreeBonds, Finset.mem_univ, iff_true]
  exact newlyAffected_bond_side data wf first child edgeClass bond

/-- The actual first-cut anchor, or an original bond in the wholly-free
new class. No free nonemptiness or source-alignment premise is introduced. -/
def firstFreeAnchor (edgeClass : Class) :
    SelectedBond (Segment edgeClass) (firstFreeBonds data wf first child edgeClass) := by
  by_cases affected : OriginalClassAffected hp first edgeClass.val
  · let oldClass : AffectedOriginalClass hp first := ⟨edgeClass.val, affected⟩
    let oldAnchor := freeAnchorBond data wf first oldClass
    refine ⟨oldAnchor.val, (mem_firstFreeBonds data wf first child edgeClass _).mpr ?_⟩
    have labels : bondStar edgeClass oldAnchor.val =
        originalStarBlockEquiv hp first (Sum.inr ⟨oldClass, oldAnchor.val⟩) := by
      apply Subtype.ext
      rfl
    rw [labels]
    exact oldAnchor.property
  · let newly : NewlyAffectedClass data wf first child := ⟨edgeClass, affected⟩
    let bond := chainOrder hp first second ha edgeClass 0
    refine ⟨bond, ?_⟩
    rw [newlyAffected_firstFreeBonds_eq_univ data wf first child newly]
    exact Finset.mem_univ bond

theorem firstFreeBonds_nonempty (edgeClass : Class) :
    (firstFreeBonds data wf first child edgeClass).Nonempty :=
  ⟨(firstFreeAnchor data wf first child edgeClass).val,
    (firstFreeAnchor data wf first child edgeClass).property⟩

abbrev FirstFreeBond (edgeClass : Class) :=
  SelectedBond (Segment edgeClass) (firstFreeBonds data wf first child edgeClass)

abbrev FirstFixedBond (edgeClass : Class) :=
  ComplementBond (Segment edgeClass) (firstFreeBonds data wf first child edgeClass)

theorem firstFixedBond_side (edgeClass : Class)
    (bond : FirstFixedBond data wf first child edgeClass) :
    OriginalStarSide data wf first (bondStar edgeClass bond.val) = false := by
  have absent := bond.property
  rw [mem_firstFreeBonds] at absent
  cases side : OriginalStarSide data wf first (bondStar edgeClass bond.val) <;> simp_all

variable (d : ℕ)

abbrev FreeClasses := ∀ edgeClass : Class,
  FirstFreeBond data wf first child edgeClass → PhasePoint d

abbrev FixedClasses := ∀ edgeClass : Class,
  FirstFixedBond data wf first child edgeClass → PhasePoint d

local notation "CF" => FreeClasses data wf first child d
local notation "CX" => FixedClasses data wf first child d

/-- One independently constructed stable selected chain per UNION class. -/
def freeChainProduct : Measure CF :=
  Measure.pi fun edgeClass : Class => selectedChainMeasure (Segment edgeClass)
    (firstFreeBonds data wf first child edgeClass) d
    (firstFreeBonds_nonempty data wf first child edgeClass)

private theorem embedding_free_constant (edgeClass : Class) :
    MeasurableEmbedding (fun root : PhasePoint d =>
      fun _ : FirstFreeBond data wf first child edgeClass => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (firstFreeAnchor data wf first child edgeClass)

theorem freeChainProduct_eq_root_map :
    freeChainProduct data wf first child d =
      (volume : Measure (Class → PhasePoint d)).map
        (fun (roots : Class → PhasePoint d) (edgeClass : Class)
          (_ : FirstFreeBond data wf first child edgeClass) => roots edgeClass) := by
  letI : ∀ edgeClass : Class, SigmaFinite ((volume : Measure (PhasePoint d)).map
      (fun root => fun _ : FirstFreeBond data wf first child edgeClass => root)) :=
    fun edgeClass => (embedding_free_constant data wf first child d edgeClass).sigmaFinite_map
  calc
    _ = Measure.pi (fun edgeClass : Class => (volume : Measure (PhasePoint d)).map
        (fun root => fun _ : FirstFreeBond data wf first child edgeClass => root)) := by
      unfold freeChainProduct
      congr 1
      funext edgeClass
      exact selectedChainMeasure_eq_diagonal _ _ _ _
    _ = _ := (Measure.pi_map_pi
      (μ := fun _ : Class => (volume : Measure (PhasePoint d)))
      (f := fun (edgeClass : Class) (root : PhasePoint d)
        (_ : FirstFreeBond data wf first child edgeClass) => root)
      (fun _ => (measurable_pi_iff.mpr fun _ => measurable_id).aemeasurable)).symm

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

theorem sigmaFinite_freeChainProduct :
    SigmaFinite (freeChainProduct data wf first child d) := by
  letI : ∀ edgeClass : Class, SigmaFinite (selectedChainMeasure (Segment edgeClass)
      (firstFreeBonds data wf first child edgeClass) d
      (firstFreeBonds_nonempty data wf first child edgeClass)) := fun edgeClass => by
    rw [selectedChainMeasure_eq_diagonal]
    exact (embedding_free_constant data wf first child d edgeClass).sigmaFinite_map
  unfold freeChainProduct
  infer_instance

def fixedCopies (free : CF) : CX :=
  fun edgeClass _ => free edgeClass (firstFreeAnchor data wf first child edgeClass)

theorem measurable_fixedCopies : Measurable (fixedCopies data wf first child d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    (measurable_pi_apply (firstFreeAnchor data wf first child edgeClass)).comp
      (measurable_pi_apply edgeClass)

/-- Genuine translated residual integrations, independently of the original
source and of the subsequent normalization theorem. -/
def fixedCopyProduct (free : CF) : Measure CX :=
  Measure.pi fun edgeClass : Class => complementCopyFiber (Segment edgeClass)
    (firstFreeBonds data wf first child edgeClass) d
    (firstFreeAnchor data wf first child edgeClass) (free edgeClass)

theorem fixedCopyProduct_eq_dirac (free : CF) :
    fixedCopyProduct data wf first child d free =
      Measure.dirac (fixedCopies data wf first child d free) := by
  unfold fixedCopyProduct
  simp_rw [complementCopyFiber_eq_dirac]
  exact ActualCutClassProduct.finitePiDirac _

def classSplit (phases : UnionBondPhases hp first second d) : CF × CX :=
  ((fun edgeClass bond => phases edgeClass bond.val),
    fun edgeClass bond => phases edgeClass bond.val)

theorem measurable_classSplit : Measurable (classSplit data wf first child d) :=
  (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
    (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass)).prodMk
      (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
        (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass))

private theorem lintegral_chainProduct_copy
    {Q : CF × CX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (classSplit data wf first child d original)
        ∂chainProduct hp first second ha d =
      ∫⁻ free, Q (free, fixedCopies data wf first child d free)
        ∂freeChainProduct data wf first child d := by
  rw [chainProduct_eq_root_map, freeChainProduct_eq_root_map]
  have originalMeasurable : Measurable (fun (roots : Class → PhasePoint d)
      (edgeClass : Class) (_ : OriginalBond (Segment edgeClass)) => roots edgeClass) :=
    measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply edgeClass
  have freeMeasurable : Measurable (fun (roots : Class → PhasePoint d)
      (edgeClass : Class) (_ : FirstFreeBond data wf first child edgeClass) => roots edgeClass) :=
    measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
      measurable_pi_apply edgeClass
  exact (lintegral_map
    (μ := (volume : Measure (Class → PhasePoint d)))
    (hQ.comp (measurable_classSplit data wf first child d)) originalMeasurable).trans
    ((lintegral_map (μ := (volume : Measure (Class → PhasePoint d)))
      (hQ.comp (measurable_id.prodMk
        (measurable_fixedCopies data wf first child d))) freeMeasurable).symm)

local notation "sideOf" => fun edge : Untouched => OriginalStarSide data wf first (Subtype.val edge)

abbrev FreeUntouched := {edge : Untouched // sideOf edge = true}
abbrev FixedUntouched := {edge : Untouched // ¬ sideOf edge = true}

local notation "UF" => FreeUntouched data wf first child → PhasePoint d
local notation "UX" => FixedUntouched data wf first child → PhasePoint d
local notation "U" => Untouched → PhasePoint d

theorem fixedUntouched_side (edge : FixedUntouched data wf first child) :
    OriginalStarSide data wf first edge.val.val = false := by
  have absent := edge.property
  cases side : OriginalStarSide data wf first edge.val.val <;> simp_all

def untouchedSplit : U ≃ᵐ (UF × UX) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Untouched => PhasePoint d)
    (fun edge => sideOf edge = true)

private instance freeUntouchedVolume_sigmaFinite : SigmaFinite (volume : Measure UF) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance fixedUntouchedVolume_sigmaFinite : SigmaFinite (volume : Measure UX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

theorem measurePreserving_untouchedSplit :
    MeasurePreserving (untouchedSplit data wf first child d)
      (volume : Measure U) ((volume : Measure UF).prod (volume : Measure UX)) := by
  simpa only [untouchedSplit, Measure.volume_eq_prod] using
    volume_preserving_piEquivPiSubtypeProd (fun _ : Untouched => PhasePoint d)
      (fun edge => sideOf edge = true)

private theorem lintegral_untouchedSplit {Q : UF × UX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ untouched, Q (untouchedSplit data wf first child d untouched)
        ∂(volume : Measure U) =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂(volume : Measure UX) ∂(volume : Measure UF) :=
  (measurePreserving_untouchedSplit data wf first child d).lintegral_comp hQ
    |>.trans (lintegral_prod Q hQ.aemeasurable)

abbrev FreeBlock := UF × CF
abbrev FixedBlock := UX × CX

local notation "BF" => FreeBlock data wf first child d
local notation "BX" => FixedBlock data wf first child d

/-- Enhanced actual parent-free source: union untouched native volume and
one genuine selected chain for EVERY union class, including new classes. -/
def freeBlockMeasure : Measure BF :=
  (volume : Measure UF).prod (freeChainProduct data wf first child d)

/-- The whole first-fixed fiber keeps native untouched volume. Only the
translated copy product has unit mass; this whole fiber is not Markov. -/
def fixedBlockFiber (free : BF) : Measure BX :=
  (volume : Measure UX).prod (fixedCopyProduct data wf first child d free.2)

def blockSplit (original : OriginalUnionStarSource.UnionPhaseBlocks hp first second d) : BF × BX :=
  (((untouchedSplit data wf first child d original.1).1,
      (classSplit data wf first child d original.2).1),
    ((untouchedSplit data wf first child d original.1).2,
      (classSplit data wf first child d original.2).2))

theorem measurable_blockSplit : Measurable (blockSplit data wf first child d) := by
  have hu : Measurable (fun original : OriginalUnionStarSource.UnionPhaseBlocks hp first second d =>
      untouchedSplit data wf first child d original.1) :=
    (untouchedSplit data wf first child d).measurable.comp measurable_fst
  have hc : Measurable (fun original : OriginalUnionStarSource.UnionPhaseBlocks hp first second d =>
      classSplit data wf first child d original.2) :=
    (measurable_classSplit data wf first child d).comp measurable_snd
  exact (hu.fst.prodMk hc.fst).prodMk (hu.snd.prodMk hc.snd)

private theorem lintegral_fixedBlockFiber (free : BF) {Q : BX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ fixed, Q fixed ∂fixedBlockFiber data wf first child d free =
      ∫⁻ untouched : UX, Q (untouched, fixedCopies data wf first child d free.2) := by
  rw [fixedBlockFiber, fixedCopyProduct_eq_dirac, Measure.prod_dirac]
  exact lintegral_map hQ measurable_prodMk_right

private theorem lintegral_independentBlocks_copy {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂fixedBlockFiber data wf first child d free ∂freeBlockMeasure data wf first child d) =
      ∫⁻ untouchedFree : UF, ∫⁻ free : CF, ∫⁻ untouchedFixed : UX,
        Q ((untouchedFree, free), (untouchedFixed, fixedCopies data wf first child d free))
        ∂(volume : Measure UX) ∂freeChainProduct data wf first child d
        ∂(volume : Measure UF) := by
  letI := sigmaFinite_freeChainProduct data wf first child d
  have normalized : ∀ free : BF,
      (∫⁻ fixed, Q (free, fixed) ∂fixedBlockFiber data wf first child d free) =
        ∫⁻ untouched : UX, Q (free, (untouched, fixedCopies data wf first child d free.2)) := by
    intro free
    exact lintegral_fixedBlockFiber data wf first child d free (hQ.comp measurable_prodMk_left)
  simp_rw [normalized]
  have hm : Measurable (fun pair : BF × UX =>
      Q (pair.1, (pair.2, fixedCopies data wf first child d pair.1.2))) :=
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk
      ((measurable_fixedCopies data wf first child d).comp (measurable_snd.comp measurable_fst))))
  rw [freeBlockMeasure]
  exact lintegral_prod _ hm.lintegral_prod_right'.aemeasurable

/-- Genuine original UNION source, SAME arbitrary jointly measurable test,
FIRST actual free outer and native/copy fixed inner. No extra source law,
nonempty-class, finite-integral, or child-alignment premise is retained. -/
theorem lintegral_originalUnionBlock_firstSplit {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (blockSplit data wf first child d original)
        ∂OriginalUnionStarSource.blockMeasure hp first second ha d =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂fixedBlockFiber data wf first child d free ∂freeBlockMeasure data wf first child d := by
  letI := sigmaFinite_freeChainProduct data wf first child d
  letI : SigmaFinite (chainProduct hp first second ha d) := by
    unfold chainProduct
    infer_instance
  let H : (UF × UX) × CF → ℝ≥0∞ := fun pair =>
    Q ((pair.1.1, pair.2), (pair.1.2, fixedCopies data wf first child d pair.2))
  have hH : Measurable H :=
    hQ.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fixedCopies data wf first child d).comp measurable_snd)))
  calc
    _ = ∫⁻ untouched : U, ∫⁻ free : CF,
        H (untouchedSplit data wf first child d untouched, free)
        ∂freeChainProduct data wf first child d ∂(volume : Measure U) := by
      rw [OriginalUnionStarSource.blockMeasure]
      refine (lintegral_prod
        (fun original : OriginalUnionStarSource.UnionPhaseBlocks hp first second d =>
          Q (blockSplit data wf first child d original))
        (hQ.comp (measurable_blockSplit data wf first child d)).aemeasurable).trans ?_
      refine lintegral_congr (μ := (volume : Measure U)) ?_
      intro untouched
      exact lintegral_chainProduct_copy data wf first child d
        (Q := fun pair : CF × CX => Q
          (((untouchedSplit data wf first child d untouched).1, pair.1),
            ((untouchedSplit data wf first child d untouched).2, pair.2)))
        (hQ.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))
    _ = ∫⁻ untouchedFree : UF, ∫⁻ untouchedFixed : UX, ∫⁻ free : CF,
        H ((untouchedFree, untouchedFixed), free)
        ∂freeChainProduct data wf first child d ∂(volume : Measure UX)
        ∂(volume : Measure UF) :=
      lintegral_untouchedSplit data wf first child d hH.lintegral_prod_right'
    _ = ∫⁻ untouchedFree : UF, ∫⁻ free : CF, ∫⁻ untouchedFixed : UX,
        H ((untouchedFree, untouchedFixed), free)
        ∂(volume : Measure UX) ∂freeChainProduct data wf first child d
        ∂(volume : Measure UF) := by
      apply lintegral_congr
      intro untouchedFree
      exact lintegral_lintegral_swap
        (hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    _ = _ := (lintegral_independentBlocks_copy data wf first child d hQ).symm

/-- Exact reassembly of the original union coordinates, not a measure
definition. Every original bond and every untouched end is retained. -/
def blockJoin (pair : BF × BX) : OriginalUnionStarSource.UnionPhaseBlocks hp first second d :=
  ((untouchedSplit data wf first child d).symm (pair.1.1, pair.2.1),
    fun edgeClass => (bondSplit (Segment edgeClass)
      (firstFreeBonds data wf first child edgeClass) d).symm
        (pair.1.2 edgeClass, pair.2.2 edgeClass))

theorem measurable_blockJoin : Measurable (blockJoin data wf first child d) := by
  apply Measurable.prodMk
  · exact (untouchedSplit data wf first child d).symm.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · apply measurable_pi_iff.mpr
    intro edgeClass
    exact (bondSplit (Segment edgeClass)
      (firstFreeBonds data wf first child edgeClass) d).symm.measurable.comp
        (((measurable_pi_apply edgeClass).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply edgeClass).comp (measurable_snd.comp measurable_snd)))

theorem blockJoin_split (original : OriginalUnionStarSource.UnionPhaseBlocks hp first second d) :
    blockJoin data wf first child d (blockSplit data wf first child d original) = original := by
  apply Prod.ext
  · exact (untouchedSplit data wf first child d).symm_apply_apply original.1
  · funext edgeClass
    exact (bondSplit (Segment edgeClass)
      (firstFreeBonds data wf first child edgeClass) d).symm_apply_apply (original.2 edgeClass)

/-- Source-facing version with the SAME original all-edge observable and
the SAME supplied original fixed tuple, not a new integrated fixed input. -/
theorem lintegral_originalUnionBlock_fixed_allEdge
    (fixed : Definition73FixedPhaseConfiguration d M)
    {Q : Definition73AllEdgePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (OriginalUnionStarSource.allEdgeReader hp first second d fixed original)
        ∂OriginalUnionStarSource.blockMeasure hp first second ha d =
      ∫⁻ free, ∫⁻ other, Q (OriginalUnionStarSource.allEdgeReader hp first second d fixed
        (blockJoin data wf first child d (free, other)))
        ∂fixedBlockFiber data wf first child d free ∂freeBlockMeasure data wf first child d := by
  have joint := lintegral_originalUnionBlock_firstSplit data wf first child d
    (hQ.comp ((OriginalUnionStarSource.measurable_allEdgeReader hp first second d fixed).comp
      (measurable_blockJoin data wf first child d)))
  simpa only [Function.comp_apply, blockJoin_split] using joint

/-- The SAME arbitrary joint test on the literal first output star spaces,
read through their existing original-edge phase chart. The input measure is
the union source, not the old first-cut source. This does not identify the
remaining enhanced free source with a second child source by assumption. -/
theorem lintegral_originalUnionBlock_firstOutputStars
    {Q : Definition73StarPhaseConfiguration d F ×
      Definition73StarPhaseConfiguration d
        (generalCutOutputData data wf first false).incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (generalCutOutputPhaseMeasurableEquiv data wf first d
        (OriginalUnionStarSource.starReader hp first second d original))
        ∂OriginalUnionStarSource.blockMeasure hp first second ha d =
      ∫⁻ free, ∫⁻ other, Q (generalCutOutputPhaseMeasurableEquiv data wf first d
        (OriginalUnionStarSource.starReader hp first second d
          (blockJoin data wf first child d (free, other))))
        ∂fixedBlockFiber data wf first child d free ∂freeBlockMeasure data wf first child d := by
  have hSource : Measurable (fun original :
      OriginalUnionStarSource.UnionPhaseBlocks hp first second d =>
        Q (generalCutOutputPhaseMeasurableEquiv data wf first d
          (OriginalUnionStarSource.starReader hp first second d original))) :=
    hQ.comp ((generalCutOutputPhaseMeasurableEquiv data wf first d).measurable.comp
      (OriginalUnionStarSource.starPhaseEquiv hp first second d).measurable)
  have joint := lintegral_originalUnionBlock_firstSplit data wf first child d
    (hSource.comp (measurable_blockJoin data wf first child d))
  simpa only [Function.comp_apply, blockJoin_split] using joint

end

end Boltzmann.Molecule.ActualUnionFirstSourceSplit
