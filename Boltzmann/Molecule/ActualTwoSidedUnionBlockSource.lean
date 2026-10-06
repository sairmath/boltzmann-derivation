module

public import Boltzmann.Molecule.ActualTwoSidedUnionClassSource

/-!
# Actual whole union source with retained fixed-side chains

The independently constructed two-sided class source is combined with
EVERY original untouched star coordinate. Native untouched volume splits
through the actual first-output allocation; Tonelli then puts free variables
outside fixed variables without dropping the retained inner chain roots.
Both selections are arbitrary original selections, not only a free child.

This is a vector-source identity for the SAME jointly measurable test.
Original fixed parameters are glued unchanged. It does not infer contact
measure composition from support or assert a whole cut-tree profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTwoSidedUnionBlockSource

open Classical MeasureTheory ActualTwoSidedUnionClassSource
open OriginalUnionClassMeasure ActualCutStarVectorSplit
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first second : Finset data.incidence.Atom) (d : ℕ)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Untouched" => OriginalUnionStarSource.UnionUntouchedStar hp first second

abbrev FreeUntouched := {edge : Untouched // OriginalStarSide data wf first edge.val = true}
abbrev FixedUntouched := {edge : Untouched // ¬ OriginalStarSide data wf first edge.val = true}

local notation "UF" => FreeUntouched data wf first second → PhasePoint d
local notation "UX" => FixedUntouched data wf first second → PhasePoint d
local notation "U" => Untouched → PhasePoint d
local notation "CF" => FreeClassPhases data wf first second d
local notation "CX" => FixedClassPhases data wf first second d
local notation "RX" => FixedRootClass data wf first second → PhasePoint d

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedPhaseVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- The exact native untouched partition, including all nonbond empty ends. -/
def untouchedSplit : U ≃ᵐ (UF × UX) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Untouched => PhasePoint d)
    (fun edge => OriginalStarSide data wf first edge.val = true)

theorem measurePreserving_untouchedSplit :
    MeasurePreserving (untouchedSplit data wf first second d)
      (volume : Measure U) ((volume : Measure UF).prod (volume : Measure UX)) := by
  simpa only [untouchedSplit, Measure.volume_eq_prod] using
    volume_preserving_piEquivPiSubtypeProd (fun _ : Untouched => PhasePoint d)
      (fun edge => OriginalStarSide data wf first edge.val = true)

abbrev FreeBlock := UF × CF
abbrev FixedBlock := UX × CX

local notation "BF" => FreeBlock data wf first second d
local notation "BX" => FixedBlock data wf first second d
local notation "Original" => OriginalUnionStarSource.UnionPhaseBlocks hp first second d

/-- Independent native untouched volume and genuine selected-chain factors. -/
def freeBlockMeasure : Measure BF :=
  (volume : Measure UF).prod (freeChains data wf first second d)

/-- The inner source retains BOTH native untouched volume and every chain
whose actual first-free bond subset is empty. It is not declared Markov. -/
def fixedBlockFiber (free : BF) : Measure BX :=
  (volume : Measure UX).prod (fixedClassFiber data wf first second d free.2)

def blockSplit (original : Original) : BF × BX :=
  (((untouchedSplit data wf first second d original.1).1,
      (classSplit data wf first second d original.2).1),
    ((untouchedSplit data wf first second d original.1).2,
      (classSplit data wf first second d original.2).2))

theorem measurable_blockSplit : Measurable (blockSplit data wf first second d) := by
  have hu : Measurable (fun original : Original =>
      untouchedSplit data wf first second d original.1) :=
    (untouchedSplit data wf first second d).measurable.comp measurable_fst
  have hc : Measurable (fun original : Original =>
      classSplit data wf first second d original.2) :=
    (measurable_classSplit data wf first second d).comp measurable_snd
  exact (hu.fst.prodMk hc.fst).prodMk (hu.snd.prodMk hc.snd)

/-- Exact original-coordinate reassembly, not a definition of a source measure. -/
def blockJoin (pair : BF × BX) : Original :=
  ((untouchedSplit data wf first second d).symm (pair.1.1, pair.2.1),
    classJoin data wf first second d (pair.1.2, pair.2.2))

theorem measurable_blockJoin : Measurable (blockJoin data wf first second d) :=
  ((untouchedSplit data wf first second d).symm.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_classJoin data wf first second d).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

theorem blockJoin_split (original : Original) :
    blockJoin data wf first second d (blockSplit data wf first second d original) = original := by
  apply Prod.ext
  · exact (untouchedSplit data wf first second d).symm_apply_apply original.1
  · exact classJoin_split data wf first second d original.2

private def rootPairing (Q : BF × BX → ℝ≥0∞) (pair : (UF × UX) × CF) : ℝ≥0∞ :=
  ∫⁻ roots : RX, Q ((pair.1.1, pair.2),
    (pair.1.2, fixedClassReader data wf first second d pair.2 roots))

private theorem measurable_rootPairing {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (rootPairing data wf first second d Q) := by
  have hfree : Measurable (fun p : ((UF × UX) × CF) × RX => p.1.2) :=
    measurable_snd.comp measurable_fst
  have huf : Measurable (fun p : ((UF × UX) × CF) × RX => p.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hux : Measurable (fun p : ((UF × UX) × CF) × RX => p.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hfixed := (measurable_fixedClassReader data wf first second d).comp
    (hfree.prodMk measurable_snd)
  exact (hQ.comp ((huf.prodMk hfree).prodMk (hux.prodMk hfixed))).lintegral_prod_right'

private theorem rootPairing_eq (Q : BF × BX → ℝ≥0∞) (hQ : Measurable Q)
    (pair : (UF × UX) × CF) :
    rootPairing data wf first second d Q pair =
      ∫⁻ fixed : CX, Q ((pair.1.1, pair.2), (pair.1.2, fixed))
        ∂fixedClassFiber data wf first second d pair.2 := by
  rw [fixedClassFiber_eq_root_map]
  symm
  exact lintegral_map
    (hQ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((measurable_fixedClassReader data wf first second d).comp
      (measurable_const.prodMk measurable_id))

private theorem independentBlocks_eq {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂fixedBlockFiber data wf first second d free ∂freeBlockMeasure data wf first second d) =
      ∫⁻ uf : UF, ∫⁻ free : CF, ∫⁻ ux : UX,
        rootPairing data wf first second d Q ((uf, ux), free)
        ∂(volume : Measure UX) ∂freeChains data wf first second d
        ∂(volume : Measure UF) := by
  letI := sigmaFinite_freeChains data wf first second d
  have fiber (free : BF) :
      (∫⁻ fixed, Q (free, fixed) ∂fixedBlockFiber data wf first second d free) =
        ∫⁻ ux : UX, rootPairing data wf first second d Q ((free.1, ux), free.2) := by
    letI := sigmaFinite_fixedClassFiber data wf first second d free.2
    unfold fixedBlockFiber
    refine (lintegral_prod (μ := (volume : Measure UX))
      (ν := fixedClassFiber data wf first second d free.2)
      (fun fixed : BX => Q (free, fixed))
      (hQ.comp measurable_prodMk_left).aemeasurable).trans ?_
    apply lintegral_congr
    intro ux
    exact (rootPairing_eq data wf first second d Q hQ ((free.1, ux), free.2)).symm
  simp_rw [fiber]
  have hm : Measurable (fun p : BF × UX =>
      rootPairing data wf first second d Q ((p.1.1, p.2), p.1.2)) :=
    (measurable_rootPairing data wf first second d hQ).comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  rw [freeBlockMeasure]
  exact lintegral_prod _ hm.lintegral_prod_right'.aemeasurable

/-- Actual original UNION source, arbitrary original selections, SAME joint
test: native/selected-chain free outer, native/copy/retained-chain fixed inner.
There is no nonempty first-free class or caller source-law premise. -/
theorem lintegral_originalUnionBlock_firstSplit {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (blockSplit data wf first second d original)
      ∂OriginalUnionStarSource.blockMeasure hp first second ha d =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂fixedBlockFiber data wf first second d free ∂freeBlockMeasure data wf first second d := by
  letI := sigmaFinite_freeChains data wf first second d
  letI : SigmaFinite (chainProduct hp first second ha d) := by
    unfold chainProduct
    infer_instance
  have hm := measurable_rootPairing data wf first second d hQ
  calc
    _ = ∫⁻ untouched : U, ∫⁻ free : CF,
        rootPairing data wf first second d Q (untouchedSplit data wf first second d untouched, free)
        ∂freeChains data wf first second d ∂(volume : Measure U) := by
      rw [OriginalUnionStarSource.blockMeasure]
      refine (lintegral_prod _
        (hQ.comp (measurable_blockSplit data wf first second d)).aemeasurable).trans ?_
      apply lintegral_congr
      intro untouched
      have same := lintegral_originalUnionClasses_firstSplit data wf first second d
        (Q := fun pair : CF × CX => Q
          (((untouchedSplit data wf first second d untouched).1, pair.1),
            ((untouchedSplit data wf first second d untouched).2, pair.2)))
        (hQ.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))
      refine same.trans ?_
      apply lintegral_congr
      intro free
      exact (rootPairing_eq data wf first second d Q hQ
        (untouchedSplit data wf first second d untouched, free)).symm
    _ = ∫⁻ uf : UF, ∫⁻ ux : UX, ∫⁻ free : CF,
        rootPairing data wf first second d Q ((uf, ux), free)
        ∂freeChains data wf first second d ∂(volume : Measure UX)
        ∂(volume : Measure UF) :=
      ((measurePreserving_untouchedSplit data wf first second d).lintegral_comp
        hm.lintegral_prod_right').trans
        (lintegral_prod _ hm.lintegral_prod_right'.aemeasurable)
    _ = ∫⁻ uf : UF, ∫⁻ free : CF, ∫⁻ ux : UX,
        rootPairing data wf first second d Q ((uf, ux), free)
        ∂(volume : Measure UX) ∂freeChains data wf first second d
        ∂(volume : Measure UF) := by
      apply lintegral_congr
      intro uf
      exact lintegral_lintegral_swap
        (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    _ = _ := (independentBlocks_eq data wf first second d hQ).symm

/-- SAME original all-edge observable and original fixed tuple, using the
proved exact coordinate recovery. No fixed-end volume is inserted. -/
theorem lintegral_originalUnionBlock_fixed_allEdge
    (fixed : Definition73FixedPhaseConfiguration d M)
    {Q : Definition73AllEdgePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (OriginalUnionStarSource.allEdgeReader hp first second d fixed original)
      ∂OriginalUnionStarSource.blockMeasure hp first second ha d =
      ∫⁻ free, ∫⁻ other, Q (OriginalUnionStarSource.allEdgeReader hp first second d fixed
        (blockJoin data wf first second d (free, other)))
        ∂fixedBlockFiber data wf first second d free ∂freeBlockMeasure data wf first second d := by
  have joint := lintegral_originalUnionBlock_firstSplit data wf first second d
    (hQ.comp ((OriginalUnionStarSource.measurable_allEdgeReader hp first second d fixed).comp
      (measurable_blockJoin data wf first second d)))
  simpa only [Function.comp_apply, blockJoin_split] using joint

end

end Boltzmann.Molecule.ActualTwoSidedUnionBlockSource
