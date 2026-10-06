module

public import Boltzmann.Molecule.ActualNewChildFamilyCut
public import Boltzmann.Molecule.ActualFixedChildUntouchedSplit
public import Boltzmann.Molecule.ActualFixedChildOldCopySplit

/-!
# Independent kernels for a cut in the actual fixed child

The parent-free assignment stays outside BOTH child factors. Native untouched
volumes, inherited old-copy Diracs, and genuine new selected-chain/copy laws
are specified independently, before proving their SAME-Q source identity.
No root is resampled and no infinite factor is discarded. This supplies the
fixed-side source seam for the already proved joint profile limit; the
actual STAR readers and signed joint application are separate consumers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildKernels

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents
open ActualBothChildClassAllocation ActualBothChildFamilySource
open ActualTwoSidedUnionClassSource ActualTwoSidedUnionBlockSource
open ActualFixedChildSourceInsertion ActualFixedChildUntouchedSplit
open ActualFixedChildOldCopySplit ActualNewChildFamilyCut
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (generalCutOutputData data wf selection false).incidence.Atom)
  (d : ℕ)

local notation "second" => originalChildSelection data wf selection false childSelection
local notation "BF" => FreeBlock data wf selection second d
local notation "IX" => InsertedFixedBlock data wf selection childSelection d
local notation "U" => FixedUntouched data wf selection second → PhasePoint d
local notation "UF" => SecondFree data wf selection childSelection → PhasePoint d
local notation "UX" => SecondFixed data wf selection childSelection → PhasePoint d
local notation "OF" => FreeCopyPhases data wf selection childSelection d
local notation "OX" => FixedCopyPhases data wf selection childSelection d
local notation "NF" => FreeFamilyPhases data wf selection false childSelection d
local notation "NX" => FixedFamilyPhases data wf selection false childSelection d
local notation "N" => ChildFamilyPhases data wf selection false childSelection d

abbrev ChildFreeBlock := UF × (OF × NF)
abbrev ChildFixedBlock := UX × (OX × NX)
local notation "CF" => ChildFreeBlock data wf selection childSelection d
local notation "CX" => ChildFixedBlock data wf selection childSelection d

/-- Independent actual free factors, still conditioned on the SAME parent. -/
def childFreeMeasure (parent : BF) : Measure CF :=
  (volume : Measure UF).prod
    ((freeCopyFiber data wf selection childSelection d parent.2).prod
      (freeFamilyMeasure data wf selection false childSelection d))

/-- Independent fixed factors retain both ancestor and child-free dependence. -/
def childFixedFiber (parent : BF) (free : CF) : Measure CX :=
  (volume : Measure UX).prod
    ((fixedCopyFiber data wf selection childSelection d parent.2).prod
      (fixedFamilyFiber data wf selection false childSelection d free.2.2))

def innerJoin (pair : CF × CX) : IX :=
  ((childUntouchedSplit data wf selection childSelection d).symm (pair.1.1, pair.2.1),
    (copyJoin data wf selection childSelection d (pair.1.2.1, pair.2.2.1),
      familyJoin data wf selection false childSelection d (pair.1.2.2, pair.2.2.2)))

theorem measurable_innerJoin : Measurable (innerJoin data wf selection childSelection d) := by
  exact ((childUntouchedSplit data wf selection childSelection d).symm.measurable.comp
    (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    (((measurable_copyJoin data wf selection childSelection d).comp
      (measurable_fst.snd.fst.prodMk measurable_snd.snd.fst)).prodMk
    ((measurable_familyJoin data wf selection false childSelection d).comp
      (measurable_fst.snd.snd.prodMk measurable_snd.snd.snd)))

def sourceJoin (parent : BF) (pair : CF × CX) :
    OriginalUnionStarSource.UnionPhaseBlocks wf.linePathWellFormed selection second d :=
  originalReader data wf selection childSelection d
    (parent, innerJoin data wf selection childSelection d pair)

theorem measurable_sourceJoin : Measurable (fun input : BF × (CF × CX) =>
    sourceJoin data wf selection childSelection d input.1 input.2) :=
  (measurable_originalReader data wf selection childSelection d).comp
    (measurable_fst.prodMk ((measurable_innerJoin data wf selection childSelection d).comp measurable_snd))

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

def freeReader (parent : BF) (input : UF × NF) : CF :=
  (input.1, (freeCopies data wf selection childSelection d parent.2, input.2))

def fixedReader (parent : BF) (free : CF) (untouched : UX) : CX :=
  (untouched, (fixedCopies data wf selection childSelection d parent.2,
    copiesFromFree data wf selection false childSelection d free.2.2))

theorem measurable_freeReader (parent : BF) :
    Measurable (freeReader data wf selection childSelection d parent) :=
  measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

theorem measurable_fixedReader (parent : BF) :
    Measurable (fun pair : CF × UX => fixedReader data wf selection childSelection d parent pair.1 pair.2) :=
  measurable_snd.prodMk (measurable_const.prodMk
    ((measurable_copiesFromFree data wf selection false childSelection d).comp measurable_fst.snd.snd))

/-- Only genuine Dirac factors are evaluated; untouched volume remains. -/
theorem lintegral_childFixedFiber (parent : BF) (free : CF)
    (Q : CX → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ fixed, Q fixed ∂childFixedFiber data wf selection childSelection d parent free) =
      ∫⁻ untouched : UX, Q (fixedReader data wf selection childSelection d parent free untouched) := by
  rw [childFixedFiber, fixedCopyFiber_eq_dirac, fixedFamilyFiber_eq_dirac,
    Measure.dirac_prod_dirac, Measure.prod_dirac]
  exact lintegral_map hQ measurable_prodMk_right

theorem lintegral_childFreeMeasure (parent : BF) (Q : CF → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ free, Q free ∂childFreeMeasure data wf selection childSelection d parent) =
      ∫⁻ untouched : UF, ∫⁻ family,
        Q (freeReader data wf selection childSelection d parent (untouched, family))
        ∂freeFamilyMeasure data wf selection false childSelection d := by
  letI := sigmaFinite_freeFamilyMeasure data wf selection false childSelection d
  rw [childFreeMeasure, freeCopyFiber_eq_dirac]
  rw [lintegral_prod _ hQ.aemeasurable]
  apply lintegral_congr
  intro untouched
  rw [Measure.dirac_prod]
  exact lintegral_map (hQ.comp measurable_prodMk_left) measurable_prodMk_left

/-- The full inner integral is measurable in its actual child-free argument. -/
theorem measurable_childFixedFiber_lintegral (parent : BF)
    {Q : CF × CX → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun free => ∫⁻ fixed, Q (free, fixed)
      ∂childFixedFiber data wf selection childSelection d parent free) := by
  have same (free : CF) := lintegral_childFixedFiber data wf selection childSelection d
    parent free (fun fixed => Q (free, fixed)) (hQ.comp measurable_prodMk_left)
  simp_rw [same]
  exact (hQ.comp (measurable_fst.prodMk
    (measurable_fixedReader data wf selection childSelection d parent))).lintegral_prod_right'

theorem lintegral_childKernels_normalized (parent : BF)
    {Q : CF × CX → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂childFixedFiber data wf selection childSelection d parent free
      ∂childFreeMeasure data wf selection childSelection d parent) =
    ∫⁻ uf : UF, ∫⁻ nf, ∫⁻ ux : UX,
      Q (freeReader data wf selection childSelection d parent (uf, nf),
        fixedReader data wf selection childSelection d parent
          (freeReader data wf selection childSelection d parent (uf, nf)) ux)
      ∂(volume : Measure UX)
      ∂freeFamilyMeasure data wf selection false childSelection d := by
  rw [lintegral_childFreeMeasure data wf selection childSelection d parent _
    (measurable_childFixedFiber_lintegral data wf selection childSelection d parent hQ)]
  apply lintegral_congr
  intro uf
  apply lintegral_congr
  intro nf
  exact lintegral_childFixedFiber data wf selection childSelection d parent _ _
    (hQ.comp measurable_prodMk_left)

/-- Whole inserted source, in actual child-free then child-fixed order.
Only independent native factors are interchanged by Tonelli; both old-copy
laws retain the SAME parent argument, and new copies retain their free family. -/
theorem lintegral_insertedFixedFiber_childKernels (parent : BF)
    (Q : IX → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ inner, Q inner ∂insertedFixedFiber data wf selection childSelection d parent) =
      ∫⁻ free, ∫⁻ fixed, Q (innerJoin data wf selection childSelection d (free, fixed))
        ∂childFixedFiber data wf selection childSelection d parent free
        ∂childFreeMeasure data wf selection childSelection d parent := by
  letI := sigmaFinite_freeFamilyMeasure data wf selection false childSelection d
  letI : SigmaFinite (childFamilyMeasure data wf selection false childSelection d) := by
    unfold childFamilyMeasure
    exact Measure.pi.sigmaFinite _
  let R : U × NF → ℝ≥0∞ := fun pair => Q (pair.1,
    (copies data wf selection second d parent.2,
      familyJoin data wf selection false childSelection d
        (pair.2, copiesFromFree data wf selection false childSelection d pair.2)))
  have hR : Measurable R := hQ.comp
    (measurable_fst.prodMk (measurable_const.prodMk
      ((measurable_familyJoin data wf selection false childSelection d).comp
        (measurable_snd.prodMk
          ((measurable_copiesFromFree data wf selection false childSelection d).comp measurable_snd)))))
  have original : (∫⁻ inner, Q inner
      ∂insertedFixedFiber data wf selection childSelection d parent) =
      ∫⁻ u : U, ∫⁻ nf, R (u, nf)
        ∂freeFamilyMeasure data wf selection false childSelection d := by
    rw [insertedFixedFiber, copyProduct_eq_dirac, lintegral_prod _ hQ.aemeasurable]
    apply lintegral_congr
    intro u
    rw [Measure.dirac_prod]
    have mapIntegral := lintegral_map
      (f := fun pair : CopyClassPhases data wf selection second d × N => Q (u, pair))
      (g := fun n : N => (copies data wf selection second d parent.2, n))
      (hQ.comp measurable_prodMk_left)
      measurable_prodMk_left (μ := childFamilyMeasure data wf selection false childSelection d)
    rw [mapIntegral]
    have chain := lintegral_childFamilyMeasure_actualJoin data wf selection false childSelection d
      (fun n : N => Q (u, (copies data wf selection second d parent.2, n)))
      (hQ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    simp_rw [fixedFamilyFiber_eq_dirac, lintegral_dirac] at chain
    exact chain
  have oldCopies : copyJoin data wf selection childSelection d
      (freeCopies data wf selection childSelection d parent.2,
        fixedCopies data wf selection childSelection d parent.2) =
        copies data wf selection second d parent.2 := by
    funext edgeClass bond
    unfold copyJoin
    split <;> rfl
  have normalized := lintegral_childKernels_normalized data wf selection childSelection d parent
    (hQ.comp (measurable_innerJoin data wf selection childSelection d))
  simp only [Function.comp_apply, innerJoin, freeReader, fixedReader, oldCopies] at normalized
  calc
    _ = ∫⁻ u : U, ∫⁻ nf, R (u, nf)
        ∂freeFamilyMeasure data wf selection false childSelection d := original
    _ = ∫⁻ uf : UF, ∫⁻ ux : UX, ∫⁻ nf,
        R ((childUntouchedSplit data wf selection childSelection d).symm (uf, ux), nf)
        ∂freeFamilyMeasure data wf selection false childSelection d :=
      lintegral_childUntouchedJoin data wf selection childSelection d _ hR.lintegral_prod_right'
    _ = ∫⁻ uf : UF, ∫⁻ nf, ∫⁻ ux : UX,
        R ((childUntouchedSplit data wf selection childSelection d).symm (uf, ux), nf)
        ∂(volume : Measure UX)
        ∂freeFamilyMeasure data wf selection false childSelection d := by
      apply lintegral_congr
      intro uf
      have hm : Measurable (fun pair : UX × NF =>
          R ((childUntouchedSplit data wf selection childSelection d).symm (uf, pair.1), pair.2)) :=
        hR.comp (((childUntouchedSplit data wf selection childSelection d).symm.measurable.comp
          (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
      exact lintegral_lintegral_swap hm.aemeasurable
    _ = _ := normalized.symm

/-- Actual whole original union source, parent F / child XF / child XX.
The arbitrary test retains all correlations and every original coordinate. -/
theorem lintegral_originalUnion_actualFixedChild
    (Q : OriginalUnionStarSource.UnionPhaseBlocks
      wf.linePathWellFormed selection second d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂OriginalUnionStarSource.blockMeasure wf.linePathWellFormed selection second wf.parentAcyclic d) =
      ∫⁻ parent, ∫⁻ free, ∫⁻ fixed,
        Q (sourceJoin data wf selection childSelection d parent (free, fixed))
        ∂childFixedFiber data wf selection childSelection d parent free
        ∂childFreeMeasure data wf selection childSelection d parent
        ∂freeBlockMeasure data wf selection second d := by
  refine (lintegral_originalUnionBlock_insertedFixedFamily data wf selection childSelection d Q hQ).trans ?_
  apply lintegral_congr
  intro parent
  exact lintegral_insertedFixedFiber_childKernels data wf selection childSelection d parent _
    (hQ.comp ((measurable_originalReader data wf selection childSelection d).comp measurable_prodMk_left))

end

end Boltzmann.Molecule.ActualFixedChildKernels
