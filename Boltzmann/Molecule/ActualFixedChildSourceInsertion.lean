module

public import Boltzmann.Molecule.ActualFixedChildRetainedFamily
public import Boltzmann.Molecule.ActualTwoSidedUnionBlockSource

/-!
# Actual fixed-child family inside the WHOLE original union source

The fixed inner source keeps its original untouched volume and parent-root
copy fiber. Only its independently retained chain family is transported to
the actual child's independently specified new-class chain family. No
infinite marginal is canceled, no fresh parent root is inserted, and the
first-free outer parameter remains fixed throughout the inner transport.

This is the whole-source insertion needed before the fixed-child ordered
kernel reader and the existing common-profile limit. The final consumer
keeps one arbitrary correlated observable and the SAME original fixed tuple.
It does not yet split the child into its own two output kernels or claim
the complete Proposition 8.18 operation induction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildSourceInsertion

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents
open ActualBothChildClassAllocation ActualBothChildFamilySource
open ActualFixedChildRetainedFamily ActualTwoSidedUnionClassSource
open ActualTwoSidedUnionBlockSource
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom) (d : ℕ)

local notation "second" => originalChildSelection data wf selection false childSelection
local notation "BF" => FreeBlock data wf selection second d
local notation "BX" => FixedBlock data wf selection second d
local notation "UX" => FixedUntouched data wf selection second → PhasePoint d
local notation "Copies" => CopyClassPhases data wf selection second d
local notation "Child" => ChildFamilyPhases data wf selection false childSelection d

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance untouchedVolume_sigmaFinite : SigmaFinite (volume : Measure UX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Native untouched coordinates, old parent copies, and actual NEW child chains. -/
abbrev InsertedFixedBlock := UX × (Copies × Child)

local notation "IX" => InsertedFixedBlock data wf selection childSelection d

/-- Independent actual inner law; it is not defined as a source pushforward. -/
def insertedFixedFiber (free : BF) : Measure IX :=
  (volume : Measure UX).prod
    ((copyProduct data wf selection second d free.2).prod
      (childFamilyMeasure data wf selection false childSelection d))

/-- Retain every old copy/untouched coordinate and relabel genuine new chains only. -/
def fixedCoordinates : BX ≃ᵐ IX :=
  (MeasurableEquiv.refl UX).prodCongr
    ((MeasurableEquiv.refl Copies).prodCongr
      (retainedFamilyPhases data wf selection childSelection d))

/-- Source transport with the SAME supplied outer free assignment. -/
theorem measurePreserving_fixedCoordinates (free : BF) :
    MeasurePreserving (fixedCoordinates data wf selection childSelection d)
      (fixedBlockFiber data wf selection second d free)
      (insertedFixedFiber data wf selection childSelection d free) := by
  letI : SigmaFinite (copyProduct data wf selection second d free.2) := by
    rw [copyProduct_eq_dirac]
    infer_instance
  letI : SigmaFinite (retainedChains data wf selection second d) := by
    unfold retainedChains
    exact Measure.pi.sigmaFinite _
  letI := sigmaFinite_fixedClassFiber data wf selection second d free.2
  exact (MeasurePreserving.id (volume : Measure UX)).prod
    ((MeasurePreserving.id (copyProduct data wf selection second d free.2)).prod
      (measurePreserving_retainedFamilyPhases data wf selection childSelection d))

/-- Whole independent inner measure identity, not a marginal or support argument. -/
theorem map_fixedBlockFiber_fixedCoordinates (free : BF) :
    (fixedBlockFiber data wf selection second d free).map
        (fixedCoordinates data wf selection childSelection d) =
      insertedFixedFiber data wf selection childSelection d free :=
  (measurePreserving_fixedCoordinates data wf selection childSelection d free).map_eq

/-- Original union coordinates recovered from the inserted actual child family. -/
def originalReader (input : BF × IX) :
    OriginalUnionStarSource.UnionPhaseBlocks wf.linePathWellFormed selection second d :=
  blockJoin data wf selection second d
    (input.1, (fixedCoordinates data wf selection childSelection d).symm input.2)

theorem measurable_originalReader :
    Measurable (originalReader data wf selection childSelection d) :=
  (measurable_blockJoin data wf selection second d).comp
    (measurable_fst.prodMk
      ((fixedCoordinates data wf selection childSelection d).symm.measurable.comp measurable_snd))

/-- The whole original source becomes the independent actual-family inner law.
The arbitrary joint test may retain correlations with all outer/ancestor data. -/
theorem lintegral_originalUnionBlock_insertedFixedFamily
    (Q : OriginalUnionStarSource.UnionPhaseBlocks
      wf.linePathWellFormed selection second d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original
      ∂OriginalUnionStarSource.blockMeasure wf.linePathWellFormed selection second
        wf.parentAcyclic d) =
      ∫⁻ free, ∫⁻ fixed, Q (originalReader data wf selection childSelection d (free, fixed))
        ∂insertedFixedFiber data wf selection childSelection d free
        ∂freeBlockMeasure data wf selection second d := by
  have firstSplit := lintegral_originalUnionBlock_firstSplit data wf selection second d
    (hQ.comp (measurable_blockJoin data wf selection second d))
  simp only [Function.comp_apply, blockJoin_split] at firstSplit
  refine firstSplit.trans ?_
  apply lintegral_congr
  intro free
  have observable : Measurable (fun fixed : IX =>
      Q (originalReader data wf selection childSelection d (free, fixed))) :=
    hQ.comp ((measurable_originalReader data wf selection childSelection d).comp
      measurable_prodMk_left)
  have transport :=
    (measurePreserving_fixedCoordinates data wf selection childSelection d free).lintegral_comp
      observable
  simpa only [originalReader, MeasurableEquiv.symm_apply_apply] using transport

/-- Actual all-edge application: no extra fixed-end volume or factorized test. -/
theorem lintegral_originalUnionBlock_fixed_allEdge_inserted
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgePhaseConfiguration d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ original, Q (OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed
        selection second d fixed original)
      ∂OriginalUnionStarSource.blockMeasure wf.linePathWellFormed selection second
        wf.parentAcyclic d) =
      ∫⁻ free, ∫⁻ inner, Q (OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed
        selection second d fixed
          (originalReader data wf selection childSelection d (free, inner)))
        ∂insertedFixedFiber data wf selection childSelection d free
        ∂freeBlockMeasure data wf selection second d :=
  lintegral_originalUnionBlock_insertedFixedFamily data wf selection childSelection d _
    (hQ.comp (OriginalUnionStarSource.measurable_allEdgeReader
      wf.linePathWellFormed selection second d fixed))

end

end Boltzmann.Molecule.ActualFixedChildSourceInsertion
