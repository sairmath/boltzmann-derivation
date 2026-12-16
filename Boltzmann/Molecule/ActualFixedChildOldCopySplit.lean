module

public import Boltzmann.Molecule.ActualFixedChildSourceReadback

/-!
# Old parent copies split at the actual fixed-child cut

Each old complementary bond is first identified with its actual first-fixed
STAR and then assigned by the actual child cut. Both side laws are independent
finite products of Dirac factors at the SAME supplied parent-free anchors.
No original root is resampled. New-child chains, untouched volume and all
clock/radial factors remain separate. This is not a whole operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildOldCopySplit

open Classical MeasureTheory ActualCutStarVectorSplit
open ActualBothChildClassAllocation ActualTwoSidedUnionClassSource
open ActualFixedChildSourceInsertion ActualFixedChildSourceReadback
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom)

local notation "Child" => generalCutOutputData data wf selection false
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection false
local notation "second" => originalChildSelection data wf selection false childSelection
local notation "CP" => FreeRootClass data wf selection second

/-- The original complementary bond has its literal actual first-fixed STAR. -/
def firstFixedCopyStar (edgeClass : CP)
    (bond : CopyBond data wf selection second edgeClass.val) :
    Definition73StarEdge (MoleculeData.incidence Child) :=
  fixedIndexOutputEquiv data wf selection childSelection
    ⟨Sum.inr ⟨edgeClass.val, bond.val⟩, by
      have absent := bond.property
      rw [mem_firstFreeBonds] at absent
      cases value : OriginalStarSide data wf selection
        (OriginalUnionStarSource.starBlockEquiv wf.linePathWellFormed selection second
          (Sum.inr ⟨edgeClass.val, bond.val⟩)) <;> simp_all⟩

def childSide (edgeClass : CP) (bond : CopyBond data wf selection second edgeClass.val) : Bool :=
  OriginalStarSide Child ChildWF childSelection
    (firstFixedCopyStar data wf selection childSelection edgeClass bond)

abbrev FreeCopyBond (edgeClass : CP) :=
  {bond : CopyBond data wf selection second edgeClass.val //
    childSide data wf selection childSelection edgeClass bond = true}
abbrev FixedCopyBond (edgeClass : CP) :=
  {bond : CopyBond data wf selection second edgeClass.val //
    ¬ childSide data wf selection childSelection edgeClass bond = true}

theorem fixedCopyBond_side (edgeClass : CP)
    (bond : FixedCopyBond data wf selection childSelection edgeClass) :
    childSide data wf selection childSelection edgeClass bond.val = false := by
  have absent := bond.property
  cases value : childSide data wf selection childSelection edgeClass bond.val <;> simp_all

variable (d : ℕ)

abbrev FreeCopyPhases := ∀ edgeClass : CP,
  FreeCopyBond data wf selection childSelection edgeClass → PhasePoint d
abbrev FixedCopyPhases := ∀ edgeClass : CP,
  FixedCopyBond data wf selection childSelection edgeClass → PhasePoint d

local notation "Copies" => CopyClassPhases data wf selection second d
local notation "ParentFree" => FreeClassPhases data wf selection second d
local notation "F" => FreeCopyPhases data wf selection childSelection d
local notation "X" => FixedCopyPhases data wf selection childSelection d

/-- Pointwise actual reader equality, including off-diagonal old copies. -/
theorem firstFixedCopyStar_phase
    (inner : InsertedFixedBlock data wf selection childSelection d)
    (edgeClass : CP) (bond : CopyBond data wf selection second edgeClass.val) :
    fixedStarReader data wf selection childSelection d inner
      (firstFixedCopyStar data wf selection childSelection edgeClass bond) =
        inner.2.1 edgeClass bond := by
  unfold firstFixedCopyStar
  rw [fixedStarReader_index]
  simp only [fixedIndexReader, dite_eq_left edgeClass.property]

def copySplit (original : Copies) : F × X :=
  ((fun edgeClass bond => original edgeClass bond.val),
    fun edgeClass bond => original edgeClass bond.val)

theorem measurable_copySplit : Measurable (copySplit data wf selection childSelection d) :=
  (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
    (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass)).prodMk
    (measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun bond =>
      (measurable_pi_apply bond.val).comp (measurable_pi_apply edgeClass))

/-- Exact reassembly keeps every old complementary bond, on both sides. -/
def copyJoin (pair : F × X) : Copies := fun edgeClass bond =>
  if belongs : childSide data wf selection childSelection edgeClass bond = true then
    pair.1 edgeClass ⟨bond, belongs⟩ else pair.2 edgeClass ⟨bond, belongs⟩

theorem measurable_copyJoin : Measurable (copyJoin data wf selection childSelection d) := by
  apply measurable_pi_iff.mpr
  intro edgeClass
  apply measurable_pi_iff.mpr
  intro bond
  by_cases belongs : childSide data wf selection childSelection edgeClass bond = true
  · simp only [copyJoin, dite_eq_left belongs]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [copyJoin, dite_eq_right belongs]
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)

theorem copyJoin_free (pair : F × X) (edgeClass : CP)
    (bond : FreeCopyBond data wf selection childSelection edgeClass) :
    copyJoin data wf selection childSelection d pair edgeClass bond.val = pair.1 edgeClass bond := by
  simp only [copyJoin, dite_eq_left bond.property]

theorem copyJoin_fixed (pair : F × X) (edgeClass : CP)
    (bond : FixedCopyBond data wf selection childSelection edgeClass) :
    copyJoin data wf selection childSelection d pair edgeClass bond.val = pair.2 edgeClass bond := by
  simp only [copyJoin, dite_eq_right bond.property]

theorem copyJoin_split (original : Copies) :
    copyJoin data wf selection childSelection d
      (copySplit data wf selection childSelection d original) = original := by
  funext edgeClass bond
  unfold copyJoin
  split <;> rfl

theorem copySplit_join (pair : F × X) :
    copySplit data wf selection childSelection d
      (copyJoin data wf selection childSelection d pair) = pair := by
  apply Prod.ext
  · funext edgeClass bond
    exact copyJoin_free data wf selection childSelection d pair edgeClass bond
  · funext edgeClass bond
    exact copyJoin_fixed data wf selection childSelection d pair edgeClass bond

def freeCopies (free : ParentFree) : F :=
  fun edgeClass _ => free edgeClass (freeAnchor data wf selection second edgeClass)
def fixedCopies (free : ParentFree) : X :=
  fun edgeClass _ => free edgeClass (freeAnchor data wf selection second edgeClass)

/-- Native old-copy Dirac factors on actual child-free bonds; no new root. -/
def freeCopyFiber (free : ParentFree) : Measure F :=
  Measure.pi fun edgeClass : CP => Measure.pi fun _ :
    FreeCopyBond data wf selection childSelection edgeClass =>
      Measure.dirac (free edgeClass (freeAnchor data wf selection second edgeClass))

/-- The complementary old-copy factors use the SAME parent-free anchors. -/
def fixedCopyFiber (free : ParentFree) : Measure X :=
  Measure.pi fun edgeClass : CP => Measure.pi fun _ :
    FixedCopyBond data wf selection childSelection edgeClass =>
      Measure.dirac (free edgeClass (freeAnchor data wf selection second edgeClass))

theorem freeCopyFiber_eq_dirac (free : ParentFree) :
    freeCopyFiber data wf selection childSelection d free =
      Measure.dirac (freeCopies data wf selection childSelection d free) := by
  unfold freeCopyFiber
  have factors (edgeClass : CP) :
      (Measure.pi fun _ : FreeCopyBond data wf selection childSelection edgeClass =>
        Measure.dirac (free edgeClass (freeAnchor data wf selection second edgeClass))) =
      Measure.dirac (freeCopies data wf selection childSelection d free edgeClass) :=
    ActualCutClassProduct.finitePiDirac _
  simp_rw [factors]
  exact ActualCutClassProduct.finitePiDirac _

theorem fixedCopyFiber_eq_dirac (free : ParentFree) :
    fixedCopyFiber data wf selection childSelection d free =
      Measure.dirac (fixedCopies data wf selection childSelection d free) := by
  unfold fixedCopyFiber
  have factors (edgeClass : CP) :
      (Measure.pi fun _ : FixedCopyBond data wf selection childSelection edgeClass =>
        Measure.dirac (free edgeClass (freeAnchor data wf selection second edgeClass))) =
      Measure.dirac (fixedCopies data wf selection childSelection d free edgeClass) :=
    ActualCutClassProduct.finitePiDirac _
  simp_rw [factors]
  exact ActualCutClassProduct.finitePiDirac _

theorem measurable_freeCopyFiber : Measurable (freeCopyFiber data wf selection childSelection d) := by
  have same : freeCopyFiber data wf selection childSelection d =
      fun free => Measure.dirac (freeCopies data wf selection childSelection d free) :=
    funext (freeCopyFiber_eq_dirac data wf selection childSelection d)
  rw [same]
  exact Measure.measurable_dirac.comp (measurable_pi_iff.mpr fun edgeClass =>
    measurable_pi_iff.mpr fun _ =>
      (measurable_pi_apply _).comp (measurable_pi_apply edgeClass))

theorem measurable_fixedCopyFiber : Measurable (fixedCopyFiber data wf selection childSelection d) := by
  have same : fixedCopyFiber data wf selection childSelection d =
      fun free => Measure.dirac (fixedCopies data wf selection childSelection d free) :=
    funext (fixedCopyFiber_eq_dirac data wf selection childSelection d)
  rw [same]
  exact Measure.measurable_dirac.comp (measurable_pi_iff.mpr fun edgeClass =>
    measurable_pi_iff.mpr fun _ =>
      (measurable_pi_apply _).comp (measurable_pi_apply edgeClass))

/-- Exact conditional measure split, proved from the genuine old copy law. -/
theorem map_copyProduct_copySplit (free : ParentFree) :
    (copyProduct data wf selection second d free).map
      (copySplit data wf selection childSelection d) =
        (freeCopyFiber data wf selection childSelection d free).prod
          (fixedCopyFiber data wf selection childSelection d free) := by
  rw [copyProduct_eq_dirac, Measure.map_dirac' (measurable_copySplit data wf selection childSelection d),
    freeCopyFiber_eq_dirac, fixedCopyFiber_eq_dirac, Measure.dirac_prod_dirac]
  rfl

/-- SAME arbitrary original copy observable; preserve the supplied outer
free tuple and integrate child-free copies before child-fixed copies. -/
theorem lintegral_copyProduct_copyJoin (free : ParentFree) (Q : Copies → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ original, Q original ∂copyProduct data wf selection second d free) =
      ∫⁻ childFree, ∫⁻ childFixed,
        Q (copyJoin data wf selection childSelection d (childFree, childFixed))
        ∂fixedCopyFiber data wf selection childSelection d free
        ∂freeCopyFiber data wf selection childSelection d free := by
  letI : SigmaFinite (fixedCopyFiber data wf selection childSelection d free) := by
    rw [fixedCopyFiber_eq_dirac]
    infer_instance
  have observable := hQ.comp (measurable_copyJoin data wf selection childSelection d)
  have transport := (lintegral_map observable
    (measurable_copySplit data wf selection childSelection d)
    (μ := copyProduct data wf selection second d free)).symm
  rw [map_copyProduct_copySplit] at transport
  simp only [Function.comp_apply, copyJoin_split] at transport
  exact transport.trans (lintegral_prod _ observable.aemeasurable)

end

end Boltzmann.Molecule.ActualFixedChildOldCopySplit
