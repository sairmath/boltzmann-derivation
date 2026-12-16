module

public import Boltzmann.Molecule.ActualTwoSidedUnionClassSource
public import Boltzmann.Molecule.ActualBothChildFamilySource

/-!
# Retained parent-fixed chains are the actual new fixed-child family

For a selection inside the actual FIXED child, an original union class has
a first-free bond exactly when it was already affected by the parent.
Thus the retained-root classes are precisely the genuinely new child
classes. Their original chains are retained, not replaced by a fresh root
or dropped using an empty incidence predicate. Exact family reindexing
and the existing genuine child-chain transport give the actual measure
identity with scalar one, including empty families and dimension zero.
This is a retained-family substitution, not a whole source/operator law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildRetainedFamily

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts GeneralCutStarData
open MoleculeData.GeneralCutComponents
open ActualCutStarVectorSplit ActualBothChildClassAllocation
open ActualBothChildNewClass ActualBothChildClassFamily ActualBothChildFamilySource
open ActualTwoSidedUnionClassSource OriginalUnionClassMeasure
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom)

local notation "second" => originalChildSelection data wf selection false childSelection

/-- A retained class cannot have been affected at the parent: every such
class has its actual free anchor. Conversely new fixed-child classes have
no first-free bonds, by their proved literal side allocation. -/
theorem firstFreeBonds_nonempty_iff_parentAffected
    (c : UnionClass wf.linePathWellFormed selection second) :
    (firstFreeBonds data wf selection second c).Nonempty ↔
      OriginalClassAffected wf.linePathWellFormed selection c.val := by
  constructor
  · intro nonempty
    by_contra unaffected
    let newly : NewlyAffectedClass data wf selection false childSelection := ⟨c, unaffected⟩
    have empty := newlyAffected_firstFreeBonds data wf selection false childSelection newly
    change firstFreeBonds data wf selection second c = ∅ at empty
    exact nonempty.ne_empty empty
  · intro affected
    let old : AffectedOriginalClass wf.linePathWellFormed selection := ⟨c.val, affected⟩
    obtain ⟨bond, member⟩ := freeBondFinset_nonempty data wf selection old
    refine ⟨bond, (mem_firstFreeBonds data wf selection second c bond).mpr ?_⟩
    have labels : OriginalUnionStarSource.starBlockEquiv wf.linePathWellFormed
        selection second (Sum.inr ⟨c, bond⟩) =
        originalStarBlockEquiv wf.linePathWellFormed selection (Sum.inr ⟨old, bond⟩) := by
      apply Subtype.ext
      rfl
    rw [labels]
    exact (mem_freeBondFinset_iff data wf selection old bond).mp member

/-- Exact original-class-preserving equivalence; no supplied carrier alignment. -/
def fixedRootClassEquiv : FixedRootClass data wf selection second ≃
    NewlyAffectedClass data wf selection false childSelection :=
  Equiv.subtypeEquivRight fun c =>
    not_congr (firstFreeBonds_nonempty_iff_parentAffected data wf selection childSelection c)

/-- Reindexing retains the original union class literally. -/
theorem fixedRootClassEquiv_val (c : FixedRootClass data wf selection second) :
    (fixedRootClassEquiv data wf selection childSelection c).val = c.val := rfl

/-- Only the class index changes; ALL original bond coordinates are retained. -/
def retainedOriginalFamilyPhases (d : ℕ) :
    RetainedClassPhases data wf selection second d ≃ᵐ
      OriginalFamilyPhases data wf selection false childSelection d :=
  MeasurableEquiv.piCongrLeft
    (fun c : NewlyAffectedClass data wf selection false childSelection =>
      OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val.val) → PhasePoint d)
    (fixedRootClassEquiv data wf selection childSelection)

/-- The independent retained-chain product becomes the independent new
original-family product solely by exact dependent finite reindexing. -/
theorem measurePreserving_retainedOriginalFamilyPhases (d : ℕ) :
    MeasurePreserving (retainedOriginalFamilyPhases data wf selection childSelection d)
      (retainedChains data wf selection second d)
      (originalFamilyMeasure data wf selection false childSelection d) := by
  classical
  exact measurePreserving_piCongrLeft
    (α := fun c : NewlyAffectedClass data wf selection false childSelection =>
      OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val.val) → PhasePoint d)
    (fun c : NewlyAffectedClass data wf selection false childSelection =>
      chainMeasure wf.linePathWellFormed selection second wf.parentAcyclic d c.val)
    (fixedRootClassEquiv data wf selection childSelection)

/-- The retained parent's chain coordinates become the actual child
canonical bond coordinates through their previously proved actual charts. -/
def retainedFamilyPhases (d : ℕ) :
    RetainedClassPhases data wf selection second d ≃ᵐ
      ChildFamilyPhases data wf selection false childSelection d :=
  (retainedOriginalFamilyPhases data wf selection childSelection d).trans
    (familyPhases data wf selection false childSelection d)

theorem measurable_retainedFamilyPhases (d : ℕ) :
    Measurable (retainedFamilyPhases data wf selection childSelection d) :=
  (retainedFamilyPhases data wf selection childSelection d).measurable

/-- Every actual child bond reads the SAME retained original bond phase,
including arbitrary off-diagonal inputs, without any support hypothesis. -/
theorem retainedFamilyPhases_apply (d : ℕ)
    (phases : RetainedClassPhases data wf selection second d)
    (c : FixedRootClass data wf selection second)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val.val)) :
    retainedFamilyPhases data wf selection childSelection d phases
      (classEquiv data wf selection false childSelection
        (fixedRootClassEquiv data wf selection childSelection c))
      (originalBondChildEquiv data wf selection false childSelection
        (fixedRootClassEquiv data wf selection childSelection c) bond) = phases c bond := by
  change familyPhases data wf selection false childSelection d
    (retainedOriginalFamilyPhases data wf selection childSelection d phases)
    (classEquiv data wf selection false childSelection
      (fixedRootClassEquiv data wf selection childSelection c))
    (originalBondChildEquiv data wf selection false childSelection
      (fixedRootClassEquiv data wf selection childSelection c) bond) = phases c bond
  rw [familyPhases_apply]
  have index := MeasurableEquiv.piCongrLeft_apply_apply
    (fixedRootClassEquiv data wf selection childSelection)
    (β := fun newly : NewlyAffectedClass data wf selection false childSelection =>
      OriginalBond (canonicalOriginalSegment wf.linePathWellFormed newly.val.val) → PhasePoint d)
    phases c
  exact congrFun index bond

/-- Inverse readback supplies every retained original bond directly from
its actual new child coordinate; no dependent cast is left to consumers. -/
theorem retainedFamilyPhases_symm_apply (d : ℕ)
    (phases : ChildFamilyPhases data wf selection false childSelection d)
    (c : FixedRootClass data wf selection second)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val.val)) :
    (retainedFamilyPhases data wf selection childSelection d).symm phases c bond =
      phases (classEquiv data wf selection false childSelection
        (fixedRootClassEquiv data wf selection childSelection c))
      (originalBondChildEquiv data wf selection false childSelection
        (fixedRootClassEquiv data wf selection childSelection c) bond) := by
  have readback := retainedFamilyPhases_apply data wf selection childSelection d
    ((retainedFamilyPhases data wf selection childSelection d).symm phases) c bond
  rw [(retainedFamilyPhases data wf selection childSelection d).apply_symm_apply] at readback
  exact readback.symm

/-- Genuine retained-source transport to the independently defined actual
child family; no additional root, mass factor or source-law premise. -/
theorem measurePreserving_retainedFamilyPhases (d : ℕ) :
    MeasurePreserving (retainedFamilyPhases data wf selection childSelection d)
      (retainedChains data wf selection second d)
      (childFamilyMeasure data wf selection false childSelection d) :=
  (measurePreserving_familyPhases data wf selection false childSelection d).comp
    (measurePreserving_retainedOriginalFamilyPhases data wf selection childSelection d)

/-- Exact measure identity, not a conclusion inferred from common support. -/
theorem map_retainedChains_retainedFamilyPhases (d : ℕ) :
    (retainedChains data wf selection second d).map
      (retainedFamilyPhases data wf selection childSelection d) =
      childFamilyMeasure data wf selection false childSelection d :=
  (measurePreserving_retainedFamilyPhases data wf selection childSelection d).map_eq

/-- SAME arbitrary correlated nonnegative test, including infinite lower
integrals. This changes coordinates within the retained block only. -/
theorem lintegral_retainedChains_retainedFamilyPhases (d : ℕ)
    (Q : ChildFamilyPhases data wf selection false childSelection d → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ retained, Q (retainedFamilyPhases data wf selection childSelection d retained)
      ∂retainedChains data wf selection second d) =
      ∫⁻ child, Q child ∂childFamilyMeasure data wf selection false childSelection d := by
  rw [← map_retainedChains_retainedFamilyPhases data wf selection childSelection d]
  exact (lintegral_map hQ
    (retainedFamilyPhases data wf selection childSelection d).measurable).symm

end

end Boltzmann.Molecule.ActualFixedChildRetainedFamily
