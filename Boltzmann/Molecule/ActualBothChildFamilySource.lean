module

public import Boltzmann.Molecule.ActualBothChildClassFamily

/-!
# The finite newly affected family is the actual child chain family

For either actual parent output, each original newly affected class carries
its independently defined original residual-Dirac chain. The target carries
the finite product of the actual child's independently defined affected
original chains. The actual class equivalence and literal ALL-bond phase
equivalences identify these two measures, not just their diagonal supports.

The class-index change is a dependent measurable equivalence. Its product
measure law follows from the proved per-class chain transport and finite
product reindexing. Empty class families and dimension zero are retained;
no normalization by the mass of other (possibly infinite) factors occurs.
The lower-integral consumer keeps one arbitrary joint nonnegative test.
This is the finite newly affected family step, not a complete operator,
radial/contact law or whole cut-tree source/limit theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildFamilySource

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorMeasure
open MoleculeData.GeneralCutComponents
open ActualBothChildClassAllocation ActualBothChildNewClass
open ActualBothChildNewSource ActualBothChildClassFamily OriginalUnionClassMeasure
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection side)).Atom)

/-- ALL original bond phases of every genuinely newly affected original class. -/
abbrev OriginalFamilyPhases (d : ℕ) :=
  ∀ c : NewlyAffectedClass data wf selection side childSelection,
    OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val.val) → PhasePoint d

/-- ALL bond phases on the actual child's corresponding canonical classes. -/
abbrev ChildFamilyPhases (d : ℕ) :=
  ∀ c : ChildClassFamily data wf selection side childSelection,
    OriginalBond (canonicalOriginalSegment
      (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
      c.val.val) → PhasePoint d

/-- Independent finite product of the genuine ORIGINAL chains, before transport. -/
def originalFamilyMeasure (d : ℕ) :
    Measure (OriginalFamilyPhases data wf selection side childSelection d) := by
  classical
  exact Measure.pi (fun c : NewlyAffectedClass data wf selection side childSelection =>
    chainMeasure wf.linePathWellFormed selection
      (originalChildSelection data wf selection side childSelection)
      wf.parentAcyclic d c.val)

/-- Independent finite product of the ACTUAL child's original chains.
It is not defined as the pushforward of the preceding measure. -/
def childFamilyMeasure (d : ℕ) :
    Measure (ChildFamilyPhases data wf selection side childSelection d) := by
  classical
  exact Measure.pi (fun c : ChildClassFamily data wf selection side childSelection =>
    affectedOriginalVectorChainMeasure
      (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
      (generalCutOutputData_wellFormed data wf selection side).parentAcyclic
      childSelection d c.val)

/-- Simultaneous literal bond reindexing followed by the actual class-index change. -/
def familyPhases (d : ℕ) :
    OriginalFamilyPhases data wf selection side childSelection d ≃ᵐ
      ChildFamilyPhases data wf selection side childSelection d :=
  (MeasurableEquiv.piCongrRight
    (fun c : NewlyAffectedClass data wf selection side childSelection =>
      childBondPhases data wf selection side childSelection d c)).trans
    (MeasurableEquiv.piCongrLeft
      (fun c : ChildClassFamily data wf selection side childSelection =>
        OriginalBond (canonicalOriginalSegment
          (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
          c.val.val) → PhasePoint d)
      (classEquiv data wf selection side childSelection))

/-- The complete dependent family-coordinate reader is jointly measurable. -/
theorem measurable_familyPhases (d : ℕ) :
    Measurable (familyPhases data wf selection side childSelection d) :=
  (familyPhases data wf selection side childSelection d).measurable

/-- Every actual child bond reads precisely its original phase in its original class. -/
theorem familyPhases_apply (d : ℕ)
    (phases : OriginalFamilyPhases data wf selection side childSelection d)
    (c : NewlyAffectedClass data wf selection side childSelection)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val.val)) :
    familyPhases data wf selection side childSelection d phases
      (classEquiv data wf selection side childSelection c)
      (originalBondChildEquiv data wf selection side childSelection c bond) = phases c bond := by
  have index := MeasurableEquiv.piCongrLeft_apply_apply
    (classEquiv data wf selection side childSelection)
    (β := fun child : ChildClassFamily data wf selection side childSelection =>
      OriginalBond (canonicalOriginalSegment
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        child.val.val) → PhasePoint d)
    (fun c => childBondPhases data wf selection side childSelection d c (phases c)) c
  have read := congrFun index
    (originalBondChildEquiv data wf selection side childSelection c bond)
  exact read.trans (childBondPhases_apply data wf selection side childSelection d c
    (phases c) bond)

/-- Genuine finite product transport; no other factor's total mass is divided out. -/
theorem measurePreserving_familyPhases (d : ℕ) :
    MeasurePreserving (familyPhases data wf selection side childSelection d)
      (originalFamilyMeasure data wf selection side childSelection d)
      (childFamilyMeasure data wf selection side childSelection d) := by
  classical
  have pointwise : ∀ c : NewlyAffectedClass data wf selection side childSelection,
      MeasurePreserving (childBondPhases data wf selection side childSelection d c)
        (chainMeasure wf.linePathWellFormed selection
          (originalChildSelection data wf selection side childSelection)
          wf.parentAcyclic d c.val)
        (affectedOriginalVectorChainMeasure
          (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
          (generalCutOutputData_wellFormed data wf selection side).parentAcyclic
          childSelection d (classEquiv data wf selection side childSelection c).val) := by
    intro c
    exact ⟨(childBondPhases data wf selection side childSelection d c).measurable,
      map_originalUnionChain_childBondPhases data wf selection side childSelection d c⟩
  have product := measurePreserving_pi
    (fun c : NewlyAffectedClass data wf selection side childSelection =>
      chainMeasure wf.linePathWellFormed selection
        (originalChildSelection data wf selection side childSelection)
        wf.parentAcyclic d c.val)
    (fun c : NewlyAffectedClass data wf selection side childSelection =>
      affectedOriginalVectorChainMeasure
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        (generalCutOutputData_wellFormed data wf selection side).parentAcyclic
        childSelection d (classEquiv data wf selection side childSelection c).val)
    pointwise
  have reindex := measurePreserving_piCongrLeft
    (α := fun c : ChildClassFamily data wf selection side childSelection =>
      OriginalBond (canonicalOriginalSegment
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        c.val.val) → PhasePoint d)
    (fun c : ChildClassFamily data wf selection side childSelection =>
      affectedOriginalVectorChainMeasure
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        (generalCutOutputData_wellFormed data wf selection side).parentAcyclic
        childSelection d c.val)
    (classEquiv data wf selection side childSelection)
  exact reindex.comp product

/-- The independently defined finite ACTUAL child measure is the exact image. -/
theorem map_originalFamilyMeasure_familyPhases (d : ℕ) :
    (originalFamilyMeasure data wf selection side childSelection d).map
        (familyPhases data wf selection side childSelection d) =
      childFamilyMeasure data wf selection side childSelection d :=
  (measurePreserving_familyPhases data wf selection side childSelection d).map_eq

/-- SAME arbitrary correlated nonnegative test, including infinite lower integrals. -/
theorem lintegral_originalFamilyMeasure_familyPhases (d : ℕ)
    (Q : ChildFamilyPhases data wf selection side childSelection d → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ original, Q (familyPhases data wf selection side childSelection d original)
      ∂originalFamilyMeasure data wf selection side childSelection d) =
      ∫⁻ child, Q child ∂childFamilyMeasure data wf selection side childSelection d := by
  rw [← map_originalFamilyMeasure_familyPhases data wf selection side childSelection d]
  exact (lintegral_map hQ
    (familyPhases data wf selection side childSelection d).measurable).symm

end

end Boltzmann.Molecule.ActualBothChildFamilySource
