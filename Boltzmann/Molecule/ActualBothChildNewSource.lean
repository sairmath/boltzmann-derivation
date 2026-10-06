module

public import Boltzmann.Molecule.ActualBothChildNewClass
public import Boltzmann.Molecule.Definition814ActualClassConditionalMeasure

/-!
# The genuine original chain is the actual child chain on either side

For either actual parent output, the canonical bond equivalence identifies the original
union chain with the child's independently defined original residual chain.
Both measures were defined by ordered residual-Dirac integration before
their one-root normalization was proved. The comparison uses those proved
normalizations and the literal bond equivalence, not support alone.

The resulting lower-integral identity uses the actual child's selected
free chain and translated fixed-copy kernel, including infinite values
and dimension zero. No class/anchor/source compatibility is a hypothesis.
In particular, a newly affected fixed-child class uses its retained original
chain, not an invented first-free anchor or an added native root.
This is the newly affected class step of the whole ordered union-source
disintegration, not yet the finite class-family/untouched volume product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildNewSource

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorMeasure
open MoleculeData.GeneralCutComponents
open ActualCutStarVectorSplit ActualClassConditionalMeasure
open ActualBothChildClassAllocation ActualBothChildNewClass OriginalUnionClassMeasure
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection side)).Atom)

/-- Exact phase reindexing by the constructed actual child canonical bond
equivalence; no fresh vector coordinate is introduced. -/
def childBondPhases (d : ℕ)
    (edgeClass : NewlyAffectedClass data wf selection side childSelection) :
    (OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val.val) →
      PhasePoint d) ≃ᵐ
    (OriginalBond (canonicalOriginalSegment
      (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
      (childClass data wf selection side childSelection edgeClass)) → PhasePoint d) :=
  MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
    (originalBondChildEquiv data wf selection side childSelection edgeClass)

/-- The actual bond coordinate retains exactly its original phase. -/
theorem childBondPhases_apply (d : ℕ)
    (edgeClass : NewlyAffectedClass data wf selection side childSelection)
    (phases : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val.val) →
      PhasePoint d)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val.val)) :
    childBondPhases data wf selection side childSelection d edgeClass phases
      (originalBondChildEquiv data wf selection side childSelection edgeClass bond) = phases bond :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (originalBondChildEquiv data wf selection side childSelection edgeClass)
    (β := fun _ => PhasePoint d) phases bond

/-- The independently constructed ORIGINAL union chain becomes the
independently constructed actual child chain, with normalization one. -/
theorem map_originalUnionChain_childBondPhases (d : ℕ)
    (edgeClass : NewlyAffectedClass data wf selection side childSelection) :
    (chainMeasure wf.linePathWellFormed selection
      (originalChildSelection data wf selection side childSelection) wf.parentAcyclic d
      edgeClass.val).map (childBondPhases data wf selection side childSelection d edgeClass) =
    affectedOriginalVectorChainMeasure
      (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
      (generalCutOutputData_wellFormed data wf selection side).parentAcyclic
      childSelection d (affectedChildClass data wf selection side childSelection edgeClass) := by
  have rootMeasurable : Measurable (fun root : PhasePoint d =>
      fun _ : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val.val) =>
        root) := measurable_pi_iff.mpr fun _ => measurable_id
  rw [chainMeasure_eq_root_map, affectedOriginalVectorChainMeasure_eq_diagonal,
    Measure.map_map (childBondPhases data wf selection side childSelection d edgeClass).measurable
      rootMeasurable]
  congr 1
  funext root
  change childBondPhases data wf selection side childSelection d edgeClass
    (fun _ => root) = (fun _ => root)
  funext bond
  obtain ⟨original, rfl⟩ :=
    (originalBondChildEquiv data wf selection side childSelection edgeClass).surjective bond
  exact childBondPhases_apply data wf selection side childSelection d edgeClass _ original

/-- The actual chosen child's free chain is outside its fixed-copy fiber.
The test is one arbitrary jointly measurable test, not a product test. -/
theorem lintegral_originalUnionChain_actualChildSplit (d : ℕ)
    (edgeClass : NewlyAffectedClass data wf selection side childSelection)
    {Q : FreePhase (generalCutOutputData data wf selection side)
        (generalCutOutputData_wellFormed data wf selection side) childSelection d
        (affectedChildClass data wf selection side childSelection edgeClass) ×
      FixedPhase (generalCutOutputData data wf selection side)
        (generalCutOutputData_wellFormed data wf selection side) childSelection d
        (affectedChildClass data wf selection side childSelection edgeClass) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (actualBondSplit (generalCutOutputData data wf selection side)
        (generalCutOutputData_wellFormed data wf selection side) childSelection d
        (affectedChildClass data wf selection side childSelection edgeClass)
        (childBondPhases data wf selection side childSelection d edgeClass original))
      ∂chainMeasure wf.linePathWellFormed selection
        (originalChildSelection data wf selection side childSelection) wf.parentAcyclic d
        edgeClass.val =
    ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂actualFixedCopyKernel (generalCutOutputData data wf selection side)
        (generalCutOutputData_wellFormed data wf selection side) childSelection d
        (affectedChildClass data wf selection side childSelection edgeClass) free
      ∂actualFreeChainMeasure (generalCutOutputData data wf selection side)
        (generalCutOutputData_wellFormed data wf selection side) childSelection d
        (affectedChildClass data wf selection side childSelection edgeClass) := by
  have measurableTest := hQ.comp
    (actualBondSplit (generalCutOutputData data wf selection side)
      (generalCutOutputData_wellFormed data wf selection side) childSelection d
      (affectedChildClass data wf selection side childSelection edgeClass)).measurable
  have transported := (lintegral_map
    (μ := chainMeasure wf.linePathWellFormed selection
      (originalChildSelection data wf selection side childSelection) wf.parentAcyclic d edgeClass.val)
    measurableTest (childBondPhases data wf selection side childSelection d edgeClass).measurable).symm
  have measureTransport := congrArg
    (fun μ : Measure (OriginalBond (canonicalOriginalSegment
        (generalCutOutputData_wellFormed data wf selection side).linePathWellFormed
        (childClass data wf selection side childSelection edgeClass)) → PhasePoint d) =>
      ∫⁻ phases, Q (actualBondSplit (generalCutOutputData data wf selection side)
        (generalCutOutputData_wellFormed data wf selection side) childSelection d
        (affectedChildClass data wf selection side childSelection edgeClass) phases) ∂μ)
    (map_originalUnionChain_childBondPhases data wf selection side childSelection d edgeClass)
  exact transported.trans (measureTransport.trans
    (lintegral_originalChain_actualSplit (generalCutOutputData data wf selection side)
    (generalCutOutputData_wellFormed data wf selection side) childSelection d
    (affectedChildClass data wf selection side childSelection edgeClass) hQ))

end

end Boltzmann.Molecule.ActualBothChildNewSource
