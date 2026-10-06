module

public import Boltzmann.Molecule.ActualSecondUnionAllocation

/-!
# Actual second-cut root partition of the enhanced union free source


Every original union class carries exactly one native phase-volume root
in the independently constructed enhanced first-free chain product.
The ACTUAL second-free subset decides whether that root belongs to the
outer FF block or the inner FX block. When that subset is empty, the root
stays in FX; no nonexistent FF anchor, extra root or probability volume
is introduced. Newly affected classes have a proved actual FF anchor,
so a class with its root in FX is necessarily first-affected.

The root partition is an exact measurable equivalence preserving native
volume. The original enhanced free-chain source is then evaluated against
the SAME arbitrary jointly measurable test in two ordered native root
blocks. Both blocks include their empty-index native volumes.

This is the bounded class-family ROOT disintegration needed for the
second actual split. It does not yet identify independent FF selected-
chain and dependent FX copy products on their full bond carriers; those
carrier fibers, the untouched star blocks, signed integrals and radial /
printed-flux composition remain separate. No RHS measure is defined as
a pushforward of the source, and no source law is an input hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSecondUnionChainProduct

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open OriginalUnionClassMeasure ActualNestedUnionClassAllocation
open ActualUnionFirstSourceSplit ActualSecondUnionAllocation
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence
    (generalCutOutputData data wf first true)).Atom)

/-- The unchanged duplicate-free ORIGINAL union class carrier. -/
abbrev OriginalClass := UnionClass wf.linePathWellFormed first
  (originalChildSelection data wf first child)

/-- A root belongs to FF exactly when the ACTUAL second-free set is
nonempty, not when an independently supplied class predicate holds. -/
abbrev FreeRootClass :=
  {edgeClass : OriginalClass data wf first child //
    (secondFreeBonds data wf first child edgeClass).Nonempty}

/-- Empty-FF classes keep their ONE original root in the FX block. -/
abbrev FixedRootClass :=
  {edgeClass : OriginalClass data wf first child //
    ¬ (secondFreeBonds data wf first child edgeClass).Nonempty}

theorem secondFreeBonds_eq_empty (edgeClass : FixedRootClass data wf first child) :
    secondFreeBonds data wf first child (Subtype.val edgeClass) = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp edgeClass.property

/-- A newly affected original class never loses its actual second-free
root: its canonical child free anchor already proves nonemptiness. -/
def newlyAffectedFreeRootClass (edgeClass : NewlyAffectedClass data wf first child) :
    FreeRootClass data wf first child :=
  ⟨Subtype.val edgeClass,
    secondFreeBonds_newlyAffected_nonempty data wf first child edgeClass⟩

/-- Only old first-affected classes can have an empty actual FF carrier.
This is derived from actual geometry, not assumed at the root partition. -/
theorem fixedRootClass_firstAffected (edgeClass : FixedRootClass data wf first child) :
    OriginalClassAffected wf.linePathWellFormed first
      (Subtype.val (Subtype.val edgeClass)) := by
  by_contra notFirst
  let newly : NewlyAffectedClass data wf first child := ⟨Subtype.val edgeClass, notFirst⟩
  exact edgeClass.property (newlyAffectedFreeRootClass data wf first child newly).property

variable (d : ℕ)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Native root coordinates split without duplication or loss, including
the empty union and either empty root block. -/
def rootSplit : (OriginalClass data wf first child → PhasePoint d) ≃ᵐ
    ((FreeRootClass data wf first child → PhasePoint d) ×
      (FixedRootClass data wf first child → PhasePoint d)) :=
  MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : OriginalClass data wf first child => PhasePoint d)
    (fun edgeClass => (secondFreeBonds data wf first child edgeClass).Nonempty)

/-- This is native product volume on both sides, not a normalized or
source-pushforward definition of the second root measure. -/
theorem measurePreserving_rootSplit :
    MeasurePreserving (rootSplit data wf first child d)
      (volume : Measure (OriginalClass data wf first child → PhasePoint d))
      ((volume : Measure (FreeRootClass data wf first child → PhasePoint d)).prod
        (volume : Measure (FixedRootClass data wf first child → PhasePoint d))) :=
  volume_preserving_piEquivPiSubtypeProd
    (fun _ : OriginalClass data wf first child => PhasePoint d)
    (fun edgeClass => (secondFreeBonds data wf first child edgeClass).Nonempty)

/-- Recover exactly one original root from the two actual class blocks. -/
def rootJoin
    (pair : (FreeRootClass data wf first child → PhasePoint d) ×
      (FixedRootClass data wf first child → PhasePoint d)) :
    OriginalClass data wf first child → PhasePoint d :=
  (rootSplit data wf first child d).symm pair

theorem measurable_rootJoin : Measurable (rootJoin data wf first child d) :=
  (rootSplit data wf first child d).symm.measurable

theorem rootJoin_nonempty
    (pair : (FreeRootClass data wf first child → PhasePoint d) ×
      (FixedRootClass data wf first child → PhasePoint d))
    (edgeClass : FreeRootClass data wf first child) :
    rootJoin data wf first child d pair (Subtype.val edgeClass) = pair.1 edgeClass := by
  change (if h : (secondFreeBonds data wf first child (Subtype.val edgeClass)).Nonempty
    then pair.1 ⟨Subtype.val edgeClass, h⟩ else pair.2 ⟨Subtype.val edgeClass, h⟩) = _
  rw [dite_eq_left edgeClass.property]

theorem rootJoin_empty
    (pair : (FreeRootClass data wf first child → PhasePoint d) ×
      (FixedRootClass data wf first child → PhasePoint d))
    (edgeClass : FixedRootClass data wf first child) :
    rootJoin data wf first child d pair (Subtype.val edgeClass) = pair.2 edgeClass := by
  change (if h : (secondFreeBonds data wf first child (Subtype.val edgeClass)).Nonempty
    then pair.1 ⟨Subtype.val edgeClass, h⟩ else pair.2 ⟨Subtype.val edgeClass, h⟩) = _
  rw [dite_eq_right edgeClass.property]

private instance freeRootVolume_sigmaFinite :
    SigmaFinite (volume : Measure (FreeRootClass data wf first child → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance fixedRootVolume_sigmaFinite :
    SigmaFinite (volume : Measure (FixedRootClass data wf first child → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- SAME arbitrary measurable test, actual FF roots outer and empty-FF
roots inner. Infinite lower integrals and empty class blocks are retained. -/
theorem lintegral_rootJoin
    {Q : (OriginalClass data wf first child → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ roots, Q roots
      ∂(volume : Measure (OriginalClass data wf first child → PhasePoint d))) =
      ∫⁻ free, ∫⁻ fixed, Q (rootJoin data wf first child d (free, fixed))
        ∂(volume : Measure (FixedRootClass data wf first child → PhasePoint d))
        ∂(volume : Measure (FreeRootClass data wf first child → PhasePoint d)) := by
  have testMeasurable := hQ.comp (measurable_rootJoin data wf first child d)
  have source := (measurePreserving_rootSplit data wf first child d).lintegral_comp
    testMeasurable
  have normalized :
      (∫⁻ roots, Q roots
        ∂(volume : Measure (OriginalClass data wf first child → PhasePoint d))) =
        ∫⁻ pair, Q (rootJoin data wf first child d pair)
          ∂((volume : Measure (FreeRootClass data wf first child → PhasePoint d)).prod
            (volume : Measure (FixedRootClass data wf first child → PhasePoint d))) := by
    simpa only [Function.comp_apply, rootJoin, MeasurableEquiv.symm_apply_apply] using source
  exact normalized.trans (lintegral_prod _ testMeasurable.aemeasurable)

/-- The actual enhanced parent-free coordinates read their own original
class root; no original bond or coordinate label is replaced. -/
def parentFreeFromRoots (roots : OriginalClass data wf first child → PhasePoint d) :
    FreeClasses data wf first child d :=
  fun edgeClass _ => roots edgeClass

theorem measurable_parentFreeFromRoots :
    Measurable (parentFreeFromRoots data wf first child d) :=
  measurable_pi_iff.mpr fun edgeClass => measurable_pi_iff.mpr fun _ =>
    measurable_pi_apply edgeClass

/-- Genuine enhanced free-chain SOURCE identity. Its independently
constructed stable selected chains are normalized using C1891, then their
one original root per class is split by ACTUAL second-cut allocation.
No normalization, source law, alignment or finite-integral premise remains.
This endpoint is a root disintegration, not yet an FX copy-fiber theorem. -/
theorem lintegral_enhancedFreeChain_actualRootSplit
    {Q : FreeClasses data wf first child d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ source, Q source ∂freeChainProduct data wf first child d =
      ∫⁻ free, ∫⁻ fixed,
        Q (parentFreeFromRoots data wf first child d
          (rootJoin data wf first child d (free, fixed)))
        ∂(volume : Measure (FixedRootClass data wf first child → PhasePoint d))
        ∂(volume : Measure (FreeRootClass data wf first child → PhasePoint d)) := by
  rw [freeChainProduct_eq_root_map]
  have mapIntegral := lintegral_map
    (μ := (volume : Measure (OriginalClass data wf first child → PhasePoint d)))
    hQ (measurable_parentFreeFromRoots data wf first child d)
  exact mapIntegral.trans (lintegral_rootJoin data wf first child d
    (hQ.comp (measurable_parentFreeFromRoots data wf first child d)))

end

end Boltzmann.Molecule.ActualSecondUnionChainProduct
