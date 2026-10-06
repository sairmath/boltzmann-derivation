module

public import Boltzmann.Molecule.ActualUnionFirstOutputReadback

/-!
# Native untouched volume under the two actual cuts

The union untouched carrier is partitioned by the actual first output and
then by the actual child output, preserving isolated empty ends. The
second-free / second-fixed / first-fixed order is the paper's operator
order. Every factor is independently native volume, not a pushforward
definition or a probability normalization of a nonempty phase space.
This is the untouched factor of the full nested union-source law; the
genuine class chains and dependent copy fibers are handled separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedUntouchedVolume

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation
open ActualUnionFirstSourceSplit ActualUnionFirstOutputReadback
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)

local notation "FreeData" => generalCutOutputData data wf first true
local notation "FreeWF" => generalCutOutputData_wellFormed data wf first true
local notation "UF" => FreeUntouched data wf first child
local notation "UX" => FixedUntouched data wf first child

/-- The child's actual side, evaluated on the same original untouched
coordinate through the proved first-output star equivalence. -/
def childSide (edge : UF) : Bool :=
  OriginalStarSide FreeData FreeWF child
    (freeIndexOutputEquiv data wf first child (Sum.inl edge))

abbrev SecondFree := {edge : UF // childSide data wf first child edge = true}
abbrev SecondFixed := {edge : UF // ¬ childSide data wf first child edge = true}

local notation "FF" => SecondFree data wf first child
local notation "FX" => SecondFixed data wf first child

theorem secondFixed_side (edge : FX) : childSide data wf first child edge.val = false := by
  have absent := edge.property
  cases value : childSide data wf first child edge.val <;> simp_all

def secondFreeOutput (edge : FF) : Definition73StarEdge
    (MoleculeData.incidence (generalCutOutputData FreeData FreeWF child true)) :=
  (outputStarOriginalSubtypeEquiv FreeData FreeWF child true).symm
    ⟨freeIndexOutputEquiv data wf first child (Sum.inl edge.val), edge.property⟩

def secondFixedOutput (edge : FX) : Definition73StarEdge
    (MoleculeData.incidence (generalCutOutputData FreeData FreeWF child false)) :=
  (outputStarOriginalSubtypeEquiv FreeData FreeWF child false).symm
    ⟨freeIndexOutputEquiv data wf first child (Sum.inl edge.val),
      secondFixed_side data wf first child edge⟩

private theorem secondFreeOutput_parent (edge : FF) :
    outputOriginalStar FreeData FreeWF child true (secondFreeOutput data wf first child edge) =
      freeIndexOutputEquiv data wf first child (Sum.inl edge.val) :=
  congrArg Subtype.val
    ((outputStarOriginalSubtypeEquiv FreeData FreeWF child true).apply_symm_apply _)

private theorem secondFixedOutput_parent (edge : FX) :
    outputOriginalStar FreeData FreeWF child false (secondFixedOutput data wf first child edge) =
      freeIndexOutputEquiv data wf first child (Sum.inl edge.val) :=
  congrArg Subtype.val
    ((outputStarOriginalSubtypeEquiv FreeData FreeWF child false).apply_symm_apply _)

variable (d : ℕ)

/-- Actual second-free phase readback, before any chain or source AE
restriction. No other phase block enters this untouched coordinate. -/
theorem secondFree_phase (free : FreeBlock data wf first child d) (edge : FF) :
    (generalCutOutputPhaseMeasurableEquiv FreeData FreeWF child d
      (freeStarReader data wf first child d free)).1
        (secondFreeOutput data wf first child edge) = free.1 edge.val := by
  have readback := generalCutOutputRealAssociatedMeasurableEquiv_free_phase
    FreeData FreeWF child d (freeStarReader data wf first child d free, fun _ => 0)
    (secondFreeOutput data wf first child edge)
  refine readback.trans ?_
  change freeStarReader data wf first child d free
    (outputOriginalStar FreeData FreeWF child true
      (secondFreeOutput data wf first child edge)) = free.1 edge.val
  rw [secondFreeOutput_parent]
  exact freeStarReader_index data wf first child d free (Sum.inl edge.val)

/-- Actual second-fixed STAR phase readback retains the original untouched
variable. Newly fixed endpoints are separate, correctly dependent data. -/
theorem secondFixed_phase (free : FreeBlock data wf first child d) (edge : FX) :
    (generalCutOutputPhaseMeasurableEquiv FreeData FreeWF child d
      (freeStarReader data wf first child d free)).2
        (secondFixedOutput data wf first child edge) = free.1 edge.val := by
  have readback := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase
    FreeData FreeWF child d (freeStarReader data wf first child d free, fun _ => 0)
    (secondFixedOutput data wf first child edge)
  refine readback.trans ?_
  change freeStarReader data wf first child d free
    (outputOriginalStar FreeData FreeWF child false
      (secondFixedOutput data wf first child edge)) = free.1 edge.val
  rw [secondFixedOutput_parent]
  exact freeStarReader_index data wf first child d free (Sum.inl edge.val)

def childUntouchedSplit : (UF → PhasePoint d) ≃ᵐ
    ((FF → PhasePoint d) × (FX → PhasePoint d)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UF => PhasePoint d)
    (fun edge => childSide data wf first child edge = true)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance secondFixedVolume_sigmaFinite :
    SigmaFinite (volume : Measure (FX → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

theorem measurePreserving_childUntouchedSplit :
    MeasurePreserving (childUntouchedSplit data wf first child d)
      (volume : Measure (UF → PhasePoint d))
      ((volume : Measure (FF → PhasePoint d)).prod (volume : Measure (FX → PhasePoint d))) := by
  simpa only [childUntouchedSplit, Measure.volume_eq_prod] using
    volume_preserving_piEquivPiSubtypeProd (fun _ : UF => PhasePoint d)
      (fun edge => childSide data wf first child edge = true)

local notation "U" => OriginalUnionStarSource.UnionUntouchedStar wf.linePathWellFormed first
  (originalChildSelection data wf first child)

/-- The exact three-way native chart; every union untouched star appears
once, including any isolated empty edge. -/
def nestedUntouchedSplit : (U → PhasePoint d) ≃ᵐ
    ((FF → PhasePoint d) × (FX → PhasePoint d) × (UX → PhasePoint d)) :=
  (untouchedSplit data wf first child d).trans
    ((MeasurableEquiv.prodCongr (childUntouchedSplit data wf first child d)
      (MeasurableEquiv.refl _)).trans MeasurableEquiv.prodAssoc)

theorem nestedUntouchedSplit_apply (original : U → PhasePoint d) :
    nestedUntouchedSplit data wf first child d original =
      ((fun edge => original edge.val.val),
        (fun edge => original edge.val.val), fun edge => original edge.val) := rfl

theorem measurePreserving_nestedUntouchedSplit :
    MeasurePreserving (nestedUntouchedSplit data wf first child d)
      (volume : Measure (U → PhasePoint d))
      ((volume : Measure (FF → PhasePoint d)).prod
        ((volume : Measure (FX → PhasePoint d)).prod (volume : Measure (UX → PhasePoint d)))) := by
  exact (measurePreserving_prodAssoc volume volume volume).comp
    (((measurePreserving_childUntouchedSplit data wf first child d).prod
      (MeasurePreserving.id (volume : Measure (UX → PhasePoint d)))).comp
        (measurePreserving_untouchedSplit data wf first child d))

/-- SAME arbitrary joint test and the original ordered three native
integrals, with no integrability or total-mass-one premise. -/
theorem lintegral_nestedUntouchedSplit
    {Q : (FF → PhasePoint d) × (FX → PhasePoint d) × (UX → PhasePoint d) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (nestedUntouchedSplit data wf first child d original)
        ∂(volume : Measure (U → PhasePoint d)) =
      ∫⁻ free : FF → PhasePoint d, ∫⁻ middle : FX → PhasePoint d,
        ∫⁻ fixed : UX → PhasePoint d, Q (free, middle, fixed) := by
  letI : SigmaFinite (volume : Measure (UX → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  refine ((measurePreserving_nestedUntouchedSplit data wf first child d).lintegral_comp hQ).trans
    ((lintegral_prod Q hQ.aemeasurable).trans ?_)
  apply lintegral_congr
  intro free
  exact lintegral_prod (fun rest => Q (free, rest)) (hQ.comp measurable_prodMk_left).aemeasurable

end

end Boltzmann.Molecule.ActualNestedUntouchedVolume
