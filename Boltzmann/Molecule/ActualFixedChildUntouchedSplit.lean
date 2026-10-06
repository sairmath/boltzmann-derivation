module

public import Boltzmann.Molecule.ActualFixedChildSourceReadback

/-!
# Actual second-cut splitting of first-fixed union untouched stars

Only the native untouched factor is split. Actual child STAR allocation
decides the two subtypes, including isolated empty ends. Parent copy fibers
and the actual new-chain family are unchanged. All tests remain correlated;
no probability normalization, fresh root or positive dimension is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildUntouchedSplit

open Classical MeasureTheory ActualCutStarVectorSplit
open ActualBothChildClassAllocation ActualTwoSidedUnionBlockSource
open ActualFixedChildSourceInsertion ActualFixedChildSourceReadback
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom)

local notation "Child" => generalCutOutputData data wf selection false
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection false
local notation "second" => originalChildSelection data wf selection false childSelection
local notation "UX" => FixedUntouched data wf selection second

/-- The literal first-fixed STAR with the SAME untouched original label. -/
def firstFixedStar (edge : UX) : Definition73StarEdge (MoleculeData.incidence Child) :=
  fixedIndexOutputEquiv data wf selection childSelection ⟨Sum.inl edge.val, by
    change OriginalStarSide data wf selection edge.val.val = false
    have absent := edge.property
    cases value : OriginalStarSide data wf selection edge.val.val <;> simp_all⟩

def childSide (edge : UX) : Bool :=
  OriginalStarSide Child ChildWF childSelection (firstFixedStar data wf selection childSelection edge)

abbrev SecondFree := {edge : UX // childSide data wf selection childSelection edge = true}
abbrev SecondFixed := {edge : UX // ¬ childSide data wf selection childSelection edge = true}

local notation "XF" => SecondFree data wf selection childSelection
local notation "XX" => SecondFixed data wf selection childSelection

theorem secondFixed_side (edge : XX) : childSide data wf selection childSelection edge.val = false := by
  have absent := edge.property
  cases value : childSide data wf selection childSelection edge.val <;> simp_all

variable (d : ℕ)

/-- Existing actual reader evaluates an untouched STAR at its own phase. -/
theorem firstFixedStar_phase (inner : InsertedFixedBlock data wf selection childSelection d)
    (edge : UX) : fixedStarReader data wf selection childSelection d inner
      (firstFixedStar data wf selection childSelection edge) = inner.1 edge := by
  unfold firstFixedStar
  rw [fixedStarReader_index]
  rfl

def childUntouchedSplit : (UX → PhasePoint d) ≃ᵐ ((XF → PhasePoint d) × (XX → PhasePoint d)) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UX => PhasePoint d)
    (fun edge => childSide data wf selection childSelection edge = true)

theorem childUntouchedSplit_apply (phases : UX → PhasePoint d) :
    childUntouchedSplit data wf selection childSelection d phases =
      ((fun edge => phases edge.val), fun edge => phases edge.val) := rfl

theorem childUntouchedJoin_free (pair : (XF → PhasePoint d) × (XX → PhasePoint d)) (edge : XF) :
    (childUntouchedSplit data wf selection childSelection d).symm pair edge.val = pair.1 edge :=
  congrFun (congrArg Prod.fst
    ((childUntouchedSplit data wf selection childSelection d).apply_symm_apply pair)) edge

theorem childUntouchedJoin_fixed (pair : (XF → PhasePoint d) × (XX → PhasePoint d)) (edge : XX) :
    (childUntouchedSplit data wf selection childSelection d).symm pair edge.val = pair.2 edge :=
  congrFun (congrArg Prod.snd
    ((childUntouchedSplit data wf selection childSelection d).apply_symm_apply pair)) edge

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance secondFixedVolume_sigmaFinite : SigmaFinite (volume : Measure (XX → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Both factors are their independently native Pi volumes. -/
theorem measurePreserving_childUntouchedSplit :
    MeasurePreserving (childUntouchedSplit data wf selection childSelection d)
      (volume : Measure (UX → PhasePoint d))
      ((volume : Measure (XF → PhasePoint d)).prod (volume : Measure (XX → PhasePoint d))) := by
  simpa only [childUntouchedSplit, Measure.volume_eq_prod] using
    volume_preserving_piEquivPiSubtypeProd (fun _ : UX => PhasePoint d)
      (fun edge => childSide data wf selection childSelection edge = true)

/-- SAME original test, including infinite values, in actual child order. -/
theorem lintegral_childUntouchedJoin (Q : (UX → PhasePoint d) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ original, Q original) = ∫⁻ free : XF → PhasePoint d, ∫⁻ fixed : XX → PhasePoint d,
      Q ((childUntouchedSplit data wf selection childSelection d).symm (free, fixed)) := by
  have hm := hQ.comp (childUntouchedSplit data wf selection childSelection d).symm.measurable
  have transport := (measurePreserving_childUntouchedSplit data wf selection childSelection d).lintegral_comp hm
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at transport
  exact transport.trans (lintegral_prod _ hm.aemeasurable)

/-- Signed native product identity holds without an added slice-L1 premise. -/
theorem integral_childUntouchedJoin (Q : (UX → PhasePoint d) → ℝ) :
    (∫ original, Q original) = ∫ pair, Q ((childUntouchedSplit data wf selection childSelection d).symm pair)
      ∂((volume : Measure (XF → PhasePoint d)).prod (volume : Measure (XX → PhasePoint d))) := by
  have transport := (measurePreserving_childUntouchedSplit data wf selection childSelection d).integral_comp
    (childUntouchedSplit data wf selection childSelection d).measurableEmbedding
    (fun pair => Q ((childUntouchedSplit data wf selection childSelection d).symm pair))
  simpa only [MeasurableEquiv.symm_apply_apply] using transport

/-- Genuine whole-product integrability justifies the signed ordered integral. -/
theorem integral_childUntouchedJoin_ordered (Q : (UX → PhasePoint d) → ℝ) (hQ : Integrable Q) :
    (∫ original, Q original) = ∫ free : XF → PhasePoint d, ∫ fixed : XX → PhasePoint d,
      Q ((childUntouchedSplit data wf selection childSelection d).symm (free, fixed)) := by
  have hL1 : Integrable (fun pair => Q ((childUntouchedSplit data wf selection childSelection d).symm pair))
      ((volume : Measure (XF → PhasePoint d)).prod (volume : Measure (XX → PhasePoint d))) := by
    apply ((measurePreserving_childUntouchedSplit data wf selection childSelection d).integrable_comp_emb
      (childUntouchedSplit data wf selection childSelection d).measurableEmbedding).mp
    simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hQ
  exact (integral_childUntouchedJoin data wf selection childSelection d Q).trans (integral_prod _ hL1)

end

end Boltzmann.Molecule.ActualFixedChildUntouchedSplit
