module

public import Boltzmann.HardSphere.ExactAssociatedTransportFiniteEnvelope
public import Boltzmann.Molecule.PhysicalCollisionWordInverseIntegral

/-!
# An explicit integrable finite envelope for exact associated transport

Locked source: arXiv:2408.07818v3, Appendix A, printed pages 186--188.
Each indexed contribution uses the SAME original physical collision-word
branch, actual line labeling, initial/query clocks, exact target and
partial inverse. Its integral is the input absolute integral over the
literal physical source. Summing the genuinely finite index gives an
integrable envelope and a coarse cardinality-times-input bound.

The finite envelope intentionally overcounts overlaps between branches.
This cardinality estimate is not the paper's quantitative main estimate
and does not have the paper's sharp constant one. In particular, an
integrable majorant does NOT establish measurability of the dominated
selected associated transport. No selected-flow partition, support
measurability, governing compatibility or raw PAPER L1 law is concluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

private theorem integrable_physicalEnvelopeTerm
    {d : ℕ} (hd : 0 < d) {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (hf : Integrable f) (index : Definition73AssociatedTransportEnvelopeIndex data) :
    Integrable ((definition73AssociatedTransportEnvelopeBranch he tau index).target.indicator
      (fun output => |f ((definition73AssociatedTransportEnvelopeBranch he tau index).symm output)|)) := by
  exact (integrable_definition73PhysicalCollisionWordBranch_inverseIndicator_iff hd he index.1
    (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    ((associatedTransportTime data tau.1 : ℝ) +
      ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    index.2.1 (fun initial => |f initial|)).mpr hf.abs.integrableOn

private theorem integral_physicalEnvelopeTerm_le
    {d : ℕ} (hd : 0 < d) {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (hf : Integrable f) (index : Definition73AssociatedTransportEnvelopeIndex data) :
    (∫ output, (definition73AssociatedTransportEnvelopeBranch he tau index).target.indicator
      (fun final => |f ((definition73AssociatedTransportEnvelopeBranch he tau index).symm final)|)
        output) ≤ ∫ initial, |f initial| := by
  have identity := integral_definition73PhysicalCollisionWordBranch_inverseIndicator
    hd he index.1 (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    ((associatedTransportTime data tau.1 : ℝ) +
      ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    index.2.1 (fun initial => |f initial|)
  exact identity.trans_le
    (setIntegral_le_integral hf.abs (Filter.Eventually.of_forall fun initial => abs_nonneg (f initial)))

/-- Measurable input gives a measurable explicit finite physical envelope.
This concerns the envelope, not any dominated selected trajectory operator. -/
theorem measurable_definition73ExactAssociatedTransportFiniteEnvelope
    {d : ℕ} {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (hf : Measurable f) :
    Measurable (definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f) := by
  letI := finite_definition73AssociatedTransportEnvelopeIndex data
  letI := Fintype.ofFinite (Definition73AssociatedTransportEnvelopeIndex data)
  unfold definition73ExactAssociatedTransportFiniteEnvelope
  simp_rw [tsum_fintype]
  apply Finset.measurable_sum
  intro index _
  have measurableData := definition73PhysicalCollisionWordBranch_measurableData
    (d := d) he index.1 (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))
    ((associatedTransportTime data tau.1 : ℝ) +
      ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)) index.2.1
  exact (hf.abs.comp measurableData.2.1).indicator measurableData.2.2.2

/-- Every integrable physical input has an integrable finite envelope.
All branch integrability and finiteness facts are derived. -/
theorem integrable_definition73ExactAssociatedTransportFiniteEnvelope
    {d : ℕ} (hd : 0 < d) {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (hf : Integrable f) :
    Integrable (definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f) := by
  letI := finite_definition73AssociatedTransportEnvelopeIndex data
  letI := Fintype.ofFinite (Definition73AssociatedTransportEnvelopeIndex data)
  unfold definition73ExactAssociatedTransportFiniteEnvelope
  simp_rw [tsum_fintype]
  exact integrable_finsetSum Finset.univ
    (fun index _ => integrable_physicalEnvelopeTerm hd he tau f hf index)

/-- A coarse explicit integral bound by the actual finite index cardinality.
It permits repeated coverage and is neither a disjoint partition identity
nor the paper's sharp or quantitative transport estimate. -/
theorem integral_definition73ExactAssociatedTransportFiniteEnvelope_le
    {d : ℕ} (hd : 0 < d) {data : MoleculeData} {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (f : Configuration d data.incidence.lineCount → ℝ)
    (hf : Integrable f) :
    (∫ output, definition73ExactAssociatedTransportFiniteEnvelope (data := data) he tau f output) ≤
      (Nat.card (Definition73AssociatedTransportEnvelopeIndex data) : ℝ) *
        ∫ initial, |f initial| := by
  letI := finite_definition73AssociatedTransportEnvelopeIndex data
  letI := Fintype.ofFinite (Definition73AssociatedTransportEnvelopeIndex data)
  unfold definition73ExactAssociatedTransportFiniteEnvelope
  simp_rw [tsum_fintype]
  rw [integral_finsetSum Finset.univ
    (fun index _ => integrable_physicalEnvelopeTerm hd he tau f hf index)]
  calc
    _ ≤ ∑ _index : Definition73AssociatedTransportEnvelopeIndex data,
        ∫ initial, |f initial| :=
      Finset.sum_le_sum (fun index _ => integral_physicalEnvelopeTerm_le hd he tau f hf index)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

end

end Boltzmann.Molecule
