module

public import Boltzmann.Molecule.Section14InputTwist
public import Boltzmann.Molecule.Definition73InputSignIsolation
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# The actual input normalization used in (14.2)

For a single physical layer with no initial links, the original (3.13)
input is exactly the product of the preceding approximation at the actual
normalized line coordinates. Reindexing by the original line/bottom-end
bijection and applying the paper's clock shear gives precisely (14.1),
including its strict time-domain indicator and its plus spatial shift.
This supplies the input part of the physical leading-term identification
needed by Proposition 6.1. It does not identify the prescribed-flow measure
with the retained integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped BigOperators NNReal

noncomputable section

private theorem layer_eq_lower {data : MoleculeData}
    (singleLayer : data.layers.bounds.ellLo = data.layers.bounds.ellHi)
    (layer : AtomLayer data.layers.bounds) :
    layer.val = data.layers.bounds.ellLo := by
  have lower := layer.lower_le
  have upper := layer.le_upper
  omega

/-- The empty original link carrier forces every admissible (3.9) factor
to equal one; no equality-case convention is chosen. -/
theorem section14_admissibleInitialLinks_eq_one
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence} {epsilon : ℝ}
    (noLinks : data.incidence.linkCount = 0)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (z : Configuration d data.incidence.lineCount) :
    initialLinks.value z = 1 := by
  obtain ⟨contribution, _, value⟩ := initialLinks.satisfies z
  have empty : data.incidence.linkFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa only [data.incidence.card_linkFinset] using noLinks
  simpa only [empty, Finset.prod_empty] using value

/-- Equation (3.13) on the literal single-layer molecule, before any
integration or change of bottom coordinates. -/
theorem section14_associatedInputQ_eq_line_product
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (singleLayer : data.layers.bounds.ellLo = data.layers.bounds.ellHi)
    (noLinks : data.incidence.linkCount = 0)
    (positive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (z : Configuration d data.incidence.lineCount) :
    associatedInputQ positive labels tau fA initialLinks z =
      ∏ line : data.incidence.Line,
        fA (((data.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.val) (z (labels line)) := by
  rw [associatedInputQ, section14_admissibleInitialLinks_eq_one noLinks initialLinks z,
    one_mul]
  apply Finset.prod_congr rfl
  intro line _
  simp only [associatedInputStartTime, associatedInputShiftedPhase,
    associatedInputSpatialShiftDuration, layer_eq_lower singleLayer,
    Nat.sub_self, Nat.cast_zero, zero_mul, NNReal.coe_zero, zero_smul, add_zero]
  rfl

/-- The exact (14.1) input is the original (3.13) input on the inverse
clock shear, reindexed through the genuine bottom/line/label equivalence.
The strict domain is retained on both sides. -/
theorem section14InputQ_eq_original_associatedInputQ
    {d : ℕ} {data : MoleculeData} (wellFormed : data.WellFormed) {epsilon : ℝ}
    (singleLayer : data.layers.bounds.ellLo = data.layers.bounds.ellHi)
    (noLinks : data.incidence.linkCount = 0)
    (positive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    data.section14InputQ tau
        (fA (((data.layers.bounds.ellLo - 1 : ℕ) : ℝ≥0) * tau.val)) state =
      if state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau then
        associatedInputQ positive labels tau fA initialLinks
          (definition73NormalizedBottomEndConfiguration wellFormed.lineEndWellFormed labels
            ((definition73AllEdgeClockOriginMeasurableEquiv
              (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ))).symm state).1)
      else 0 := by
  unfold MoleculeData.section14InputQ
  split_ifs
  · rw [section14_associatedInputQ_eq_line_product singleLayer noLinks]
    rw [← wellFormed.lineEndWellFormed.lineEquivBottomEnd.prod_comp]
    apply Finset.prod_congr rfl
    intro line _
    rw [definition73NormalizedBottomEndConfiguration_apply]
    rfl
  · rfl

/-- After subtracting the actual layer origin, the full strict domain has
the first-layer bounds and the same original parent order. -/
theorem section14_realTimeDomain_clockOrigin_iff
    (data : MoleculeData)
    (singleLayer : data.layers.bounds.ellLo = data.layers.bounds.ellHi)
    (tau : PositiveLayerWidth) (times : Definition73RealAtomTimes data.incidence) :
    times ∈ definition73RealAssociatedTimeDomain data.layers tau ↔
      (∀ atom, 0 < times atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ) ∧
        times atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ) < tau.val) ∧
      ∀ parent child, data.incidence.Parent parent child →
        times child - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ) <
          times parent - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.val : ℝ) := by
  rw [mem_definition73RealAssociatedTimeDomain_iff]
  apply and_congr
  · apply forall_congr'
    intro atom
    rw [layer_eq_lower singleLayer]
    constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> nlinarith
  · simp only [sub_lt_sub_iff_right]

end
end Boltzmann.Molecule
