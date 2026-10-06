module

public import Boltzmann.HardSphere.ModifiedAEConditionalWordPartition
public import Boltzmann.Molecule.RawFiberPartitionLIntegral
public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage

/-!
# Nonnegative actual raw-transfer integration using the existing partition

Supply the proved finite-word partition and the existing forward null-image
law to the nonnegative fiber theorem. Only finite selected histories and
actual map AE measurability are required. No finite weight, integrability,
countable-fiber assumption or new Liouville argument is introduced.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization
open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

/-- The actual identity-fallback raw fiber preserves every AE-measurable
nonnegative extended input integral, including infinite values. -/
theorem rawFiber_aemeasurable_and_lintegral_of_aemeasurable_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (mapMeasurable : AEMeasurable (realization.flowMap query) volume)
    (weight : Configuration d M.lineCount → ℝ≥0∞) (measurable : AEMeasurable weight volume) :
    AEMeasurable (fun output =>
      ∑' initial : {initial // realization.flowMap query initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // realization.flowMap query initial = output}, weight initial.1) =
        ∫⁻ initial, weight initial := by
  let labels : NormalizedLineLabeling M := Identity.equivFin
  obtain ⟨good, gates, _goodMeasurable, goodFull, _goodSubset, _gatesMeasurable,
      disjoint, union, properties⟩ :=
    realization.exists_measurable_wordPartition_of_aemeasurable_of_finiteCollisions
      hd he query labels finiteHistory mapMeasurable
  let branches := fun index =>
    (definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ)
      (definition73CollisionWordNatEnumeration M index)).restr (gates index)
  exact rawFiber_aemeasurable_and_lintegral_of_full_branchPartition
    volume volume (realization.flowMap query) good goodFull branches
    (fun index => (properties index).2.2.1)
    (fun index => (properties index).2.2.2.1)
    (fun index => (properties index).2.2.2.2.2.1)
    disjoint union (fun index => (properties index).2.2.2.2.2.2)
    (realization.volume_flowMap_image_eq_zero_of_finiteCollisions
      hd he query finiteHistory goodᶜ goodFull) weight measurable

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
