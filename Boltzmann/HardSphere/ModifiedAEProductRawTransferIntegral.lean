module

public import Boltzmann.HardSphere.ModifiedAEConditionalWordPartition
public import Boltzmann.Molecule.RawFiberPartitionProductTransferIntegral
public import Boltzmann.Molecule.BareModifiedFiniteHistoryNullImage

/-!
# Actual finite-history transfer with complementary coordinates

The existing physical word partition and discarded-image theorem supply
all branch data. The product lift retains arbitrary joint signed densities.
Actual-map measurability and finite histories remain explicit at this generic
interface; the actual truncated-flow consumer discharges them separately.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization
open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

/-- The actual physical branch partition gives the full signed and absolute
raw transfer laws with a frozen complement. -/
theorem rawFiber_product_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite)
    (mapMeasurable : AEMeasurable (realization.flowMap query) volume)
    (f : Configuration d M.lineCount × R → ℝ) (hf : Integrable f) :
    let update := fun initial : Configuration d M.lineCount × R =>
      (realization.flowMap query initial.1, initial.2)
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // update initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // update initial = output}, f initial.1) ∧
      (∫ output, ∑' initial : {initial // update initial = output}, f initial.1) =
        ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // update initial = output}, |f initial.1|) ∧
      (∫ output, ∑' initial : {initial // update initial = output}, |f initial.1|) =
        ∫ initial, |f initial| := by
  letI : SigmaFinite (volume : Measure (Configuration d M.lineCount)) := Measure.pi.sigmaFinite _
  let labels : NormalizedLineLabeling M := Identity.equivFin
  obtain ⟨good, gates, _goodMeasurable, goodFull, _goodSubset, _gatesMeasurable,
      disjoint, union, properties⟩ :=
    realization.exists_measurable_wordPartition_of_aemeasurable_of_finiteCollisions
      hd he query labels finiteHistory mapMeasurable
  let branches := fun index =>
    (definition73PhysicalCollisionWordBranch (d := d) he labels 0 (query : ℝ)
      (definition73CollisionWordNatEnumeration M index)).restr (gates index)
  apply rawFiber_product_transfer_integrable_and_integral_of_full_branchPartition
    volume volume volume (realization.flowMap query) good goodFull branches
    (fun index => ⟨(properties index).1, (properties index).2.1,
      (properties index).2.2.1, (properties index).2.2.2.1⟩)
    (fun index => (properties index).2.2.2.2.1)
    (fun index => (properties index).2.2.2.2.2.1)
    disjoint union (fun index => (properties index).2.2.2.2.2.2)
    (realization.volume_flowMap_image_eq_zero_of_finiteCollisions
      hd he query finiteHistory goodᶜ goodFull) f hf

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
