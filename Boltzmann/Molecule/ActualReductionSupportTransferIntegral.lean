module

public import Boltzmann.Molecule.Definition73MeasurableFinalReader
public import Boltzmann.Molecule.PhysicalCollisionWordBranch
public import Boltzmann.Molecule.PhysicalOpenGapPriorityBranches
public import Boltzmann.Molecule.MeasurableAgreeingPriorityPartition
public import Boltzmann.Molecule.RawFiberPartitionTransferIntegral

/-!
# Actual final transport on an original labeled reduction support

On a supplied null-measurable support, the trajectory family has genuine
original associated reductions with the specified labels. Its original
final map, extended by the identity outside that support, is AE-measurable
by the proved final reader. Actual reductions supply genuine physical word
coverage and preserve nullity of discarded initial images. The measurable
agreeing partition therefore gives the exact raw-fiber integral laws.

No trajectory measurability, branch partition, finite-history certificate,
fiber summability or integral law is assumed. Both physical clocks, the
original molecule and the actual trajectory endpoint are retained. This
support-local construction does not assert global measurability of the
unrestricted family or a statement for every fixed final root.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Actual final transport with identity outside a genuine labeled support
has absolutely convergent raw fibers almost everywhere and both exact
integral laws. All analytic premises are derived from the reductions. -/
private theorem masked_rawFiber_transfer_integrable_and_integral
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (labels : NormalizedLineLabeling data.incidence)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth)
    (trajectories : Configuration d data.incidence.lineCount →
      RawTrajectory d data.incidence.lineCount)
    (initialized : ∀ initial, trajectories initial 0 = initial)
    (support : Set (Configuration d data.incidence.lineCount))
    (supportMeasurable : NullMeasurableSet support volume)
    (reduces : ∀ initial ∈ support,
      ∃ r : AssociatedTopologicalReduction data epsilon (trajectories initial) tau.1,
        r.lineParticleEquiv = labels)
    (f : Configuration d data.incidence.lineCount → ℝ) (hf : Integrable f) :
    let selected := fun initial => if initial ∈ support then
      trajectories initial (associatedTransportTime data tau.1) else initial
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // selected initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // selected initial = output}, f initial.1) ∧
      (∫ output, ∑' initial : {initial // selected initial = output}, f initial.1) =
        ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // selected initial = output}, |f initial.1|) ∧
      (∫ output, ∑' initial : {initial // selected initial = output}, |f initial.1|) =
        ∫ initial, |f initial| := by
  let horizon := associatedTransportTime data tau.1
  let selected := fun initial => if initial ∈ support then trajectories initial horizon else initial
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  have queryIn : horizon ∈ associatedReductionTimeWindow data tau.1 := ⟨bot_le, le_rfl⟩
  obtain ⟨reader, readerMeasurable, readerAE⟩ :=
    schedule.exists_measurable_ae_actualReduction_final_reader
      hpath presentations labels hd he tau
  have selectedMeasurable : AEMeasurable selected volume := by
    have measurableSum := (readerMeasurable.aemeasurable.indicator₀ supportMeasurable).add
      (measurable_id.aemeasurable.indicator₀ supportMeasurable.compl)
    apply measurableSum.congr
    filter_upwards [readerAE] with initial reads
    by_cases inside : initial ∈ support
    · obtain ⟨r, labelEq⟩ := reduces initial inside
      simpa [selected, inside] using reads (trajectories initial) r (initialized initial) labelEq
    · simp [selected, inside]
  let branches : ℕ → PartialEquiv (Configuration d data.incidence.lineCount)
      (Configuration d data.incidence.lineCount)
    | 0 => PartialEquiv.refl _
    | index + 1 => definition73PhysicalCollisionWordBranch he labels origin
        ((horizon : ℝ) + origin) (definition73CollisionWordNatEnumeration data.incidence index)
  have branchData (index : ℕ) : Measurable (branches index) ∧
      Measurable (branches index).symm ∧ MeasurableSet (branches index).source ∧
        MeasurableSet (branches index).target := by
    cases index with
    | zero => exact ⟨measurable_id, measurable_id, MeasurableSet.univ, MeasurableSet.univ⟩
    | succ index =>
      exact definition73PhysicalCollisionWordBranch_measurableData
        he labels origin ((horizon : ℝ) + origin) _
  have branchForward (index : ℕ) : MeasurePreserving (branches index)
      (volume.restrict (branches index).source) (volume.restrict (branches index).target) := by
    cases index with
    | zero => exact MeasurePreserving.id _
    | succ index =>
      exact measurePreserving_definition73PhysicalCollisionWordBranch_restrict
        hd he labels origin ((horizon : ℝ) + origin) _
  have covered : ∀ᵐ initial ∂volume, ∃ index : ℕ,
      initial ∈ (branches index).source ∧ branches index initial = selected initial := by
    apply Filter.Eventually.of_forall
    intro initial
    by_cases inside : initial ∈ support
    · obtain ⟨r, labelEq⟩ := reduces initial inside
      obtain ⟨word, _length, member, value⟩ := r.physicalQuery_boundedCollisionBranch horizon queryIn
      obtain ⟨index, rfl⟩ := definition73CollisionWordNatEnumeration_surjective data.incidence word
      refine ⟨index + 1, ?_, ?_⟩
      · simpa only [branches, initialized, labelEq,
          AssociatedTopologicalReduction.realClockOrigin, origin] using member
      · simpa only [branches, selected, ite_eq_left inside, initialized, labelEq,
          AssociatedTopologicalReduction.realClockOrigin, origin] using value.symm
    · exact ⟨0, Set.mem_univ _, by simp only [branches, selected, ite_eq_right inside]; rfl⟩
  obtain ⟨good, gates, _goodMeasurable, goodFull, _goodSubset, _gatesMeasurable,
      disjoint, union, properties⟩ :=
    exists_measurable_agreeing_priorityBranchPartition_of_aemeasurable
      volume volume selected selectedMeasurable Set.univ (by simp)
      branches branchData branchForward covered
  have discardedImageNull : volume (selected '' goodᶜ) = 0 := by
    have actualNull := volume_associatedReduction_physicalQuery_image_eq_zero
      (data := data) hd he tau.1 horizon queryIn goodᶜ goodFull
    apply measure_mono_null (t :=
      {output : Configuration d data.incidence.lineCount |
        ∃ (gamma : RawTrajectory d data.incidence.lineCount)
          (_r : AssociatedTopologicalReduction data epsilon gamma tau.1),
          gamma 0 ∈ goodᶜ ∧ output = gamma horizon} ∪ goodᶜ) ?_
      (measure_union_null actualNull goodFull)
    rintro output ⟨initial, discarded, rfl⟩
    by_cases inside : initial ∈ support
    · obtain ⟨r, _⟩ := reduces initial inside
      exact Or.inl ⟨trajectories initial, r, (initialized initial).symm ▸ discarded,
        ite_eq_left inside⟩
    · exact Or.inr (by simpa only [selected, ite_eq_right inside] using discarded)
  exact rawFiber_transfer_integrable_and_integral_of_full_branchPartition
    volume volume selected good goodFull (fun index => (branches index).restr (gates index))
    (fun index => ⟨(properties index).1, (properties index).2.1,
      (properties index).2.2.1, (properties index).2.2.2.1⟩)
    (fun index => (properties index).2.2.2.2.1)
    (fun index => (properties index).2.2.2.2.2.1)
    disjoint union (fun index => (properties index).2.2.2.2.2.2)
    discardedImageNull f hf

/-- The auxiliary identity extension disappears from the literal raw fibers
when the density is supported on the actual reduction event. The final
variable is the true trajectory endpoint; only its support-restricted input
density needs to be integrable. -/
theorem actualReductionSupport_rawFiber_transfer_integrable_and_integral
    {data : MoleculeData} {d : ℕ}
    (schedule : data.incidence.Definition73AtomLinearization)
    (hpath : data.incidence.LinePathWellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (labels : NormalizedLineLabeling data.incidence)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) (tau : PositiveLayerWidth)
    (trajectories : Configuration d data.incidence.lineCount →
      RawTrajectory d data.incidence.lineCount)
    (initialized : ∀ initial, trajectories initial 0 = initial)
    (support : Set (Configuration d data.incidence.lineCount))
    (supportMeasurable : NullMeasurableSet support volume)
    (reduces : ∀ initial ∈ support,
      ∃ r : AssociatedTopologicalReduction data epsilon (trajectories initial) tau.1,
        r.lineParticleEquiv = labels)
    (f : Configuration d data.incidence.lineCount → ℝ) (hf : IntegrableOn f support) :
    let endpoint := fun initial => trajectories initial (associatedTransportTime data tau.1)
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // endpoint initial = output} =>
        |support.indicator f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // endpoint initial = output}, support.indicator f initial.1) ∧
      (∫ output, ∑' initial : {initial // endpoint initial = output},
        support.indicator f initial.1) = ∫ initial in support, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // endpoint initial = output}, |support.indicator f initial.1|) ∧
      (∫ output, ∑' initial : {initial // endpoint initial = output},
        |support.indicator f initial.1|) = ∫ initial in support, |f initial| := by
  let endpoint := fun initial => trajectories initial (associatedTransportTime data tau.1)
  let selected := fun initial => if initial ∈ support then endpoint initial else initial
  have laws := masked_rawFiber_transfer_integrable_and_integral schedule hpath presentations
    labels hd he tau trajectories initialized support supportMeasurable reduces
    (support.indicator f) (hf.integrable_indicator₀ supportMeasurable)
  have indicators (g : Configuration d data.incidence.lineCount → ℝ) (output) :
      {initial | selected initial = output}.indicator (support.indicator g) =
        {initial | endpoint initial = output}.indicator (support.indicator g) := by
    funext initial
    by_cases inside : initial ∈ support
    · simp [Set.indicator_apply, selected, inside]
    · simp [Set.indicator_apply, inside]
  have fiberEq (g : Configuration d data.incidence.lineCount → ℝ) (output) :
      (∑' initial : {initial // selected initial = output}, support.indicator g initial.1) =
        ∑' initial : {initial // endpoint initial = output}, support.indicator g initial.1 := by
    calc
      _ = ∑' initial, {initial | selected initial = output}.indicator
          (support.indicator g) initial := tsum_subtype _ _
      _ = ∑' initial, {initial | endpoint initial = output}.indicator
          (support.indicator g) initial := by rw [indicators]
      _ = _ := (tsum_subtype _ _).symm
  have absoluteWeight : (fun initial => |support.indicator f initial|) =
      support.indicator (fun initial => |f initial|) := by
    funext initial
    by_cases inside : initial ∈ support <;> simp [inside]
  have signedEq := funext (fiberEq f)
  have absoluteEq :
      (fun output => ∑' initial : {initial // selected initial = output},
        |support.indicator f initial.1|) =
      (fun output => ∑' initial : {initial // endpoint initial = output},
        |support.indicator f initial.1|) := by
    simp only [show ∀ initial, |support.indicator f initial| =
      support.indicator (fun initial => |f initial|) initial from congrFun absoluteWeight]
    exact funext (fiberEq _)
  change (∀ᵐ output ∂volume, Summable
    (fun initial : {initial // selected initial = output} => |support.indicator f initial.1|)) ∧
      _ at laws
  refine ⟨?_, signedEq ▸ laws.2.1,
    (congrArg (fun g => ∫ output, g output) signedEq).symm.trans
      (laws.2.2.1.trans (integral_indicator₀ supportMeasurable)),
    absoluteEq ▸ laws.2.2.2.1, ?_⟩
  · filter_upwards [laws.1] with output summable
    simp only [show ∀ initial, |support.indicator f initial| =
      support.indicator (fun initial => |f initial|) initial from congrFun absoluteWeight]
      at summable ⊢
    apply (summable_subtype_iff_indicator (f := support.indicator (fun initial => |f initial|))
      (s := {initial | endpoint initial = output})).mpr
    rw [← indicators]
    exact (summable_subtype_iff_indicator (s := {initial | selected initial = output})).mp summable
  · exact (congrArg (fun g => ∫ output, g output) absoluteEq).symm.trans
      (laws.2.2.2.2.trans (by rw [absoluteWeight, integral_indicator₀ supportMeasurable]))

end

end Boltzmann.Molecule
