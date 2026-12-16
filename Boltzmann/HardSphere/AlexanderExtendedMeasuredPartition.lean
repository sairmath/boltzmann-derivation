module

public import Boltzmann.HardSphere.AlexanderExtendedChronologyMeasurability

/-!
# A genuine measurable branch partition for the invariant E flow

Disjoint refinement of the proved countable open chronology cover is
intersected with the complement of a measurable null hull of the actual
exceptional set. Thus physical recognition holds POINTWISE on every
branch for the SAME raw representative. The source sets need not be open.
The actual branch differential, injectivity and unit Jacobian are derived,
not supplied by a caller or inferred from almost-everywhere map equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual invariant E map has a disjoint measurable conull source
partition with its genuine within-derivative, injectivity and unit absolute
Jacobian on every source. This conclusion has no branch or cover premise. -/
theorem exists_measurable_partition_alexanderExtendedInvariantFlow
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (T : ℝ≥0) :
    let H := (alexanderExtendedInvariantRegularRealization (N := N) hd hε).flowMap T
    ∃ sources : ℕ → Set (Boltzmann.Configuration d N),
      (∀ n, MeasurableSet (sources n)) ∧
      Pairwise (fun i j => Disjoint (sources i) (sources j)) ∧
      (∀ᵐ Z ∂volume, Z ∈ ⋃ n, sources n) ∧
      ∀ n, ∃ L : Boltzmann.Configuration d N →
          Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
        (∀ Z ∈ sources n, HasFDerivWithinAt H (L Z) (sources n) Z) ∧
        InjOn H (sources n) ∧ (∀ Z ∈ sources n, |(L Z).det| = 1) := by
  let realization := alexanderExtendedInvariantRegularRealization (N := N) hd hε
  let H := realization.flowMap T
  obtain ⟨words, cover⟩ := exists_countable_extendedChronologyWord_cover (N := N) hd hε T
  let domains := fun n : ℕ => extendedChronologyWordDomain (d := d) ε (words n).1
  let bad := toMeasurable volume realization.exceptional
  let sources := fun n : ℕ => disjointed domains n \ bad
  have measurableDomain (n : ℕ) : MeasurableSet (domains n) :=
    (isOpen_extendedChronologyWordDomain ε (words n).1).measurableSet
  have badNull : volume bad = 0 := by
    rw [show bad = toMeasurable volume realization.exceptional from rfl,
      measure_toMeasurable, realization.exceptional_null]
  have inside (n : ℕ) : sources n ⊆ domains n :=
    fun _ member => disjointed_subset domains n member.1
  have recognized (n : ℕ) : EqOn H (extendedChronologyWordEndpoint ε (words n).1) (sources n) := by
    intro Z member
    have good : Z ∉ realization.exceptional :=
      fun exceptional => member.2 (subset_toMeasurable volume realization.exceptional exceptional)
    let certificate : ExtendedDynamicsCertificate ε Z := realization.certificate Z good
    have endpoint := extendedChronologyWordEndpoint_eq_trajectory (words n).1 certificate (inside n member)
    rw [(words n).2] at endpoint
    change realization.extendTrajectory (fun initial _ => initial) Z T = _
    rw [realization.extendTrajectory_eq_certificate _ good]
    exact endpoint.symm
  refine ⟨sources, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (MeasurableSet.disjointed measurableDomain n).diff (measurableSet_toMeasurable _ _)
  · intro i j different
    exact (disjoint_disjointed domains different).mono sdiff_subset sdiff_subset
  · filter_upwards [cover, measure_eq_zero_iff_ae_notMem.mp badNull] with Z covered good
    change Z ∈ ⋃ n, domains n at covered
    rw [← iUnion_disjointed] at covered
    obtain ⟨n, member⟩ := mem_iUnion.mp covered
    exact mem_iUnion.mpr ⟨n, member, good⟩
  · intro n
    refine ⟨fderiv ℝ (extendedChronologyWordEndpoint ε (words n).1), ?_, ?_, ?_⟩
    · intro Z member
      exact (differentiableAt_extendedChronologyWordEndpoint (words n).1
        (inside n member)).hasFDerivAt.hasFDerivWithinAt.congr' (recognized n) member
    · intro Z member W other equality
      apply injOn_extendedChronologyWordEndpoint ε (words n).1 (inside n member) (inside n other)
      exact (recognized n member).symm.trans (equality.trans (recognized n other))
    · intro Z member
      exact abs_det_fderiv_extendedChronologyWordEndpoint (words n).1 (inside n member)

end Boltzmann.HardSphere
