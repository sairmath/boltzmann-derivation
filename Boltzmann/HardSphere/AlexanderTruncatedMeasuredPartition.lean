module

public import Boltzmann.HardSphere.AlexanderTruncatedChronologyMeasurability

/-!
# A measurable physical branch partition for the concrete truncated flow

Disjoint refinement of the proved countable open cover removes a measurable
null hull of the actual exceptional set. Branch equality is then pointwise
for the SAME raw flow, retaining its fixed stationary exceptional fallback.
The source sets are measurable, not incorrectly claimed to remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

/-- The actual history-dependent raw map has a measurable, disjoint,
conull source partition with its genuine derivative, branch injectivity
and unit absolute Jacobian. There is no caller-supplied cover or branch law. -/
theorem exists_measurable_partition_alexanderTruncatedHistoryFlow
    {d N Λ Γ : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε) (hΛ : 1 ≤ Λ) (T : ℝ≥0) :
    let H := (alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ).flowMap T
    ∃ sources : ℕ → Set (Boltzmann.Configuration d N),
      (∀ n, MeasurableSet (sources n)) ∧
      Pairwise (fun i j => Disjoint (sources i) (sources j)) ∧
      (∀ᵐ Z ∂volume, Z ∈ ⋃ n, sources n) ∧
      ∀ n, ∃ L : Boltzmann.Configuration d N →
          Boltzmann.Configuration d N →L[ℝ] Boltzmann.Configuration d N,
        (∀ Z ∈ sources n, HasFDerivWithinAt H (L Z) (sources n) Z) ∧
        InjOn H (sources n) ∧ (∀ Z ∈ sources n, |(L Z).det| = 1) := by
  let realization := alexanderTruncatedHistoryRegularRealization (N := N) hd hε Λ Γ
  let H := realization.flowMap T
  obtain ⟨words, cover⟩ := exists_countable_alexanderTruncatedChronology_cover (N := N) (Γ := Γ) hd hε hΛ T
  let domains := fun n : ℕ => alexanderTruncatedChronologyDomain (d := d) ε Λ Γ (words n).1 []
  let bad := toMeasurable volume realization.exceptional
  let sources := fun n : ℕ => disjointed domains n \ bad
  have measurableDomain (n : ℕ) : MeasurableSet (domains n) :=
    (isOpen_alexanderTruncatedChronologyDomain ε Λ Γ (words n).1 []).measurableSet
  have badNull : volume bad = 0 := by
    rw [show bad = toMeasurable volume realization.exceptional from rfl,
      measure_toMeasurable, realization.exceptional_null]
  have inside (n : ℕ) : sources n ⊆ domains n :=
    fun _ member => disjointed_subset domains n member.1
  have recognized (n : ℕ) : EqOn H (alexanderTruncatedChronologyEndpoint ε (words n).1) (sources n) := by
    intro Z member
    have good : Z ∉ realization.exceptional :=
      fun exceptional => member.2 (subset_toMeasurable volume realization.exceptional exceptional)
    have equality := alexanderTruncatedHistoryFlowMap_eq_chronology_on_domain hd hε hΛ
      (words n).1 (inside n member) good
    rw [(words n).2] at equality
    exact equality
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
    refine ⟨fderiv ℝ (alexanderTruncatedChronologyEndpoint ε (words n).1), ?_, ?_, ?_⟩
    · intro Z member
      exact (differentiableAt_alexanderTruncatedChronologyEndpoint (words n).1
        (inside n member)).hasFDerivAt.hasFDerivWithinAt.congr' (recognized n) member
    · intro Z member W other equality
      apply injOn_alexanderTruncatedChronologyEndpoint ε Λ Γ (words n).1 [] (inside n member) (inside n other)
      exact (recognized n member).symm.trans (equality.trans (recognized n other))
    · intro Z member
      exact abs_det_fderiv_alexanderTruncatedChronologyEndpoint (words n).1 (inside n member)

end Boltzmann.HardSphere
