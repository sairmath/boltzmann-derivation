module

public import Boltzmann.HardSphere.AlexanderIncomingScatteringRealization

/-!
# Closed null exceptional set in the literal ambient phase space

The actual AE whole-real originals have incoming values at time zero. The
proved AE nonsimultaneous quotient coverage therefore lands in exactly the
raw regular set defined by the closed exceptional set, not an AE substitute.
Containment in nonoverlap then promotes restricted nullity to ambient nullity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- Almost every physical phase belongs to the SAME raw incoming
regular set, by actual AE original laws and the proved quotient coverage. -/
theorem ae_mem_incomingScatteringRegularSet
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    ∀ᵐ Z : Boltzmann.Configuration d N ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∈ originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive) := by
  filter_upwards [alexanderOriginalRealTimeFlow_original_ae (N := N) dimension positive,
    nonsimultaneousScatteringDomain_lift_ae (N := N) dimension positive] with Z original lifted
  obtain ⟨z, phase, good⟩ := lifted
  apply (mem_originalRegularSet_incomingScattering_iff positive Z).mpr
  refine ⟨z, phase, ?_, good⟩
  rw [phase]
  simpa only [alexanderOriginalRealTimeFlow_zero] using
    original.allActiveContactsStrictIncoming positive 0

/-- Nullity for ambient labeled configuration volume. Closedness was
proved in the raw topology; the final measure step uses the explicit
nonoverlap containment, not a change of ambient measure. -/
theorem volume_alexanderIncomingScatteringExceptionalSet
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    volume (alexanderIncomingScatteringExceptionalSet (d := d) (N := N) positive) = 0 := by
  have outside : ∀ᵐ Z : Boltzmann.Configuration d N
      ∂volume.restrict (Boltzmann.nonoverlapSet d N ε),
      Z ∉ alexanderIncomingScatteringExceptionalSet positive := by
    filter_upwards [ae_mem_incomingScatteringRegularSet (N := N) dimension positive] with Z member
    exact member.2
  have null := measure_eq_zero_iff_ae_notMem.mpr outside
  rw [Measure.restrict_apply
    (isClosed_alexanderIncomingScatteringExceptionalSet dimension positive).measurableSet,
    inter_eq_left.mpr (alexanderIncomingScatteringExceptionalSet_subset_nonoverlap positive)] at null
  exact null

/-- The required raw exceptional set is simultaneously contained in
the physical carrier, closed in ambient space and ambient-Lebesgue null.
No regularity certificate is a premise. The flow packaging is separate. -/
theorem closed_null_incomingScatteringExceptionalSet
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    alexanderIncomingScatteringExceptionalSet (d := d) (N := N) positive ⊆
        Boltzmann.nonoverlapSet d N ε ∧
      IsClosed (alexanderIncomingScatteringExceptionalSet (d := d) (N := N) positive) ∧
      volume (alexanderIncomingScatteringExceptionalSet (d := d) (N := N) positive) = 0 :=
  ⟨alexanderIncomingScatteringExceptionalSet_subset_nonoverlap positive,
    isClosed_alexanderIncomingScatteringExceptionalSet dimension positive,
    volume_alexanderIncomingScatteringExceptionalSet dimension positive⟩

/-- The EXISTING regular-subtype measure pushes to exactly the full
nonoverlap-restricted volume, for this explicitly constructed exception. -/
theorem map_incomingScatteringRegularMeasure_subtypeVal
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    Measure.map
        (Subtype.val : OriginalRegularConfiguration d N ε
          (alexanderIncomingScatteringExceptionalSet positive) → Boltzmann.Configuration d N)
        (originalRegularMeasure d N ε (alexanderIncomingScatteringExceptionalSet positive)) =
      volume.restrict (Boltzmann.nonoverlapSet d N ε) :=
  map_originalRegularMeasure_subtypeVal_eq_nonoverlapSet
    (isClosed_alexanderIncomingScatteringExceptionalSet dimension positive)
    (volume_alexanderIncomingScatteringExceptionalSet dimension positive)

end Boltzmann.HardSphere
