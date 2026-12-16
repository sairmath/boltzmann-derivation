module

public import Boltzmann.HardSphere.AlexanderOriginalZeroChronology
public import Boltzmann.HardSphere.AlexanderOneCollisionVolume

/-!
# Full support of actual nonoverlap volume

Every nonoverlapping configuration is approached by strictly separated
configurations by a genuine dilation of its positions, leaving all velocities
fixed. Consequently the support of restricted Euclidean configuration volume
is exactly the nonoverlap carrier, including its collision boundary.

This supplies the density consequence of a conull finite-window domain. It
does not make an arbitrary conull set open or residual, and it does not
construct the still-required collision quotient charts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter MeasureTheory Set
open scoped NNReal Topology

private theorem zeroChronology_subset_nonoverlap (d N : ℕ) (ε : ℝ) :
    originalZeroCollisionChronologyDomain d N ε 0 ⊆ Boltzmann.nonoverlapSet d N ε := by
  intro Z member i j distinct
  exact ((mem_originalZeroCollisionChronologyDomain_zero_iff.mp member) i j distinct).le

/-- Genuine position dilations approach every nonoverlap state from the
strictly separated zero-horizon cell. Positive diameter is explicit, and
the argument works for every finite dimension and particle carrier. -/
theorem closure_originalZeroCollisionChronologyDomain_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    closure (originalZeroCollisionChronologyDomain d N ε 0) =
      Boltzmann.nonoverlapSet d N ε := by
  apply Subset.antisymm
  · exact closure_minimal (zeroChronology_subset_nonoverlap d N ε)
      (Boltzmann.isClosed_nonoverlapSet d N ε)
  · intro Z physical
    let scaled : ℝ → Boltzmann.Configuration d N := fun r i => (r • (Z i).1, (Z i).2)
    have continuous : Continuous scaled := by dsimp [scaled]; fun_prop
    have initial : scaled 1 = Z := by funext i; simp only [scaled, one_smul, Prod.eta]
    have limit : Tendsto scaled (𝓝[>] (1 : ℝ)) (𝓝 Z) := by
      rw [← initial]
      exact continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto limit
    apply Filter.eventually_of_mem self_mem_nhdsWithin
    intro r hr
    apply mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
    intro i j distinct
    change ε < dist (r • (Z i).1) (r • (Z j).1)
    have positive : 0 < r := zero_lt_one.trans hr
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos positive, ← dist_eq_norm]
    calc
      ε < r * ε := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right (show (1 : ℝ) < r from hr) hε
      _ ≤ r * dist (Z i).1 (Z j).1 :=
        mul_le_mul_of_nonneg_left (physical i j distinct) positive.le

/-- The support of literal Euclidean volume restricted to nonoverlap is
the entire physical carrier, including all contact-boundary configurations.
No invariant-domain openness or generic dynamics assumption is needed. -/
theorem support_volume_restrict_nonoverlap
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (volume.restrict (Boltzmann.nonoverlapSet d N ε)).support =
      Boltzmann.nonoverlapSet d N ε := by
  letI := configurationVolume_isAddHaarMeasure d N
  apply Subset.antisymm
  · intro Z member
    have closedMember := (Measure.support_restrict_subset (μ := volume) member).1
    simpa only [(Boltzmann.isClosed_nonoverlapSet d N ε).closure_eq] using closedMember
  · have inside : originalZeroCollisionChronologyDomain d N ε 0 ⊆
        (volume.restrict (Boltzmann.nonoverlapSet d N ε)).support := by
      intro Z member
      apply Measure.interior_inter_support (μ := (volume : Measure (Boltzmann.Configuration d N)))
      constructor
      · apply mem_interior_iff_mem_nhds.mpr
        exact Filter.mem_of_superset
          ((isOpen_originalZeroCollisionChronologyDomain d N ε 0).mem_nhds member)
          (zeroChronology_subset_nonoverlap d N ε)
      · rw [Measure.support_eq_univ (μ := (volume : Measure (Boltzmann.Configuration d N)))]
        exact mem_univ Z
    have closed := closure_minimal inside Measure.isClosed_support
    simpa only [closure_originalZeroCollisionChronologyDomain_zero hε] using closed

/-- A conull set is dense relative to the actual nonoverlap carrier.
This is only the density conclusion: openness and residuality require
their independent finite-window and quotient-topology proofs. -/
theorem nonoverlap_subset_closure_of_ae
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) {S : Set (Boltzmann.Configuration d N)}
    (conull : ∀ᵐ Z ∂volume.restrict (Boltzmann.nonoverlapSet d N ε), Z ∈ S) :
    Boltzmann.nonoverlapSet d N ε ⊆ closure S := by
  rw [← support_volume_restrict_nonoverlap hε]
  exact Measure.support_subset_of_isClosed isClosed_closure
    (conull.mono fun _ member => subset_closure member)

end Boltzmann.HardSphere
