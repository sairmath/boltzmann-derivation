module

public import Boltzmann.HardSphere.AlexanderWellDefinedness
public import Boltzmann.HardSphere.AlexanderFiniteRationalRepresentation

/-!
# Fixed-time nullity for the constructed modified dynamics

Every certified trajectory from a good initial point is the reconstructed
finite physical path, by the proved nongrazing uniqueness theorem. Its
value at a fixed real time is a rational word of genuine local collision
branches followed by free transport. Countable null-set pullback therefore
applies to the actual flow, not a supplied branch-cover certificate.

The governing property need not be measurable for this null-preimage
statement. No measurable-flow or volume-preservation claim is inferred
from a potentially nonmeasurable state-dependent branch selection.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory
open BFK.PhysicalFiniteTrajectory
open scoped NNReal

/-- The actual finite physical reconstruction realizes any source
certificate from a good initial point. A particle label is required only
to inhabit the redundant pair fields of the finite-path data type. -/
theorem ModifiedDynamicsCertificate.exists_physicalRealization_of_notMem_exceptional
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {Z : Boltzmann.Configuration d N} (certificate : ModifiedDynamicsCertificate epsilon Pro Z)
    (default : Fin N) (regular : Z ∉ alexanderDynamicalExceptionalSet d N epsilon) :
    ∃ p : BFK.PhysicalFiniteTrajectory N d epsilon, p.rawTrajectory = certificate.trajectory := by
  obtain ⟨p, initial, checkpoint⟩ := exists_initial_regularCheckpoint
    certificate.diameter_positive default Pro Z regular
  obtain ⟨q, hzero, hq, gate⟩ := exists_terminal_regularPhysicalTrajectory
    certificate.diameter_positive Pro p checkpoint
  let constructed := q.modifiedDynamicsCertificateOfGlobalGate
    certificate.dimension_at_least_two certificate.diameter_positive Pro Z
    (hzero.trans initial) gate
  refine ⟨q, constructed.trajectory_eq_of_nongrazing certificate ?_⟩
  intro t _
  exact HasRegularCheckpoint.noGrazingContact certificate.diameter_positive hq t

/-- At every fixed observation time, the actual regular-domain flow pulls
back every null set to a null set. This is a null-preimage theorem, without
an unproved measurability condition on an arbitrary governing property. -/
theorem volume_preimage_alexanderModifiedFlow_of_null
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) (t : ℝ≥0)
    {bad : Set (Boltzmann.Configuration d N)} (bad_null : volume bad = 0) :
    volume ((alexanderModifiedDynamicsRegularRealization hd hepsilon Pro).flowMap t ⁻¹' bad) = 0 := by
  cases N with
  | zero =>
      have he : (alexanderModifiedDynamicsRegularRealization hd hepsilon Pro).flowMap t = id := by
        funext Z i
        exact Fin.elim0 i
      simpa only [he, Set.preimage_id] using bad_null
  | succ n =>
      let realization := alexanderModifiedDynamicsRegularRealization hd hepsilon Pro
      let B := fun q : ℚ => fun w : AlexanderRationalWord (AlexanderCollisionChoice (n + 1)) =>
        (alexanderRationalWordMap (alexanderConcreteBranch epsilon) w ⁻¹'
          (configurationFreeTransport ((t : ℝ) - (q : ℝ)) ⁻¹' bad)) ∩
          alexanderRationalWordDomain (alexanderConcreteBranchDomain epsilon)
            (alexanderConcreteBranch epsilon) w
      have hB (q : ℚ) (w : AlexanderRationalWord (AlexanderCollisionChoice (n + 1))) :
          volume (B q w) = 0 :=
        measure_alexanderRationalWordMap_localPreimage volume
          (alexanderConcreteBranchDomain epsilon) (alexanderConcreteBranch epsilon)
          (quasiMeasurePreserving_alexanderConcreteBranch hepsilon)
          ((measurePreserving_configurationFreeTransport ((t : ℝ) - (q : ℝ))).quasiMeasurePreserving.preimage_null
            bad_null) w
      apply measure_mono_null (t := realization.exceptional ∪ ⋃ q : ℚ, ⋃ w, B q w) ?_
        (measure_union_null realization.exceptional_null
          (measure_iUnion_null fun q => measure_iUnion_null fun w => hB q w))
      intro Z hZ
      by_cases exceptional : Z ∈ realization.exceptional
      · exact Or.inl exceptional
      · apply Or.inr
        let certificate := realization.certificate Z exceptional
        obtain ⟨p, hp⟩ := certificate.exists_physicalRealization_of_notMem_exceptional
          ⟨0, Nat.zero_lt_succ n⟩ exceptional
        obtain ⟨q, w, _, _, _, _, _, hdomain, hvalue⟩ :=
          p.exists_finiteRationalRepresentation hepsilon t
        have hinitial : p.rawTrajectory 0 = Z := by rw [hp]; exact certificate.initial
        have hflow : realization.flowMap t Z = p.rawTrajectory t := by
          change realization.extendTrajectory (fun initial _ => initial) Z t = _
          rw [realization.extendTrajectory_eq_certificate _ exceptional, hp]
        refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨w, ?_⟩⟩
        refine ⟨?_, by simpa only [hinitial] using hdomain⟩
        change configurationFreeTransport ((t : ℝ) - (q : ℝ))
          (alexanderRationalWordMap (alexanderConcreteBranch epsilon) w Z) ∈ bad
        rw [hinitial] at hvalue
        rw [← hvalue, ← hflow]
        exact hZ

/-- Appendix A's fixed-time collision exceptional set is null for the
actually constructed modified flow. Time is fixed before taking measure;
no uncountable union over all event times is formed. -/
theorem volume_alexanderModifiedCollisionAtFixedTime
    {d N : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d N epsilon) (t : ℝ≥0) :
    volume ((alexanderModifiedDynamicsRegularRealization hd hepsilon Pro).collisionAtFixedTimeInitialSet t) = 0 := by
  apply measure_mono_null _
    (volume_preimage_alexanderModifiedFlow_of_null hd hepsilon Pro t
      (volume_configurationContactBoundary hepsilon))
  rintro Z ⟨i, j, omega, collision⟩
  exact ⟨i, j, contactAtNormal_dist hepsilon.le collision.precollisional.2.1⟩

end Boltzmann.HardSphere
