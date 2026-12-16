module

public import Boltzmann.HardSphere.ExtendedAEBackwardNullPreservation
public import Boltzmann.HardSphere.ExtendedCertificateRestart

/-!
# The actual E-flow semigroup law with the correct AE quantifier order

Locked source: arXiv:2408.07818v3, Proposition 4.5(2) and its complete
Appendix A proof, printed pages 35 and 186--188. At each fixed restart
time, the original corrected Alexander input excludes collisions there
on almost every original initial state. Backward-null preservation also
makes the reached initial state good for the SAME guarded source input.

The explicit restarted E-certificate has literal trajectory
gamma(time + start). Actual uniqueness at the reached state identifies
this certificate with the selected continuation. Hence one initial AE
set works for ALL continuation times after each FIXED restart time.
No common initial AE set for all real restart times is asserted.

This is a raw flow-map AE semigroup identity, not yet an everywhere
raw-fiber identity or the operator semigroup law. The latter needs
additional exact fiber regrouping and control of images of the discarded
source-AE discrepancies.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- For each FIXED restart time, the actual raw E-map satisfies the
semigroup identity for ALL continuation times on one initial AE set.
Both the restart certificate and good reached state are derived. -/
theorem ae_allContinuationTimes_extendedAEFlowMap_add
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (start : ℝ≥0) :
    ∀ᵐ initial ∂volume, ∀ time : ℝ≥0,
      input.extendedAERealization.flowMap (time + start) initial =
        input.extendedAERealization.flowMap time
          (input.extendedAERealization.flowMap start initial) := by
  filter_upwards
    [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
     measure_eq_zero_iff_ae_notMem.mp (input.extended_fixedTimeCollision_null start),
     input.ae_extendedAEFlowMap_not_mem_exceptional hd he start]
    with initial outside noCollisionAtStart reachedGood
  let certificate := input.extendedCertificate initial outside
  have selected (time : ℝ≥0) :
      input.extendedAERealization.flowMap time initial = certificate.trajectory time :=
    input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time initial outside
  have noCollision : ¬ CollisionAt epsilon certificate.trajectory start := by
    intro collision
    exact noCollisionAtStart ⟨outside, collision⟩
  have restartGood : certificate.trajectory start ∉ input.exceptional := by
    rwa [← selected start]
  let restarted := certificate.restart_of_not_collisionAt start noCollision
  let continuation := input.extendedCertificate (certificate.trajectory start) restartGood
  obtain ⟨canonical, unique⟩ :=
    input.extended_wellDefined_off_exceptional (certificate.trajectory start) restartGood
  have sameTrajectory : restarted.trajectory = continuation.trajectory :=
    (unique restarted).trans (unique continuation).symm
  intro time
  calc
    input.extendedAERealization.flowMap (time + start) initial =
        certificate.trajectory (time + start) := selected (time + start)
    _ = restarted.trajectory time := rfl
    _ = continuation.trajectory time := congrFun sameTrajectory time
    _ = input.extendedAERealization.flowMap time (certificate.trajectory start) :=
      (input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
        (fun _ state => state) time (certificate.trajectory start) restartGood).symm
    _ = input.extendedAERealization.flowMap time
        (input.extendedAERealization.flowMap start initial) :=
      congrArg (input.extendedAERealization.flowMap time) (selected start).symm

/-- The fixed-pair AE semigroup identity, without strengthening the
quantification to one initial exceptional set for all restart times. -/
theorem ae_extendedAEFlowMap_add
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (time start : ℝ≥0) :
    input.extendedAERealization.flowMap (time + start) =ᵐ[volume]
      fun initial => input.extendedAERealization.flowMap time
        (input.extendedAERealization.flowMap start initial) :=
  (input.ae_allContinuationTimes_extendedAEFlowMap_add hd he start).mono
    (fun _ allTimes => allTimes time)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
