module

public import Boltzmann.HardSphere.ExtendedOriginalTrajectory
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# Actual E/O trajectory agreement on one original-domain AE set

Locked source: arXiv:2408.07818v3, Definition 1.1, Proposition 1.2 and
the exception convention on printed pages 4--5, Remark 4.2, Proposition
4.5(2) and its COMPLETE Appendix A proof, printed pages 35 and 186--188.
Both supplied genuine exceptional sets and the actual initial contact
boundary are removed before ALL E-certificates and ALL nonnegative times.

The initial domain remains the original NON-STRICT D_N. Strict initial
separation is derived only on this full-volume set. SAME-rule uniqueness
transfers the guarded E selection's actual finite histories to each other
E-certificate. Its proved original hard-sphere trajectory law then meets
the original flow certificate's existing trajectory uniqueness field.

The original regular subtype D_N minus its OWN exceptional set is explicit;
it is not identified with the entire closed D_N. The fallback conclusion
is uniform over all raw totalizations only on the same good initial set.
There is no ExtendedContactRegularity premise, strengthened Alexander field,
uncountable null-set union, transport-fiber operator identity, pointwise
legacy D_N agreement, new flow-measurability result or full part-(2) package.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open MeasureTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon originalBound : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- The original closed non-overlap premise gives a literal regular
original-flow input almost everywhere. ALL E-certificates from that same
initial state equal its original trajectory, as complete functions of time. -/
theorem ae_allExtendedCertificates_eq_originalTrajectory
    (input : Proposition45AlexanderAERegularityInput reading context)
    (original : OriginalHardSphereFlowCertificate d N epsilon originalBound) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ nonoverlap : Nonoverlap epsilon initial,
        ∃ outsideOriginal : initial ∉ original.exceptional,
          ∀ certificate : ExtendedDynamicsCertificate epsilon initial,
            certificate.trajectory = original.trajectory
              ⟨initial, ⟨nonoverlap, outsideOriginal⟩⟩ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    measure_eq_zero_iff_ae_notMem.mp original.exceptional_null,
    ae_initialConfiguration_noContact (d := d) (N := N) context.epsilon_pos]
    with initial outside outsideOriginal noContact
  intro nonoverlap
  refine ⟨outsideOriginal, ?_⟩
  intro certificate
  have strictInitial : ∀ i j : Fin N, i ≠ j →
      epsilon < dist (position (initial i)) (position (initial j)) := by
    intro i j different
    exact lt_of_le_of_ne (nonoverlap i j different) (noContact i j).symm
  obtain ⟨reference, unique⟩ := input.extended_wellDefined_off_exceptional initial outside
  have sameTrajectory : certificate.trajectory =
      (input.extendedCertificate initial outside).trajectory :=
    (unique certificate).trans (unique (input.extendedCertificate initial outside)).symm
  have finite : ∀ horizon : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite := by
    intro horizon
    rw [sameTrajectory]
    exact input.extended_finiteCollisions_off_exceptional initial outside horizon
  exact original.trajectory_unique ⟨initial, ⟨nonoverlap, outsideOriginal⟩⟩
    certificate.trajectory
    (certificate.originalHardSphereTrajectory_of_strict_initial finite strictInitial)

/-- ALL raw fallback choices and ALL times agree with the SAME literal
original regular-domain flow on one initial AE set. Bad-state fallback
values are neither constrained nor given dynamical meaning. -/
theorem ae_allFallbacks_extendedAEFlowMap_eq_originalFlow
    (input : Proposition45AlexanderAERegularityInput reading context)
    (original : OriginalHardSphereFlowCertificate d N epsilon originalBound) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ nonoverlap : Nonoverlap epsilon initial,
        ∃ outsideOriginal : initial ∉ original.exceptional,
          ∀ (fallback : ℝ≥0 → Configuration d N → Configuration d N) (time : ℝ≥0),
            input.extendedAERealization.flowMapWithFallback fallback time initial =
              (original.flow time ⟨initial, ⟨nonoverlap, outsideOriginal⟩⟩ :
                Configuration d N) := by
  filter_upwards [input.ae_allExtendedCertificates_eq_originalTrajectory original,
    measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial agreement outside
  intro nonoverlap
  obtain ⟨outsideOriginal, allCertificates⟩ := agreement nonoverlap
  refine ⟨outsideOriginal, ?_⟩
  intro fallback time
  rw [input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
    fallback time initial outside]
  exact congrFun (allCertificates (input.extendedCertificate initial outside)) time

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
