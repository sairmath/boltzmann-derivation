module

public import Boltzmann.HardSphere.ExtendedPairSeparationNoThirdContact
public import Boltzmann.Molecule.BareExtendedEventThirdContactExclusion
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Original arbitrary-start E separation on one initial full-volume set

Locked source: arXiv:2408.07818v3, the printed page-5 exception
convention, Definitions 3.7 and 4.1, Remark 4.2 and the COMPLETE
Proposition 4.5 proof in Appendix A, printed pages 27, 35 and 186--188.

The already proved initial word-nullity excludes a third particle's
contact with an ACTUAL colliding pair, uniformly over all finite E
histories. This is exactly the weaker geometric input needed by the
finite-interval separation proof. Global matching of all contacts is
neither assumed nor inferred from matching of actual collision events.

The genuine Alexander input supplies selected finite histories and
same-rule uniqueness, which transfer finiteness to EVERY E certificate.
ONE initial AE set therefore precedes all certificates, all particle
pairs and ALL starting/ending times. The initial configuration need not
lie in D_N: only the tested pair's original NONSTRICT separation at
the arbitrary starting time is required.

The same set supports all raw fallback choices, arbitrary-start pair
separation and preservation of the original closed D_N together. No
ExtendedContactRegularity supplement, uncountable fixed-time null union,
stronger external Alexander field, strict initial separation, original
flow certificate, BFK bound or selected-history oracle is assumed.
These are guarded AE conclusions, not assertions at every initial state.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

/-- On ONE initial full-volume domain, EVERY genuine E certificate
preserves the literal non-strict separation of ANY pair from ANY start.
No all-contact matching or supplementary geometric regularity is supplied. -/
theorem ae_allExtendedCertificates_separationPreserved
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ certificate : ExtendedDynamicsCertificate epsilon initial,
        ExtendedSeparationPreserved certificate := by
  let M := physicalCollisionWordRawIncidence (N := N) []
  let labels : NormalizedLineLabeling M := Identity.equivFin
  have dimensionPositive : 0 < d :=
    lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) context.dimension_at_least_two
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    ae_bareExtended_allFiniteEvents_noThirdContact
      (M := M) dimensionPositive context.epsilon_pos]
    with initial outside generic
  intro certificate
  obtain ⟨reference, unique⟩ := input.extended_wellDefined_off_exceptional initial outside
  have same : certificate.trajectory =
      (input.extendedCertificate initial outside).trajectory :=
    (unique certificate).trans (unique (input.extendedCertificate initial outside)).symm
  have finite : ∀ horizon : ℝ≥0,
      (collisionTimesUpTo epsilon certificate.trajectory horizon).Finite := by
    intro horizon
    rw [same]
    exact input.extended_finiteCollisions_off_exceptional initial outside horizon
  intro first second different start time ordered separated
  apply certificate.separated_on_finite_horizon_of_noThirdContact
    (finite time) ?_ different ordered le_rfl separated
  intro event _eventBound left right third normal collision leftThird rightThird
  have regular : RegularTrajectoryOn epsilon certificate.trajectory event :=
    ⟨certificate.admissible, finite event⟩
  have leftDifferent : labels.symm left ≠ labels.symm third :=
    fun equal => leftThird (labels.symm.injective equal)
  have rightDifferent : labels.symm right ≠ labels.symm third :=
    fun equal => rightThird (labels.symm.injective equal)
  have actual : CollisionAtPair epsilon certificate.trajectory event
      (labels (labels.symm left)) (labels (labels.symm right)) normal := by
    simpa only [Equiv.apply_symm_apply] using collision
  constructor
  · simpa [position] using
      generic certificate event regular labels
        (labels.symm left) (labels.symm right) (labels.symm third) normal true
        actual leftDifferent rightDifferent
  · simpa [position] using
      generic certificate event regular labels
        (labels.symm left) (labels.symm right) (labels.symm third) normal false
        actual leftDifferent rightDifferent

/-- The SAME initial AE domain works before ALL raw fallback choices,
all particles and all pairs of times; original closed D_N invariance is
derived there as the start-zero specialization, with no contact supplement. -/
theorem ae_allFallbacks_extendedAEFlowMap_separation_and_nonoverlap
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ fallback : ℝ≥0 → Configuration d N → Configuration d N,
        (∀ first second : Fin N, first ≠ second → ∀ start time : ℝ≥0, start ≤ time →
          epsilon ≤ dist
            (position (input.extendedAERealization.flowMapWithFallback fallback start initial first))
            (position (input.extendedAERealization.flowMapWithFallback fallback start initial second)) →
          epsilon ≤ dist
            (position (input.extendedAERealization.flowMapWithFallback fallback time initial first))
            (position (input.extendedAERealization.flowMapWithFallback fallback time initial second))) ∧
        (Nonoverlap epsilon initial → ∀ time : ℝ≥0,
          Nonoverlap epsilon
            (input.extendedAERealization.flowMapWithFallback fallback time initial)) := by
  filter_upwards [input.ae_allExtendedCertificates_separationPreserved,
    measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial invariant outside
  intro fallback
  let certificate := input.extendedCertificate initial outside
  have selected (time : ℝ≥0) :
      input.extendedAERealization.flowMapWithFallback fallback time initial =
        certificate.trajectory time :=
    input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      fallback time initial outside
  constructor
  · intro first second different start time ordered separated
    rw [selected start] at separated
    rw [selected time]
    exact invariant certificate first second different start time ordered separated
  · intro nonoverlap time
    rw [selected time]
    intro first second different
    apply invariant certificate first second different 0 time bot_le
    simpa only [certificate.initial] using nonoverlap first second different

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
