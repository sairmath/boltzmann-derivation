module

public import Boltzmann.HardSphere.CanonicalCollisionWordCMoleculeCandidate
public import Boltzmann.HardSphere.ExtendedAEFiniteHistoryCoverage

/-!
# Canonical original C-reductions on one genuine initial full-volume set

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.9 and 3.15,
Remark 3.16, Proposition 4.5(1) and its complete Appendix A proof,
printed pages 27--30, 35 and 186--188. Actual finite histories construct
the existing original C-molecule reduction candidate of their incoming
free continuation. Its data are the literal canonical word molecule.

A guarded modified realization needs its actual all-horizon finite-history
law explicitly: certificate selection alone does not imply that law. On
its SAME exceptional complement, every query and every raw fallback have
the constructed candidate. Fallback values on the exceptional set are
neither used nor certified.

The genuine Alexander AE input supplies finite histories for E and T on
one common exceptional complement. Its stored trajectory uniqueness also
transfers this finiteness to EVERY certificate of the SAME governing rule.
Thus one initial AE quantifier precedes both E/T clauses and ALL certificates,
queries and closed ambient layer windows. The T reading and context are
unchanged. No fixed-time collision-null field, uncountable null-set union,
strict D, noGrid, measurable flow, whole-data uniqueness or semantic oracle
is used. The trajectory reduced remains the incoming free continuation,
not the unrestricted future of the original trajectory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open scoped NNReal

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

/-- Transfer the selected finite history using actual SAME-rule trajectory
uniqueness, without assuming finite histories for the competing certificate. -/
private theorem regularTrajectoryOn_of_sameRule_unique
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N} {query : ℝ≥0}
    (certificate selected : ModifiedDynamicsCertificate epsilon Pro initial)
    (wellDefined : ModifiedDynamicsWellDefinedAt epsilon Pro initial)
    (finiteHistory : (collisionTimesUpTo epsilon selected.trajectory query).Finite) :
    RegularTrajectoryOn epsilon certificate.trajectory query := by
  obtain ⟨reference, identifies⟩ := wellDefined
  have sameTrajectory : certificate.trajectory = selected.trajectory :=
    (identifies certificate).trans (identifies selected).symm
  refine ⟨certificate.admissible, ?_⟩
  rw [sameTrajectory]
  exact finiteHistory

namespace ModifiedDynamicsAERealization

/-- The SAME original exceptional complement works before all queries,
all closed ambient windows and all raw fallback choices. Regularity and
the actual candidate are conclusions, not supplied candidate premises. -/
theorem ae_allQueries_allFallbacks_canonicalCMoleculeCandidate
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional) (query : ℝ≥0),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ fallback : ℝ≥0 → Configuration d N → Configuration d N,
        let trajectory : RawTrajectory d N :=
          fun time => realization.flowMapWithFallback fallback time initial
        ∀ (query : ℝ≥0) (ell : ℕ) (ellPositive : 1 ≤ ell) (width : PositiveLayerWidth)
          (queryBound : query ≤ (ell : ℝ≥0) * width.1),
          ∃ regular : RegularTrajectoryOn epsilon trajectory query,
            ∃ candidate : CMoleculeReductionCandidate d N ell epsilon
                (historyFreeContinuation (restrictTrajectory trajectory query)) width.1,
              candidate.data = regular.strictPastCollisionWordMoleculeData
                ell ellPositive width queryBound := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null]
    with initial outside
  intro fallback
  dsimp only
  intro query ell ellPositive width queryBound
  let certificate := realization.certificate initial outside
  have actualTrajectory :
      (fun time => realization.flowMapWithFallback fallback time initial) =
        certificate.trajectory := by
    funext time
    exact realization.flowMapWithFallback_apply_of_not_mem fallback time initial outside
  rw [actualTrajectory]
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, finiteHistory initial outside query⟩
  exact ⟨regular, certificate.strictPastCollisionWordCMoleculeCandidate
    regular ell ellPositive width queryBound, rfl⟩

end ModifiedDynamicsAERealization

namespace Proposition45AlexanderAERegularityInput

/-- On the SAME original common full-volume domain, EVERY E-certificate
and EVERY T-certificate for this unchanged reading/context has a canonical
original C-reduction of its incoming continuation at ALL finite queries.
No regularity or reduction existence is assumed for those competing certificates. -/
theorem ae_allCertificates_allQueries_canonicalCMoleculeCandidates
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ initial : Configuration d N ∂volume,
      (∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (ell : ℕ) (ellPositive : 1 ≤ ell) (width : PositiveLayerWidth)
        (queryBound : query ≤ (ell : ℝ≥0) * width.1),
        ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory query,
          ∃ candidate : CMoleculeReductionCandidate d N ell epsilon
              (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) width.1,
            candidate.data = regular.strictPastCollisionWordMoleculeData
              ell ellPositive width queryBound) ∧
      (∀ (certificate : Definition43TruncatedDynamicsCertificate reading context initial)
        (query : ℝ≥0) (ell : ℕ) (ellPositive : 1 ≤ ell) (width : PositiveLayerWidth)
        (queryBound : query ≤ (ell : ℝ≥0) * width.1),
        ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory query,
          ∃ candidate : CMoleculeReductionCandidate d N ell epsilon
              (historyFreeContinuation (restrictTrajectory certificate.trajectory query)) width.1,
            candidate.data = regular.strictPastCollisionWordMoleculeData
              ell ellPositive width queryBound) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null]
    with initial outside
  constructor
  · intro certificate query ell ellPositive width queryBound
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      regularTrajectoryOn_of_sameRule_unique certificate (input.extendedCertificate initial outside)
        (input.extended_wellDefined_off_exceptional initial outside)
        (input.extended_finiteCollisions_off_exceptional initial outside query)
    exact ⟨regular, certificate.strictPastCollisionWordCMoleculeCandidate
      regular ell ellPositive width queryBound, rfl⟩
  · intro certificate query ell ellPositive width queryBound
    let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
      regularTrajectoryOn_of_sameRule_unique certificate (input.truncatedCertificate initial outside)
        (input.truncated_wellDefined_off_exceptional initial outside)
        (input.truncated_finiteCollisions_off_exceptional initial outside query)
    exact ⟨regular, certificate.strictPastCollisionWordCMoleculeCandidate
      regular ell ellPositive width queryBound, rfl⟩

end Proposition45AlexanderAERegularityInput

end Boltzmann.HardSphere

end
