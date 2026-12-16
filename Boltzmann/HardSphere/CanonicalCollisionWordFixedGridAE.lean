module

public import Boltzmann.HardSphere.CanonicalCollisionWordMoleculeData
public import Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

/-!
# One fixed layer grid for all actual E/T finite histories almost everywhere

Locked source: arXiv:2408.07818v3, Definition 7.3(3), Remark 7.4(3),
Proposition 4.5(1) and its complete Appendix A proof, printed pages 35,
64--65 and 186--188. The input's fixed-time collision nullity is used
only at the COUNTABLE times k * width, including k=0. Width is fixed
BEFORE the AE quantifier. One initial full-volume set then works for
BOTH actual E/T selections, ALL queries and ALL closed ambient horizons.

This removes the explicit no-grid premise of the canonical strict-domain
reader using the actual fixed-time-null fields, not finite regularity.
The original exceptional set may be enlarged by the countable grid
collision sets. No all-times or all-widths collision exclusion, event-time
AE interchange, flow measurability, first-band oracle or numbered result
is asserted. The real actual event tuple and original strict domain are
unchanged.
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
  (input : Proposition45AlexanderAERegularityInput reading context)

/-- The natural layer grid is countable; width is fixed before AE.
Both E and T avoid that same grid on one full-volume initial set. -/
theorem ae_allNatGrid_noCollision (width : ℝ≥0) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∀ outside : initial ∉ input.exceptional, ∀ index : ℕ,
        ¬ CollisionAt epsilon (input.extendedCertificate initial outside).trajectory
          ((index : ℝ≥0) * width) ∧
        ¬ CollisionAt epsilon (input.truncatedCertificate initial outside).trajectory
          ((index : ℝ≥0) * width) := by
  have each (index : ℕ) :
      ∀ᵐ initial : Configuration d N ∂volume,
        (¬ ∃ outside : initial ∉ input.exceptional,
          CollisionAt epsilon (input.extendedCertificate initial outside).trajectory
            ((index : ℝ≥0) * width)) ∧
        (¬ ∃ outside : initial ∉ input.exceptional,
          CollisionAt epsilon (input.truncatedCertificate initial outside).trajectory
            ((index : ℝ≥0) * width)) := by
    filter_upwards
      [measure_eq_zero_iff_ae_notMem.mp
        (input.extended_fixedTimeCollision_null ((index : ℝ≥0) * width)),
       measure_eq_zero_iff_ae_notMem.mp
        (input.truncated_fixedTimeCollision_null ((index : ℝ≥0) * width))]
      with initial extended truncated
    exact ⟨extended, truncated⟩
  filter_upwards [ae_all_iff.mpr each] with initial allIndices
  intro outside index
  exact ⟨fun collision => (allIndices index).1 ⟨outside, collision⟩,
    fun collision => (allIndices index).2 ⟨outside, collision⟩⟩

/-- On ONE full-volume initial set, every actual E and T finite history
has its literal time tuple in Definition 7.3's original STRICT domain.
All queries and legal ambient horizons come after AE; fixed width does not.
Regularity is built from the input's actual finite histories, not assumed.
The outside-exceptional proof is also supplied on that same set. -/
theorem ae_allQueries_canonicalWord_mem_realAssociatedTimeDomain
    (width : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∃ outside : initial ∉ input.exceptional,
        ∀ (query : ℝ≥0) (ell : ℕ) (ellPositive : 1 ≤ ell)
          (queryBound : query ≤ (ell : ℝ≥0) * width.1),
          (let regular : RegularTrajectoryOn epsilon
              (input.extendedCertificate initial outside).trajectory query :=
                ⟨(input.extendedCertificate initial outside).admissible,
                  input.extended_finiteCollisions_off_exceptional initial outside query⟩
           (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) ∈
             definition73RealAssociatedTimeDomain
               (regular.strictPastCollisionWordMoleculeData
                 ell ellPositive width queryBound).layers width) ∧
          (let regular : RegularTrajectoryOn epsilon
              (input.truncatedCertificate initial outside).trajectory query :=
                ⟨(input.truncatedCertificate initial outside).admissible,
                  input.truncated_finiteCollisions_off_exceptional initial outside query⟩
           (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ)) ∈
             definition73RealAssociatedTimeDomain
               (regular.strictPastCollisionWordMoleculeData
                 ell ellPositive width queryBound).layers width) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    input.ae_allNatGrid_noCollision width.1] with initial outside noGrid
  refine ⟨outside, ?_⟩
  intro query ell ellPositive queryBound
  constructor
  · let regular : RegularTrajectoryOn epsilon
        (input.extendedCertificate initial outside).trajectory query :=
          ⟨(input.extendedCertificate initial outside).admissible,
            input.extended_finiteCollisions_off_exceptional initial outside query⟩
    exact regular.strictPastCollisionWordMoleculeData_mem_realAssociatedTimeDomain
      ell ellPositive width queryBound (fun index _bounded _before =>
        (noGrid outside index).1)
  · let regular : RegularTrajectoryOn epsilon
        (input.truncatedCertificate initial outside).trajectory query :=
          ⟨(input.truncatedCertificate initial outside).admissible,
            input.truncated_finiteCollisions_off_exceptional initial outside query⟩
    exact regular.strictPastCollisionWordMoleculeData_mem_realAssociatedTimeDomain
      ell ellPositive width queryBound (fun index _bounded _before =>
        (noGrid outside index).2)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
