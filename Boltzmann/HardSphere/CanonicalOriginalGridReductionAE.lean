module

public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.HardSphere.CanonicalCollisionWordFixedGridAE

/-!
# Actual original-trajectory reductions on one fixed grid almost everywhere

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 3.15--3.17,
Proposition 4.5(1) and its complete Appendix A proof, printed pages 27--31,
35 and 186--188. The genuine guarded Alexander input supplies finite
histories and trajectory uniqueness on one common exceptional complement.
Its separate fixed-time collision nullity removes the COUNTABLE grid
collision sets. The positive width is fixed BEFORE the AE quantifier.

On this single full-volume initial set, EVERY E-certificate and EVERY
T-certificate of the SAME original reading/context has the actual closed
associated reduction of its ORIGINAL trajectory at ALL positive natural
grid horizons. The reduction data are definitionally the canonical strict
word molecule for the returned actual regular history, not arbitrary data
identified by a cardinality or a supplied reduction-existence premise.

Only the terminal noncollision required by the original-trajectory
constructor is used. No strict time-domain, noGrid, contact-matching,
oracle identification, all-width or all-time collision exclusion, flow
measurability, first-band repair or numbered-result closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- Actual SAME-rule uniqueness transfers both finite history and endpoint
noncollision from the guarded selection, then the canonical constructor
provides the full reduction of the competing ORIGINAL trajectory. -/
private theorem canonicalOriginalGridReduction_of_sameRule_unique
    {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N}
    (certificate selected : ModifiedDynamicsCertificate epsilon Pro initial)
    (wellDefined : ModifiedDynamicsWellDefinedAt epsilon Pro initial)
    (ell : ℕ) (ellPositive : 1 ≤ ell) (width : PositiveLayerWidth)
    (finiteHistory : (collisionTimesUpTo epsilon selected.trajectory
      ((ell : ℝ≥0) * width.1)).Finite)
    (noTerminal : ¬ CollisionAt epsilon selected.trajectory ((ell : ℝ≥0) * width.1)) :
    ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory ((ell : ℝ≥0) * width.1),
      Nonempty (AssociatedTopologicalReduction
        (regular.strictPastCollisionWordMoleculeData ell ellPositive width le_rfl)
        epsilon certificate.trajectory width.1) := by
  obtain ⟨reference, identifies⟩ := wellDefined
  have sameTrajectory : certificate.trajectory = selected.trajectory :=
    (identifies certificate).trans (identifies selected).symm
  have actualFinite : (collisionTimesUpTo epsilon certificate.trajectory
      ((ell : ℝ≥0) * width.1)).Finite := by
    rw [sameTrajectory]
    exact finiteHistory
  have actualNoTerminal : ¬ CollisionAt epsilon certificate.trajectory
      ((ell : ℝ≥0) * width.1) := by
    rw [sameTrajectory]
    exact noTerminal
  let regular : RegularTrajectoryOn epsilon certificate.trajectory ((ell : ℝ≥0) * width.1) :=
    ⟨certificate.admissible, actualFinite⟩
  exact ⟨regular, ⟨certificate.strictPastCollisionWordOriginalReduction
    regular ell ellPositive width rfl actualNoTerminal⟩⟩

namespace Proposition45AlexanderAERegularityInput

/-- ONE initial AE set works for both dynamics, ALL their SAME-rule
certificates, and ALL positive natural indices of this fixed width.
The original trajectory and literal canonical molecule are retained. -/
theorem ae_allCertificates_allPositiveGrid_originalCanonicalReduction
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context)
    (width : PositiveLayerWidth) :
    ∀ᵐ initial : Configuration d N ∂volume,
      (∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (ell : ℕ) (ellPositive : 1 ≤ ell),
        ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory ((ell : ℝ≥0) * width.1),
          Nonempty (AssociatedTopologicalReduction
            (regular.strictPastCollisionWordMoleculeData ell ellPositive width le_rfl)
            epsilon certificate.trajectory width.1)) ∧
      (∀ (certificate : Definition43TruncatedDynamicsCertificate reading context initial)
        (ell : ℕ) (ellPositive : 1 ≤ ell),
        ∃ regular : RegularTrajectoryOn epsilon certificate.trajectory ((ell : ℝ≥0) * width.1),
          Nonempty (AssociatedTopologicalReduction
            (regular.strictPastCollisionWordMoleculeData ell ellPositive width le_rfl)
            epsilon certificate.trajectory width.1)) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp input.exceptional_null,
    input.ae_allNatGrid_noCollision width.1] with initial outside noGrid
  constructor
  · intro certificate ell ellPositive
    exact canonicalOriginalGridReduction_of_sameRule_unique
      certificate (input.extendedCertificate initial outside)
      (input.extended_wellDefined_off_exceptional initial outside)
      ell ellPositive width
      (input.extended_finiteCollisions_off_exceptional initial outside ((ell : ℝ≥0) * width.1))
      (noGrid outside ell).1
  · intro certificate ell ellPositive
    exact canonicalOriginalGridReduction_of_sameRule_unique
      certificate (input.truncatedCertificate initial outside)
      (input.truncated_wellDefined_off_exceptional initial outside)
      ell ellPositive width
      (input.truncated_finiteCollisions_off_exceptional initial outside ((ell : ℝ≥0) * width.1))
      (noGrid outside ell).2

end Proposition45AlexanderAERegularityInput

end

end Boltzmann.HardSphere
