module

public import Boltzmann.HardSphere.AlexanderScatteringFreeEndcaps
public import Boltzmann.HardSphere.AlexanderFiniteWindowEvaluationTopology
public import Boltzmann.HardSphere.AlexanderFreeQuotientTopology

/-!
# Open two-ended scattering neighborhoods in the genuine quotient

Actual free-tail cells have singleton elastic-gluing fibers. Their images
are therefore open in the unchanged ordinary collision quotient. The
PROVED continuous finite-window evaluation pulls back these two open
cells at the exact negative and positive endpoints. This yields an open
neighborhood defined by actual local physical evaluations, not preimages
under a merely AE-measurable global representative.

The countable union below retains a positive integer horizon. Its physical
completion and conull coverage are separate results. No invariant carrier,
nonsimultaneity, raw-phase openness or closed-null complement is asserted
by the topological definitions here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal

/-- The actual quotient image of the nondegenerate whole-future cell. -/
def alexanderFutureTailQuotientDomain (d N : ℕ) {ε : ℝ} (positive : 0 < ε) :
    Set (AlexanderCollisionQuotient d N ε positive) :=
  alexanderFreeQuotientImage positive (alexanderNondegenerateFreeTailDomain d N ε)

/-- The actual quotient image of the reversed-velocity geometric past
cell. Only free geometry is reversed, not incoming collision values. -/
def alexanderPastTailQuotientDomain (d N : ℕ) {ε : ℝ} (positive : 0 < ε) :
    Set (AlexanderCollisionQuotient d N ε positive) :=
  alexanderFreeQuotientImage positive
    (reverseConfigurationVelocities ⁻¹' alexanderNondegenerateFreeTailDomain d N ε)

private theorem pastTail_subset_zeroChronology
    {d N : ℕ} {ε : ℝ} :
    reverseConfigurationVelocities ⁻¹' alexanderNondegenerateFreeTailDomain d N ε ⊆
      originalZeroCollisionChronologyDomain d N ε 0 := by
  intro Z member
  apply mem_originalZeroCollisionChronologyDomain_zero_iff.mpr
  intro i j different
  simpa only [configurationFreeTransport, freeTransport_zero] using
    alexander_strictFree_of_reversedTail member (show (0 : ℝ) ≤ 0 from le_rfl) i j different

/-- A future-tail class has exactly its literal free representative;
this membership equivalence holds for ANY ordinary representative. -/
theorem mem_alexanderFutureTailQuotientDomain_iff
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    alexanderCollisionQuotientMk positive z ∈ alexanderFutureTailQuotientDomain d N positive ↔
      z.1.1 ∈ alexanderNondegenerateFreeTailDomain d N ε := by
  change z ∈ alexanderCollisionQuotientMk positive ⁻¹'
    alexanderFreeQuotientImage positive (alexanderNondegenerateFreeTailDomain d N ε) ↔ _
  rw [preimage_alexanderFreeQuotientImage_of_subset_strictSeparation positive
    (alexanderNondegenerateFreeTailDomain_subset_zeroChronology 0)]
  rfl

/-- The past cell has the same exact singleton-fiber property, with
velocity reversal preserved explicitly in the physical conclusion. -/
theorem mem_alexanderPastTailQuotientDomain_iff
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    alexanderCollisionQuotientMk positive z ∈ alexanderPastTailQuotientDomain d N positive ↔
      reverseConfigurationVelocities z.1.1 ∈ alexanderNondegenerateFreeTailDomain d N ε := by
  change z ∈ alexanderCollisionQuotientMk positive ⁻¹'
    alexanderFreeQuotientImage positive
      (reverseConfigurationVelocities ⁻¹' alexanderNondegenerateFreeTailDomain d N ε) ↔ _
  rw [preimage_alexanderFreeQuotientImage_of_subset_strictSeparation positive
    pastTail_subset_zeroChronology]
  rfl

/-- Future-tail openness is transported through the genuine saturated
free locus, not assumed for the quotient projection on arbitrary sets. -/
theorem isOpen_alexanderFutureTailQuotientDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    IsOpen (alexanderFutureTailQuotientDomain d N positive) :=
  isOpen_alexanderFreeQuotientImage positive
    (alexanderNondegenerateFreeTailDomain_subset_zeroChronology 0)
    (isOpen_alexanderNondegenerateFreeTailDomain d N positive.le)

/-- The reversed geometric past cell is open in the SAME quotient. -/
theorem isOpen_alexanderPastTailQuotientDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    IsOpen (alexanderPastTailQuotientDomain d N positive) :=
  isOpen_alexanderFreeQuotientImage positive pastTail_subset_zeroChronology
    ((isOpen_alexanderNondegenerateFreeTailDomain d N positive.le).preimage
      (contDiff_reverseConfigurationVelocities d N).continuous)

/-- Exact two-ended scattering conditions on the full physical finite
window. The source subtype and both opposite endpoint evaluations remain
explicit; no selected whole-real trajectory occurs in the definition. -/
def alexanderScatteringWindowDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (T : ℝ≥0) :
    Set (AlexanderCollisionQuotient d N ε positive) :=
  (Subtype.val : alexanderOrdinaryFiniteWindowDomain d N positive T →
    AlexanderCollisionQuotient d N ε positive) ''
      {q | alexanderFiniteWindowEvaluation dimension positive T (T : ℝ)
          ⟨neg_le_self T.property, le_rfl⟩ q ∈ alexanderFutureTailQuotientDomain d N positive ∧
        alexanderFiniteWindowEvaluation dimension positive T (-(T : ℝ))
          ⟨le_rfl, neg_le_self T.property⟩ q ∈ alexanderPastTailQuotientDomain d N positive}

/-- Actual finite-window continuity proves openness of the two-ended
neighborhood. The raw AE-measurable representative is not used. -/
theorem isOpen_alexanderScatteringWindowDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) (T : ℝ≥0) :
    IsOpen (alexanderScatteringWindowDomain (N := N) dimension positive T) := by
  apply (isOpen_alexanderOrdinaryFiniteWindowDomain positive T).isOpenEmbedding_subtypeVal.isOpenMap
  exact ((isOpen_alexanderFutureTailQuotientDomain positive).preimage
    (continuous_alexanderFiniteWindowEvaluation dimension positive T (T : ℝ)
      ⟨neg_le_self T.property, le_rfl⟩)).inter
    ((isOpen_alexanderPastTailQuotientDomain positive).preimage
      (continuous_alexanderFiniteWindowEvaluation dimension positive T (-(T : ℝ))
        ⟨le_rfl, neg_le_self T.property⟩))

/-- A countable union of the actual two-ended windows with a strictly
positive integer horizon. No zero-length completion is silently used. -/
def alexanderScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    Set (AlexanderCollisionQuotient d N ε positive) :=
  ⋃ (n : ℕ) (_nonzero : 0 < n), alexanderScatteringWindowDomain dimension positive (n : ℝ≥0)

/-- The unchanged union of physical scattering windows is open in the
ordinary collision quotient, including initial collision classes. -/
theorem isOpen_alexanderScatteringQuotientDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsOpen (alexanderScatteringQuotientDomain (N := N) dimension positive) := by
  apply isOpen_iUnion
  intro n
  apply isOpen_iUnion
  intro _nonzero
  exact isOpen_alexanderScatteringWindowDomain dimension positive (n : ℝ≥0)

end Boltzmann.HardSphere
