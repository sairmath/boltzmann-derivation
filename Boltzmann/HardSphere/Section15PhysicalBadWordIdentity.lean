module

public import Boltzmann.HardSphere.Section15PhysicalBadWordSource
public import Boltzmann.HardSphere.Section15ComponentCapsTransport
public import Boltzmann.Molecule.Section15ExtendedWordIdentityAE

/-!
# The measurable E bad domain is exactly actual component-cap failure

Source: Definitions 4.1, 4.6 and Proposition 4.7, with the first-bad-event
construction in (5.96). The literal countable physical-word source is
identified with the SAME actual E history by positionwise unordered event
identity. Equal word length or endpoint output alone would not suffice.

ONE initial AE set precedes all finite E certificates, query times, original
line labelings and caps. Conversely, actual badness gives source membership
pointwise by the actual canonical word, with no AE specialization. Thus the
bad set is a genuine physical event, not a freely chosen error domain.
Its monotonicity in the query follows from actual prefix caps. No molecular
sum, generating-history majorant or equation (3.20) is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

/-- Literal bad-word membership is equivalent to the SAME actual E
component violation on a single uniform initial full-volume set. -/
theorem section15_ae_physicalBadWordSource_iff_actual_bad
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (labels : NormalizedLineLabeling M) (Lambda Gamma : ℕ),
        initial ∈ section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ) ↔
          ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
            Lambda Gamma := by
  filter_upwards [section15_ae_extended_allFiniteQueries_word_unordered (M := M) hd he]
    with initial rigid
  intro certificate query regular labels Lambda Gamma
  constructor
  · rintro ⟨word, source, bad⟩ bounded
    rw [definition73PhysicalOpenGapCollisionWordBranch_source] at source
    have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
        (fun line => initial (labels line)) := by
      funext line
      change Kinetic.freeTransport (-0) (initial (labels line)) = _
      rw [neg_zero, Kinetic.freeTransport_zero]
    change definition73ActualCollisionWordOpenGapGate he word 0 (query : ℝ)
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at source
    rw [chart] at source
    exact bad ((regular.section15_actualWord_caps_iff_of_sameUnordered labels word
      (rigid certificate query regular labels word source) Lambda Gamma).mpr bounded)
  · intro bad
    apply certificate.section15_mem_physicalBadWordSource_of_canonical_bad he labels Lambda Gamma regular
    exact fun bounded => bad ((regular.section15_canonicalWord_caps_iff labels Lambda Gamma).mp bounded)

/-- Relabeling the same physical particles does not alter the literal bad
event on this uniform initial set; no graph cardinality proxy is used. -/
theorem section15_ae_physicalBadWordSource_label_independent
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (query : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory query)
        (first second : NormalizedLineLabeling M) (Lambda Gamma : ℕ),
        initial ∈ section15PhysicalBadWordSource he first Lambda Gamma (query : ℝ) ↔
          initial ∈ section15PhysicalBadWordSource he second Lambda Gamma (query : ℝ) := by
  filter_upwards [section15_ae_physicalBadWordSource_iff_actual_bad (M := M) hd he]
    with initial actual
  intro certificate query regular first second Lambda Gamma
  exact (actual certificate query regular first Lambda Gamma).trans
    (actual certificate query regular second Lambda Gamma).symm

/-- Once a finite original E history is bad, every later query inside
the same certified horizon is bad. The prefix argument retains isolated
particles and repeated collision edges. -/
theorem section15_ae_physicalBadWordSource_monotone_on_finite_history
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (certificate : ExtendedDynamicsCertificate epsilon initial)
        (horizon : ℝ≥0) (_regular : RegularTrajectoryOn epsilon certificate.trajectory horizon)
        (labels : NormalizedLineLabeling M) (Lambda Gamma : ℕ)
        (query : ℝ≥0) (_within : query ≤ horizon),
        initial ∈ section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ) →
          initial ∈ section15PhysicalBadWordSource he labels Lambda Gamma (horizon : ℝ) := by
  filter_upwards [section15_ae_physicalBadWordSource_iff_actual_bad (M := M) hd he]
    with initial actual
  intro certificate horizon regular labels Lambda Gamma query within member
  let earlier := regular.mono within
  have bad := (actual certificate query earlier labels Lambda Gamma).mp member
  apply (actual certificate horizon regular labels Lambda Gamma).mpr
  intro bounded
  apply bad
  rw [earlier.strictPastCollisionOrderedPairs_eq_take_of_le regular within]
  exact section15Word_caps_take_of_caps regular.strictPastCollisionOrderedPairs
    Lambda Gamma bounded earlier.strictPastCollisionCount

end
end Boltzmann.HardSphere.Section15
