module

public import Boltzmann.HardSphere.Section15CausalCapGoodAdmission
public import Boltzmann.Molecule.Section15CausalWordRigidityAE
public import Boltzmann.Molecule.Cutting.Section15BadPrefixSelection

/-!
# Actual E/T agreement through a cap-good original history

Source: arXiv:2408.07818v3, Definitions 4.3 and 4.6, Proposition 4.7,
and the first-bad-prefix construction. On ONE initial full-volume set,
the SAME actual E canonical word is admitted by the causal particle-line
rule whenever its original component caps hold. Uniform causal rigidity
then identifies its complete incoming output with any supplied finite
regular T certificate from that same initial configuration.

Final caps imply agreement at every earlier query. A genuinely bad whole
E word also supplies a first bad event, all earlier caps, and a disabled
next pair. Agreement holds THROUGH that event's incoming value. It is
not extended to an after-event midpoint: E executes the disabled event,
whereas T does not. No terminal-collision exclusion is needed here.

All caps, certificates, finite horizons and original labelings occur after
the single initial AE quantifier. No existence, globally finite arbitrary
trajectory, layered oracle, measurable domain or equation (3.20) is assumed
or asserted. The first-bad selector retains its source positivity premises;
the cap-good agreement itself adds no positivity premise on either cap.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- Every supplied cap-good actual E query has the SAME incoming output
as every supplied finite causal T query from this original initial point. -/
theorem section15_ae_causal_eq_extended_of_caps
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (Lambda Gamma : ℕ) (extended : ExtendedDynamicsCertificate epsilon initial)
        (truncated : ModifiedDynamicsCertificate epsilon
          (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
        (query : ℝ≥0)
        (regularE : RegularTrajectoryOn epsilon extended.trajectory query)
        (_regularT : RegularTrajectoryOn epsilon truncated.trajectory query)
        (_labels : NormalizedLineLabeling M),
        (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section15ComponentCaps
          Lambda Gamma →
        extended.trajectory query = truncated.trajectory query := by
  filter_upwards [section15_ae_causal_allFiniteQueries_word_length_and_output (M := M) hd he]
    with initial rigid
  intro Lambda Gamma extended truncated query regularE regularT labels bounded
  have admitted := extended.section15_canonical_causal_word_gate_of_caps
    Lambda Gamma labels regularE bounded
  have actualE := (extended.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
    labels query regularE).2.1
  have actualT := (rigid .particleLineCount Lambda Gamma truncated query regularT labels
    (regularE.strictPastCanonicalCollisionLineWord labels) admitted).2
  exact (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).injective
    (actualE.symm.trans actualT)

/-- The same initial AE set gives all earlier incoming states when the
original final E word obeys the caps. Prefix caps are derived, not inputs. -/
theorem section15_ae_causal_eq_extended_through_cap_good_horizon
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (Lambda Gamma : ℕ) (extended : ExtendedDynamicsCertificate epsilon initial)
        (truncated : ModifiedDynamicsCertificate epsilon
          (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
        (horizon : ℝ≥0)
        (regularE : RegularTrajectoryOn epsilon extended.trajectory horizon)
        (_regularT : RegularTrajectoryOn epsilon truncated.trajectory horizon)
        (_labels : NormalizedLineLabeling M),
        (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section15ComponentCaps
          Lambda Gamma →
        ∀ query : ℝ≥0, query ≤ horizon →
          extended.trajectory query = truncated.trajectory query := by
  filter_upwards [section15_ae_causal_eq_extended_of_caps (M := M) hd he] with initial agreement
  intro Lambda Gamma extended truncated horizon regularE regularT labels bounded query within
  let earlier := regularE.mono within
  apply agreement Lambda Gamma extended truncated query earlier (regularT.mono within) labels
  rw [earlier.strictPastCollisionOrderedPairs_eq_take_of_le regularE within]
  exact section15Word_caps_take_of_caps regularE.strictPastCollisionOrderedPairs
    Lambda Gamma bounded earlier.strictPastCollisionCount

/-- A genuinely bad actual E word CONSTRUCTS the first disabled event.
All preceding caps and E/T agreement through its incoming state follow;
there is no claim about the post-event state or after-event midpoint. -/
theorem section15_ae_causal_eq_extended_through_first_bad_event
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ (Lambda Gamma : ℕ), 1 ≤ Lambda → 1 ≤ Gamma →
      ∀ (extended : ExtendedDynamicsCertificate epsilon initial)
        (truncated : ModifiedDynamicsCertificate epsilon
          (section15CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
        (horizon : ℝ≥0)
        (regularE : RegularTrajectoryOn epsilon extended.trajectory horizon)
        (_regularT : RegularTrajectoryOn epsilon truncated.trajectory horizon)
        (_labels : NormalizedLineLabeling M),
        ¬ (orderedPhysicalCollisionWordGraph regularE.strictPastCollisionOrderedPairs).Section15ComponentCaps
          Lambda Gamma →
        ∃ index : Fin regularE.strictPastCollisionOrderedPairs.length,
          (∀ earlier ≤ index.val,
            (orderedPhysicalCollisionWordGraph
              (regularE.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
          ¬ Section15UnlayeredGraphGate
            (orderedPhysicalCollisionWordGraph (regularE.strictPastCollisionOrderedPairs.take index.val))
            .particleLineCount Lambda Gamma
            (regularE.strictPastCollisionOrderedPairs.get index).1.1
            (regularE.strictPastCollisionOrderedPairs.get index).1.2 ∧
          ∀ query : ℝ≥0,
            query ≤ regularE.strictPastCollisionTime
              (Fin.cast regularE.strictPastCollisionOrderedPairs_length index) →
            extended.trajectory query = truncated.trajectory query := by
  filter_upwards [section15_ae_causal_eq_extended_through_cap_good_horizon (M := M) hd he]
    with initial agreement
  intro Lambda Gamma lambdaPositive gammaPositive extended truncated horizon regularE regularT labels bad
  obtain ⟨index, earlierCaps, _size, _rank, violation⟩ :=
    section15Word_first_bad_prefix regularE.strictPastCollisionOrderedPairs Lambda Gamma
      lambdaPositive gammaPositive bad
  have postBad : ¬ (orderedPhysicalCollisionWordGraph
      (regularE.strictPastCollisionOrderedPairs.take (index.val + 1))).Section15ComponentCaps Lambda Gamma := by
    intro bounded
    have bound := bounded (regularE.strictPastCollisionOrderedPairs.get index).1.1
    exact violation.elim (fun tooLarge => (not_le_of_gt tooLarge) bound.1)
      (fun tooLarge => (not_le_of_gt tooLarge) bound.2)
  have disabled : ¬ Section15UnlayeredGraphGate
      (orderedPhysicalCollisionWordGraph (regularE.strictPastCollisionOrderedPairs.take index.val))
      .particleLineCount Lambda Gamma
      (regularE.strictPastCollisionOrderedPairs.get index).1.1
      (regularE.strictPastCollisionOrderedPairs.get index).1.2 := by
    intro enabled
    apply postBad
    have prefixEq : regularE.strictPastCollisionOrderedPairs.take (index.val + 1) =
        regularE.strictPastCollisionOrderedPairs.take index.val ++
          [regularE.strictPastCollisionOrderedPairs.get index] :=
      List.take_succ_eq_append_getElem index.isLt
    rw [prefixEq]
    exact (section15Word_caps_append_iff
      (regularE.strictPastCollisionOrderedPairs.take index.val)
      (regularE.strictPastCollisionOrderedPairs.get index) Lambda Gamma).mpr
      ⟨earlierCaps index.val le_rfl, enabled⟩
  refine ⟨index, earlierCaps, disabled, ?_⟩
  let actualIndex := Fin.cast regularE.strictPastCollisionOrderedPairs_length index
  have within := (regularE.strictPastCollisionTime_spec actualIndex).2.le
  let earlier := regularE.mono within
  have bounded : (orderedPhysicalCollisionWordGraph earlier.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma := by
    rw [regularE.section15_strictHistory_at_event_eq_take actualIndex]
    exact earlierCaps index.val le_rfl
  exact agreement Lambda Gamma extended truncated (regularE.strictPastCollisionTime actualIndex)
    earlier (regularT.mono within) labels bounded

end
end Boltzmann.HardSphere
