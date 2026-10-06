module

public import Boltzmann.HardSphere.ModifiedAEBackwardNullPreservation
public import Boltzmann.HardSphere.UniformInitialCollisionExclusion

/-!
# Fixed-query absence of contact for all extensions of an actual history

Locked source: arXiv:2408.07818v3, Definition 3.7, Definition 3.15,
Remark 3.16, Footnote 6 and the complete Proposition 4.5 proof in
Appendix A, printed pages 27--30 and 186--188.

The genuine finite-word backward-null theorem pulls the physical
contact-boundary exclusion through the actual selected query map,
WITHOUT assuming that map measurable. At each fixed query, ONE initial
AE set therefore excludes radius contact simultaneously on all physical
particle pairs. Every raw trajectory with that SAME query state has no
collision there, regardless of its future outgoing germ. In particular,
this holds for every extension of the SAME closed actual history.

This removes the fixed-terminal collision ambiguity for all such
extensions on a genuine full-measure initial set. It is not an all-times
contact exclusion, a history reconstruction, an oracle soundness theorem,
a T-measurability result or an integral law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- At each fixed query, the actual raw state has no positive-radius
contact on ANY physical pair almost everywhere, without measurability. -/
theorem ae_flowMap_allPairs_noContact_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ first second : Fin M.lineCount,
        dist (Boltzmann.position (realization.flowMap query initial first))
          (Boltzmann.position (realization.flowMap query initial second)) ≠ epsilon :=
  (realization.tendsto_ae_flowMap_of_finiteCollisions hd he query finiteHistory)
    (ae_initialConfiguration_noContact (d := d) (N := M.lineCount) he)

/-- ONE initial AE set excludes query-time collision for EVERY raw
trajectory with the actual selected query state. No admissibility or
outgoing-germ agreement is needed, since contact itself is absent. -/
theorem ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ gamma : RawTrajectory d M.lineCount,
        gamma query = realization.flowMap query initial → ¬ CollisionAt epsilon gamma query := by
  filter_upwards [realization.ae_flowMap_allPairs_noContact_of_finiteCollisions
    hd he query finiteHistory] with initial noContact
  intro gamma atQuery collision
  obtain ⟨first, second, normal, pairCollision⟩ := collision
  have contact := contactAtNormal_dist he.le pairCollision.precollisional.2.1
  rw [atQuery] at contact
  exact noContact first second contact

/-- All extensions of the SAME closed actual history avoid a terminal
collision on one initial AE set at this fixed query. The endpoint belongs
to the prefix, so its physical state is literally shared. -/
theorem ae_allClosedHistoryExtensions_noTerminalCollision_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ gamma : RawTrajectory d M.lineCount,
        TrajectoryPrefixEquivalent query gamma (fun time => realization.flowMap time initial) →
          ¬ CollisionAt epsilon gamma query := by
  filter_upwards [realization.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
    hd he query finiteHistory] with initial excludes
  intro gamma history
  exact excludes gamma ((trajectoryPrefixEquivalent_iff.mp history) query le_rfl)

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- The actual T query has no physical pair contact almost everywhere
without the unresolved T-map AE-measurability premise. -/
theorem ae_truncatedAEFlowMap_allPairs_noContact
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ first second : Fin M.lineCount,
        dist (Boltzmann.position (input.truncatedAERealization.flowMap query initial first))
          (Boltzmann.position (input.truncatedAERealization.flowMap query initial second)) ≠ epsilon := by
  exact input.truncatedAERealization.ae_flowMap_allPairs_noContact_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query)

/-- At a FIXED terminal time, every extension of the SAME closed T history
has no terminal collision on one initial AE set. Future extensions cannot
reintroduce an event when the shared physical endpoint has no contact. -/
theorem ae_truncated_allClosedHistoryExtensions_noTerminalCollision
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {tau : ℝ≥0} {Lambda Gamma : ℕ} {reading : Definition43ClusterSizeReading}
    {context : Definition43TruncationContext d M.lineCount epsilon tau Lambda Gamma}
    (input : Proposition45AlexanderAERegularityInput reading context) (query : ℝ≥0) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ gamma : RawTrajectory d M.lineCount,
        TrajectoryPrefixEquivalent query gamma
          (fun time => input.truncatedAERealization.flowMap time initial) →
            ¬ CollisionAt epsilon gamma query := by
  exact input.truncatedAERealization.ae_allClosedHistoryExtensions_noTerminalCollision_of_finiteCollisions
    hd he query (fun initial outside =>
      input.truncated_finiteCollisions_off_exceptional initial outside query)

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
