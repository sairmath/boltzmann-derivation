module

public import Boltzmann.HardSphere.Definition43HistoryWitnessGateInvariant
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion

/-!
# Fixed-query AE invariance of the existing semantic history gate

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 3.17
with Footnote 6, Definition 4.3 and Appendix A, printed pages 27--30,
35 and 186--188.

At a FIXED query, one initial full-measure set excludes terminal collision
for every extension of the actual selected closed history. Consequently
ALL existing semantic history-reduction witnesses give the same existing
Definition-4.3 gate, including mixed zero/positive witnesses. The original
atom-count and particle-line-count readings remain separate. Both the
ordered presentation and the actual unordered distinct-particle gate are
compared on the SAME particles and thresholds.

The admissible history is supplied AFTER the AE quantifier, together with
literal equality to the selected raw prefix. This does not construct an
admissible history, a reduction witness or a selected candidate. There is
no oracle, full molecule isomorphism, layer-index identification,
selected-map measurability, all-times null set or integral-law claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory
open scoped NNReal

noncomputable section

/-- ONE initial AE set, at a fixed query, compares all existing semantic
history witnesses for every original ordered gate. Every history, witness,
reading, threshold and particle pair is quantified after the AE set. -/
theorem ae_allHistoryReductionWitnesses_orderedClusterGate_iff_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (tau query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ history : AdmissibleHistory d M.lineCount epsilon query,
        history.1 = restrictTrajectory (fun time => realization.flowMap time initial) query →
        ∀ (firstView secondView : Definition43CMoleculePrefixView M.lineCount),
          Definition43HistoryReductionWitness (tau := tau) history firstView →
          Definition43HistoryReductionWitness (tau := tau) history secondView →
          ∀ (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
            (first second : Fin M.lineCount),
            Definition43OrderedClusterGate reading Lambda Gamma firstView first second ↔
              Definition43OrderedClusterGate reading Lambda Gamma secondView first second := by
  filter_upwards [realization.ae_allClosedHistoryExtensions_noTerminalCollision_of_finiteCollisions
    hd he query finiteHistory] with initial excludes
  intro history historyMatches firstView secondView firstWitness secondWitness
    reading Lambda Gamma first second
  have noTerminal : ∀ gamma : RawTrajectory d M.lineCount,
      restrictTrajectory gamma query = history.1 → ¬ CollisionAt epsilon gamma query := by
    intro gamma same
    exact excludes gamma (same.trans historyMatches)
  exact definition43OrderedClusterGate_iff_of_historyReductionWitnesses
    history firstWitness secondWitness noTerminal reading Lambda Gamma first second

/-- The same uniform AE statement holds for the EXISTING unordered gate
on a literal distinct-particle pair, without choosing another pair or
adding an orientation/alignment premise. -/
theorem ae_allHistoryReductionWitnesses_clusterGate_iff_of_finiteCollisions
    {M : RawIncidence} {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d M.lineCount epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro) (tau query : ℝ≥0)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d M.lineCount ∂volume,
      ∀ history : AdmissibleHistory d M.lineCount epsilon query,
        history.1 = restrictTrajectory (fun time => realization.flowMap time initial) query →
        ∀ (firstView secondView : Definition43CMoleculePrefixView M.lineCount),
          Definition43HistoryReductionWitness (tau := tau) history firstView →
          Definition43HistoryReductionWitness (tau := tau) history secondView →
          ∀ (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
            (pair : DistinctParticlePair M.lineCount),
            Definition43ClusterGate reading Lambda Gamma firstView pair ↔
              Definition43ClusterGate reading Lambda Gamma secondView pair := by
  filter_upwards [realization.ae_allHistoryReductionWitnesses_orderedClusterGate_iff_of_finiteCollisions
    hd he tau query finiteHistory] with initial ordered
  intro history historyMatches firstView secondView firstWitness secondWitness
    reading Lambda Gamma pair
  unfold Definition43ClusterGate
  rcases pair with ⟨pair, _different⟩
  dsimp only
  refine Sym2.inductionOn pair ?_
  intro firstParticle secondParticle
  exact ordered history historyMatches firstView secondView firstWitness secondWitness
    reading Lambda Gamma firstParticle secondParticle

end

end Boltzmann.HardSphere.ModifiedDynamicsAERealization
