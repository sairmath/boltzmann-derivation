import Boltzmann.HardSphere.HistoryOracleFirstLayerObstruction
import Boltzmann.Molecule.Definition73HeadOnCollisionExample

/-!
# An inhabited first-band obstruction to the current reduction oracle

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, Footnote 6, and Definition 4.3, printed pages 27--30 and 35.
This audits the CURRENT implementation, not the consistency of the paper.

The existing explicit head-on phases give a genuine admissible two-particle
trajectory with a strict collision at tau/4. Its history at tau/2 contains
that collision STRICTLY in the past, for every positive tau and diameter
and every paper dimension. No colliding-trajectory existence, geometric
contact, velocity jump or topological reduction is assumed.

The current Footnote-6 layer-index/zero-view convention therefore makes
semantic soundness impossible for EVERY supplied two-particle unresolved
oracle. This strengthens the conditional first-band obstruction using an
actual constructed witness. It does not assert that the arbitrary
unresolved oracle type itself is empty. Neither the first-band convention
nor the distinct terminal-germ issue is repaired here.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-- The existing head-on construction realizes an actual strict-past
collision inside the first layer band, with no geometric premise. -/
theorem exists_admissible_firstBandCollision
    {d : ℕ} (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    (tau : ℝ≥0) (positive : 0 < tau) :
    ∃ gamma : RawTrajectory d 2,
      AdmissibleTrajectory epsilon gamma ∧
        CollisionAt epsilon gamma (tau / 4) ∧
          tau / 4 < tau / 2 ∧ tau / 2 < tau := by
  let time : ℝ≥0 := tau / 4
  let incoming := definition73HeadOnIncoming dimension epsilon time
  have contact := definition73HeadOnIncoming_contact dimension diameter time
  refine ⟨definition73OneCollisionTrajectory epsilon incoming time,
    admissibleTrajectory_definition73OneCollisionTrajectory
      diameter incoming time contact.1 contact.2, ?_, ?_, ?_⟩
  · exact ⟨0, 1, definition73ContactNormal epsilon ((time : ℝ), incoming),
      collisionAtPair_definition73OneCollisionTrajectory
        diameter incoming time contact.1 contact.2⟩
  · exact div_lt_div_of_pos_left positive (by norm_num) (by norm_num)
  · exact div_lt_self positive (by norm_num)

/-- No supplied CURRENT two-particle oracle is semantically sound:
an explicit head-on history contradicts its forced zero-layer view. -/
theorem not_definition43ReductionRelationSemanticallySound_twoParticles
    {d : ℕ} (dimension : 2 ≤ d) {epsilon : ℝ} (diameter : 0 < epsilon)
    {tau : ℝ≥0} (positive : 0 < tau)
    (oracle : SemanticallyUnresolvedUniqueCMoleculePrefixReductionOracle
      d 2 epsilon tau) :
    ¬ Definition43ReductionRelationSemanticallySound oracle := by
  obtain ⟨gamma, admissible, collision, before, beforeTau⟩ :=
    exists_admissible_firstBandCollision dimension diameter tau positive
  exact not_definition43ReductionRelationSemanticallySound_of_firstBandCollision
    oracle admissible before beforeTau collision

end

end Boltzmann.HardSphere
