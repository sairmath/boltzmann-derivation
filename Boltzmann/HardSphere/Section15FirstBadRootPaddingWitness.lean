module

public import Boltzmann.HardSphere.Section15FirstBadRootPaddingData

/-!
# Genuine first-bad history yields the exact rooted exceptional component

Source: arXiv:2408.07818v3, (5.96)--(5.97) and the absolute time domain
(7.5), printed pages 59--60 and 79. Select the first failing prefix of
the SAME finite E history, and use its actual after-event midpoint. The
retained nonempty component keeps its original labels, atoms and clocks.
Only the missing labels in [s] are added as genuine empty root spectators.

Both original badness alternatives are retained. The original component
has at most 2 Lambda particles, its integer rank is at most 2 Gamma, and
root padding preserves that rank exactly while giving at most 3 Lambda
particles. The ambient root bound s <= N is explicit and is separate
from s <= Lambda. Original local clocks are translated by exactly
(outputLayer - 1) tau and satisfy the literal absolute domain (7.5).

The initial noncollision is POINTWISE. No AE law is specialized to an
arbitrary trajectory. The padded object is structural: no E certificate
for its spectator particles, physical reduction indicator, earlier-layer
splice, corrected truncation representative or equation (3.20) is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule
open scoped NNReal

/-- Construct the actual including-event component, exact roots and the
original numerical bounds directly from the genuine bad strict E word. -/
theorem section15ExtendedHistory_first_bad_root_padding
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (noZero : ¬ CollisionAt epsilon certificate.trajectory 0)
    (Lambda Gamma : ℕ) (lambdaPositive : 1 ≤ Lambda) (gammaPositive : 1 ≤ Gamma)
    (s : ℕ) (rootBound : s ≤ Lambda) (ambientRoots : s ≤ N)
    (outputLayer : ℕ) (outputPositive : 1 ≤ outputLayer)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let early := regular.section15AfterEventRegular index
      let earlyBound : regular.section15AfterEventQuery index ≤ ((1 : ℕ) : ℝ≥0) * tau.1 :=
        by simpa only [Nat.cast_one, one_mul] using (regular.section15AfterEventQuery_lt_query index).le.trans localBound
      let component := regular.section15FirstBadRootComponent tau localBound index
      let padded := section15RootPadding component outputLayer (paperParticleLabelSet s)
        (regular.section15FirstBadRootComponent_noLinks tau localBound index)
      regular.strictPastCollisionTime index < regular.section15AfterEventQuery index ∧
      regular.section15AfterEventQuery index < query ∧
      ¬ CollisionAt epsilon certificate.trajectory (regular.section15AfterEventQuery index) ∧
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps Lambda Gamma) ∧
      Nonempty component.data.incidence.Atom ∧
      component.data.incidence.particleLineNumber ≤ 2 * Lambda ∧
      padded.data.incidence.recollisionNumber padded.wellFormed.bondOrientation Finset.univ =
        component.data.incidence.recollisionNumber component.wellFormed.bondOrientation Finset.univ ∧
      padded.data.incidence.recollisionNumber padded.wellFormed.bondOrientation Finset.univ ≤
        2 * (Gamma : ℤ) ∧
      (Lambda < component.data.incidence.particleLineNumber ∨
        (Gamma : ℤ) < component.data.incidence.recollisionNumber
          component.wellFormed.bondOrientation Finset.univ) ∧
      padded.labels.rootLabelSet padded.data.layers = paperParticleLabelSet s ∧
      padded.labels.labelSet = paperParticleLabelSet s ∪ component.labels.labelSet ∧
      padded.labels.labelSet ⊆ paperParticleLabelSet N ∧
      padded.data.incidence.particleLineNumber ≤ 3 * Lambda ∧
      padded.data.incidence.atomCount = component.data.incidence.atomCount ∧
      padded.data.incidence.lineCount = component.data.incidence.lineCount +
        (paperParticleLabelSet s \ component.labels.labelSet).card ∧
      padded.data.layers.bounds.ellLo = outputLayer ∧
      padded.data.layers.bounds.ellHi = outputLayer ∧
      1 ≤ padded.data.layers.bounds.ellLo ∧
      (fun atom => ((outputLayer : ℝ) - 1) * (tau.1 : ℝ) +
        (early.section15ActualRootPaddingLocalTime 1 le_rfl tau earlyBound
          (regular.strictPastCollisionOrderedPair index).1.1 outputLayer s atom : ℝ)) ∈
        definition73RealAssociatedTimeDomain padded.data.layers tau := by
  obtain ⟨index, _before, _collision, prior, bounds⟩ :=
    section15ExtendedHistory_first_bad_prefix certificate regular Lambda Gamma
      lambdaPositive gammaPositive bad
  let component := regular.section15FirstBadRootComponent tau localBound index
  let noLinks := regular.section15FirstBadRootComponent_noLinks tau localBound index
  let padded := section15RootPadding component outputLayer (paperParticleLabelSet s) noLinks
  have componentSize := regular.section15FirstBadWordCuttingData_particle_count
    1 le_rfl tau (by simpa only [Nat.cast_one, one_mul] using localBound) index
  have componentRank := regular.section15FirstBadWordCuttingData_recollision
    1 le_rfl tau (by simpa only [Nat.cast_one, one_mul] using localBound) index
  change component.data.incidence.particleLineNumber = _ at componentSize
  change component.data.incidence.recollisionNumber component.wellFormed.bondOrientation Finset.univ = _
    at componentRank
  dsimp only at bounds
  rw [← componentSize, ← componentRank] at bounds
  have rank := section15RootPadding_recollision component outputLayer (paperParticleLabelSet s) noLinks
  have counts := section15RootPadding_raw_counts component outputLayer (paperParticleLabelSet s) noLinks
  refine ⟨index, (regular.section15AfterEventQuery_bounds index).1,
    regular.section15AfterEventQuery_lt_query index, regular.section15AfterEventQuery_noCollision index,
    prior, regular.section15FirstBadRootComponent_nonempty tau localBound index,
    bounds.1, rank, rank.trans_le bounds.2.1, bounds.2.2,
    section15RootPadding_paper_roots component outputLayer noLinks s,
    section15RootPadding_labelSet component outputLayer (paperParticleLabelSet s) noLinks,
    ?_, section15RootPadding_paper_particle_count_le component outputLayer noLinks s Lambda rootBound bounds.1,
    counts.1, counts.2.1, rfl, rfl, outputPositive, ?_⟩
  · exact section15WordComponentRootPadding_labels_subset _ _ _ _ _ _ _ _ outputLayer s ambientRoots
  · exact (regular.section15AfterEventRegular index).section15ActualRootPaddingAbsoluteTime_mem_domain
      1 le_rfl tau _ ((regular.section15AfterEventQuery_lt_query index).le.trans localBound) noZero
      (regular.strictPastCollisionOrderedPair index).1.1 outputLayer s

end
end Boltzmann.HardSphere
