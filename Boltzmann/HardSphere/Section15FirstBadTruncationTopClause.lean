module

public import Boltzmann.HardSphere.Section15FirstBadRootPaddingData
public import Boltzmann.Molecule.Section15WordComponentTopClause

/-!
# A genuine first-bad E history constructs the exceptional top clause

Source: arXiv:2408.07818v3, (5.96)--(5.97), Definition 3.20(4).
The index is selected from the same original finite E collision word.
Its after-event component contains the original selected collision, and
its actual labeled root padding satisfies all of the top clause, with
the exact root fiber [s] and original constants. No connectivity or
empty-line condition is supplied by the caller.

This is a pointwise statement about the supplied physical certificate.
It does not apply an AE input to arbitrary trajectories, and does not
assert the full multi-layer truncation class or an indicator estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Classical Boltzmann.Molecule MoleculeData
open scoped NNReal

/-- The actual first-bad component supplies the structural premises of
the complete top clause; only its original numerical bounds remain. -/
theorem RegularTrajectoryOn.section15FirstBadRootPadding_truncationTopClause
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (index : Fin regular.strictPastCollisionCount)
    (parameters : Definition320Parameters) (s : ℕ)
    (rootBound : s ≤ parameters.clusterCap parameters.ell)
    (particles : (regular.section15FirstBadRootComponent tau localBound index).data.incidence.particleLineNumber ≤
      2 * parameters.clusterCap parameters.ell)
    (rank : (regular.section15FirstBadRootComponent tau localBound index).data.incidence.recollisionNumber
      (regular.section15FirstBadRootComponent tau localBound index).wellFormed.bondOrientation Finset.univ ≤
        (2 * parameters.recollisionCap : ℕ))
    (bad : parameters.clusterCap parameters.ell <
        (regular.section15FirstBadRootComponent tau localBound index).data.incidence.particleLineNumber ∨
      (parameters.recollisionCap : ℤ) <
        (regular.section15FirstBadRootComponent tau localBound index).data.incidence.recollisionNumber
          (regular.section15FirstBadRootComponent tau localBound index).wellFormed.bondOrientation Finset.univ) :
    let padded := section15RootPadding (regular.section15FirstBadRootComponent tau localBound index)
      parameters.ell (paperParticleLabelSet s)
      (regular.section15FirstBadRootComponent_noLinks tau localBound index)
    Definition320TruncationTopClause parameters padded.data padded.wellFormed := by
  apply section15WordComponentRootPadding_truncationTopClause
  · exact regular.section15FirstBadRootComponent_nonempty tau localBound index
  · exact rootBound
  · exact particles
  · exact rank
  · exact bad

/-- A bad actual E word produces an actual padded molecule satisfying
Definition 3.20(4)'s whole top clause in the precise [s] root fiber. -/
theorem section15ExtendedHistory_first_bad_truncationTopClause
    {d N : ℕ} {epsilon : ℝ} {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (tau : PositiveLayerWidth) (localBound : query ≤ tau.1)
    (parameters : Definition320Parameters)
    (lambdaPositive : 1 ≤ parameters.clusterCap parameters.ell)
    (gammaPositive : 1 ≤ parameters.recollisionCap)
    (s : ℕ) (rootBound : s ≤ parameters.clusterCap parameters.ell)
    (bad : ¬ (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      (parameters.clusterCap parameters.ell) parameters.recollisionCap) :
    ∃ index : Fin regular.strictPastCollisionCount,
      let component := regular.section15FirstBadRootComponent tau localBound index
      let padded := section15RootPadding component parameters.ell (paperParticleLabelSet s)
        (regular.section15FirstBadRootComponent_noLinks tau localBound index)
      (∀ earlier ≤ index.val, (orderedPhysicalCollisionWordGraph
        (regular.strictPastCollisionOrderedPairs.take earlier)).Section15ComponentCaps
          (parameters.clusterCap parameters.ell) parameters.recollisionCap) ∧
      Definition320TruncationTopClause parameters padded.data padded.wellFormed ∧
      padded.labels.rootLabelSet padded.data.layers = paperParticleLabelSet s := by
  obtain ⟨index, _before, _collision, prior, bounds⟩ :=
    section15ExtendedHistory_first_bad_prefix certificate regular
      (parameters.clusterCap parameters.ell) parameters.recollisionCap
      lambdaPositive gammaPositive bad
  let component := regular.section15FirstBadRootComponent tau localBound index
  have size := regular.section15FirstBadWordCuttingData_particle_count 1 le_rfl tau
    (by simpa only [Nat.cast_one, one_mul] using localBound) index
  have rank := regular.section15FirstBadWordCuttingData_recollision 1 le_rfl tau
    (by simpa only [Nat.cast_one, one_mul] using localBound) index
  change component.data.incidence.particleLineNumber = _ at size
  change component.data.incidence.recollisionNumber component.wellFormed.bondOrientation Finset.univ = _
    at rank
  dsimp only at bounds
  rw [← size, ← rank] at bounds
  refine ⟨index, prior, ?_, section15RootPadding_paper_roots _ _ _ _⟩
  apply regular.section15FirstBadRootPadding_truncationTopClause tau localBound index
    parameters s rootBound bounds.1
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using bounds.2.1
  · exact bounds.2.2

end
end Boltzmann.HardSphere
