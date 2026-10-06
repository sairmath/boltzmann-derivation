module

public import Boltzmann.HardSphere.Section4ActualHistoryGate
public import Boltzmann.HardSphere.CanonicalCollisionWordOriginalReduction
public import Boltzmann.HardSphere.ModifiedAEFixedQueryContactExclusion
public import Boltzmann.HardSphere.ModifiedDynamicsAEFlow

/-!
# The same Section-4 partition view genuinely reduces the original E path AE

Source: arXiv:2408.07818v3, Definitions 3.7--3.8, Definition 4.6
and Proposition 4.5(1),(5), printed pp.27--28 and 35--36.

The Section-4 incoming one-layer view is here realized as a complete
associated reduction of the ORIGINAL certified trajectory whenever that
trajectory has no collision at the terminal horizon. The SAME molecule data
and SAME actual particle labels are retained; no original outgoing germ is
silently equated with an incoming germ.

The finite-history backward-null theorem proves terminal noncollision at
the FIXED horizon almost everywhere, then this original-trajectory reduction
is constructed there. In particular the final incoming partition domain in
Section4ActualAEProposition47 is an AE representative of Definition 4.6's
domain, not a substitute defined by E/T agreement. No all-times or
arbitrary-trajectory AE endpoint exclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {Pro : ModifiedGoverningProperty d N epsilon}
  {initial : Configuration d N} {query : ℝ≥0}
  (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
  (positive : 0 < query)
  (noTerminal : ¬ HardSphere.CollisionAt epsilon certificate.trajectory query)

/-- The SAME actually constructed partition-view data reduce the
ORIGINAL trajectory at its original positive horizon and width. -/
def section4OneLayerOriginalReduction :
    AssociatedTopologicalReduction
      (certificate.section4OneLayerIncomingView regular positive).data
      epsilon certificate.trajectory query :=
  certificate.strictPastCollisionWordOriginalReduction regular 1 (by omega)
    ⟨query, positive⟩ (by simp) noTerminal

set_option maxHeartbeats 800000 in
/-- Transport of maximal pieces preserves the actual owner of each
original particle line, hence the partition view's labels are unchanged. -/
theorem section4OneLayerOriginalReduction_particleLabels :
    (certificate.section4OneLayerOriginalReduction regular positive noTerminal).lineParticleEquiv =
      (certificate.section4OneLayerIncomingView regular positive).particleLabelEquiv := by
  apply Equiv.ext
  intro line
  exact certificate.strictPastCollisionWordOriginalReduction_particle regular 1 (by omega)
    ⟨query, positive⟩ (by simp) noTerminal
      ((certificate.section4OneLayerIncomingView regular positive).data.incidence.maximalOvSegmentOf
        (((certificate.section4OneLayerOriginalReduction regular positive noTerminal).moleculeWellFormed.lineEndWellFormed.bottomEndOf
          line).1))

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate

namespace Boltzmann.HardSphere.ModifiedDynamicsAERealization

open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- At this FIXED positive horizon, almost every selected initial state
has a full reduction of its ORIGINAL trajectory on the SAME partition view
with exactly the SAME physical line labels. -/
theorem section4_ae_originalOneLayerReduction
    {d N : ℕ} (dimensionPositive : 0 < d) {epsilon : ℝ} (diameterPositive : 0 < epsilon)
    {Pro : ModifiedGoverningProperty d N epsilon}
    (realization : ModifiedDynamicsAERealization epsilon Pro)
    (query : ℝ≥0) (positive : 0 < query)
    (finiteHistory : ∀ initial (outside : initial ∉ realization.exceptional),
      (collisionTimesUpTo epsilon (realization.certificate initial outside).trajectory query).Finite) :
    ∀ᵐ initial : Configuration d N ∂volume,
      ∃ outside : initial ∉ realization.exceptional,
        let certificate := realization.certificate initial outside
        let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
          ⟨certificate.admissible, finiteHistory initial outside⟩
        ∃ reduction : AssociatedTopologicalReduction
            (certificate.section4OneLayerIncomingView regular positive).data
            epsilon certificate.trajectory query,
          reduction.lineParticleEquiv =
            (certificate.section4OneLayerIncomingView regular positive).particleLabelEquiv := by
  let raw := physicalCollisionWordRawIncidence
    ([] : List {pair : Fin N × Fin N // pair.1 ≠ pair.2})
  have absent := realization.ae_allTrajectories_noCollisionAt_query_of_finiteCollisions
    (M := raw) dimensionPositive diameterPositive query finiteHistory
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp realization.exceptional_null, absent]
    with initial outside noCollision
  let certificate := realization.certificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, finiteHistory initial outside⟩
  have noTerminal : ¬ HardSphere.CollisionAt epsilon certificate.trajectory query :=
    noCollision certificate.trajectory (realization.flowMap_of_notMem query outside).symm
  exact ⟨outside, certificate.section4OneLayerOriginalReduction regular positive noTerminal,
    certificate.section4OneLayerOriginalReduction_particleLabels regular positive noTerminal⟩

end
end Boltzmann.HardSphere.ModifiedDynamicsAERealization
