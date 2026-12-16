module

public import Boltzmann.HardSphere.Definition514ProjectedPairEquivalence

/-!
# A trajectory-relative component certificate for Definition 5.14

For one supplied global molecule-prescribed certificate, define the governing
property on an actual component by pulling each local unordered pair into the
ambient carrier and evaluating the same certified global history.  The exact
pair equivalences then prove every field of a genuine
`ModifiedDynamicsCertificate` for the projected trajectory.

The projected governing property intentionally ignores its local-history
argument: it is a trajectory-relative pullback of the supplied global oracle,
not an independently evaluated molecule-prescribed component oracle.  Thus
the certificate below is an exact intermediate bridge, but it is not the
local-flow identification needed for equation (5.59), the Penrose operator
factorization, or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- The exact restriction of an ambient initial configuration to one actual
component's normalized particle carrier. -/
def definition514ProjectedInitialConfiguration
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount) :
    Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount :=
  fun i => z0 (definition514ComponentIndexEmbedding M Hprev ambientLabels part
    componentLabels i)

/-- Pull the certified global oracle value back along the actual component
pair injection.  The local history argument is deliberately not used; the
global certificate history is the data being projected. -/
def definition514ProjectedGoverningProperty
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    ModifiedGoverningProperty d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount
        epsilon :=
  fun terminal _localHistory pair =>
    moleculePrescribedGoverningProperty context ambientLabels terminal
      (certificate.history terminal)
      (definition514MapComponentPairToAmbient M Hprev ambientLabels part
        componentLabels pair)

/-- The exact collision iff for the projected trajectory under the
trajectory-relative pulled-back governing property. -/
theorem definition514ProjectedPairCollision_iff_enabled
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (terminal : ℝ≥0)
    (pair : DistinctParticlePair
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    ParticlePairCollisionAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory) terminal pair ↔
      ModifiedCollisionEnabledAt
        (definition514ProjectedGoverningProperty M Hprev context ambientLabels
          z0 certificate part componentLabels)
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory)
        (definition514ProjectedComponentTrajectory_admissible M Hprev context
          ambientLabels z0 certificate part componentLabels)
        terminal pair := by
  rw [definition514ProjectedComponentParticlePairCollisionAt_iff M Hprev
    context ambientLabels z0 certificate part componentLabels terminal pair]
  rw [certificate.pairCollision_iff]
  rw [← definition514ProjectedComponentParticlePairPrecollisionalAt_iff
    M Hprev ambientLabels part componentLabels certificate.trajectory terminal
      pair]
  rfl

/-- Every projected actual component trajectory carries a genuine modified
dynamics certificate for the explicit trajectory-relative pulled-back rule. -/
def definition514ProjectedDynamicsCertificate
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    ModifiedDynamicsCertificate epsilon
      (definition514ProjectedGoverningProperty M Hprev context ambientLabels z0
        certificate part componentLabels)
      (definition514ProjectedInitialConfiguration M Hprev ambientLabels part
        componentLabels z0) where
  dimension_at_least_two := certificate.dimension_at_least_two
  diameter_positive := certificate.diameter_positive
  trajectory := definition514ProjectedComponentTrajectory M Hprev ambientLabels
    part componentLabels certificate.trajectory
  admissible := definition514ProjectedComponentTrajectory_admissible M Hprev
    context ambientLabels z0 certificate part componentLabels
  initial := by
    exact definition514ProjectedComponentTrajectory_zero M Hprev context
      ambientLabels z0 certificate part componentLabels
  collision_iff_enabled := by
    intro terminal pair
    exact definition514ProjectedPairCollision_iff_enabled M Hprev context
      ambientLabels z0 certificate part componentLabels terminal pair
  freeFlight := by
    intro i terminal hnotEnabled
    apply definition514ProjectedComponentOriginalFreeFlightTrajectory M Hprev
      context ambientLabels z0 certificate part componentLabels i terminal
    intro hcollision
    have hparticle : ParticleCollisionAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory) i terminal :=
      ((definition514ProjectedComponentTrajectory_admissible M Hprev context
        ambientLabels z0 certificate part componentLabels
        ).particleCollisionAt_iff_originalParticleCollisionAt i terminal).mpr
          hcollision
    rcases hparticle with ⟨j, omega, hpairCollision⟩
    apply hnotEnabled
    refine ⟨j, hpairCollision.precollisional.1, ?_⟩
    exact (definition514ProjectedPairCollision_iff_enabled M Hprev context
      ambientLabels z0 certificate part componentLabels terminal
      (distinctParticlePair i j hpairCollision.precollisional.1)).mp
        ((particlePairCollisionAt_distinctParticlePair_iff
          hpairCollision.precollisional.1).mpr ⟨omega, hpairCollision⟩)

@[simp]
theorem definition514ProjectedDynamicsCertificate_trajectory
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    (definition514ProjectedDynamicsCertificate M Hprev context ambientLabels z0
      certificate part componentLabels).trajectory =
      definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory :=
  rfl

end

end Boltzmann.HardSphere
