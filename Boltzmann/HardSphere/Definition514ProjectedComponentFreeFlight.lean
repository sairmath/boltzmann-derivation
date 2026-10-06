module

public import Boltzmann.HardSphere.Definition514ProjectedTrajectory
public import Boltzmann.HardSphere.Definition514NoCrossComponentCollisions

/-!
# Collision participation and free flight on projected components

The projected-trajectory module proves that every actual component projection of a genuine
molecule-prescribed certificate is admissible.  Here collision participation
of each projected particle is shown equivalent to participation of its exact
embedded ambient particle.  The global certificate's equation-(1.3) clause
therefore restricts to every component, both pointwise and on collision-free
open intervals.

The result concerns the actual projections of one supplied global
certificate.  It does not construct an independently selected local oracle,
local modified-dynamics certificate, flow equivalence, or Penrose operator.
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

/-- The time-zero value of the projected trajectory is the direct restriction
of the certified ambient initial configuration. -/
theorem definition514ProjectedComponentTrajectory_zero
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory 0 =
      fun i => z0 (definition514ComponentIndexEmbedding M Hprev ambientLabels
        part componentLabels i) := by
  funext i
  rw [definition514ProjectedComponentTrajectory, certificate.initial]

/-- Each actual component projection of a genuine molecule-prescribed
certificate is an admissible trajectory on its exact component carrier. -/
theorem definition514ProjectedComponentTrajectory_admissible
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    AdmissibleTrajectory epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) := by
  let projected := definition514ProjectedComponentTrajectory M Hprev ambientLabels
    part componentLabels certificate.trajectory
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact certificate.admissible.piecewiseAffine (embedding i)
  · intro i
    exact certificate.admissible.positionContinuous (embedding i)
  · intro i terminal
    exact certificate.admissible.velocityLeftContinuous (embedding i) terminal
  · apply certificate.admissible.discontinuityTimesDiscrete.mono
    rintro terminal ⟨i, hi⟩
    exact ⟨embedding i,
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels certificate.trajectory i terminal).mp hi⟩
  · intro terminal hterminal
    obtain ⟨localIndex, hlocal⟩ := hterminal
    have hglobalLocal : VelocityDiscontinuousAt certificate.trajectory
        (embedding localIndex) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels certificate.trajectory localIndex
          terminal).mp hlocal
    have hambientTime : terminal ∈
        velocityDiscontinuityTimes certificate.trajectory :=
      ⟨embedding localIndex, hglobalLocal⟩
    obtain ⟨i, j, omega, hcollision⟩ :=
      certificate.admissible.collisionLaw hambientTime
    obtain ⟨collisionPart, firstLine, secondLine, hfirst, hsecond, _⟩ :=
      definition514CollisionAtPair_internal_to_component M Hprev context
        ambientLabels z0 certificate terminal i j omega hcollision
    have hlocalEndpoint : embedding localIndex = i ∨ embedding localIndex = j :=
      (hcollision.discontinuities.only (embedding localIndex)).mp hglobalLocal
    have hparts : collisionPart = part := by
      rcases hlocalEndpoint with hfirstEndpoint | hsecondEndpoint
      · change ambientLabels
          (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm localIndex)) = i at hfirstEndpoint
        exact congrArg Sigma.fst
          ((definition514ComponentLinesEquiv M Hprev).injective
            (ambientLabels.injective (hfirst.trans hfirstEndpoint.symm)))
      · change ambientLabels
          (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm localIndex)) = j at hsecondEndpoint
        exact congrArg Sigma.fst
          ((definition514ComponentLinesEquiv M Hprev).injective
            (ambientLabels.injective (hsecond.trans hsecondEndpoint.symm)))
    subst collisionPart
    let first := componentLabels firstLine
    let second := componentLabels secondLine
    refine ⟨first, second, omega, ?_⟩
    have hglobalComponent : CollisionAtPair epsilon certificate.trajectory terminal
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part firstLine))
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part secondLine))
        omega := by
      simpa only [hfirst, hsecond] using hcollision
    apply definition514CollisionAtPair_restrict_component M Hprev ambientLabels
      part componentLabels certificate.trajectory terminal first second omega
    dsimp only [first, second]
    change CollisionAtPair epsilon certificate.trajectory terminal
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels firstLine))))
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels secondLine)))) omega
    simpa only [Equiv.symm_apply_apply] using hglobalComponent

/-- A particle collides in the projected component trajectory exactly when
its explicitly embedded ambient particle collides in the global certificate. -/
theorem definition514ProjectedComponentParticleCollisionAt_iff
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (i : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (terminal : ℝ≥0) :
    ParticleCollisionAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory) i terminal ↔
      ParticleCollisionAt epsilon certificate.trajectory
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels i) terminal := by
  let projected := definition514ProjectedComponentTrajectory M Hprev ambientLabels
    part componentLabels certificate.trajectory
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  constructor
  · rintro ⟨j, omega, hlocal⟩
    have hglobalDiscontinuous : VelocityDiscontinuousAt certificate.trajectory
        (embedding i) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels certificate.trajectory i terminal).mp
          hlocal.discontinuities.first
    obtain ⟨first, second, nu, hglobal⟩ := certificate.admissible.collisionLaw
      ⟨embedding i, hglobalDiscontinuous⟩
    rcases (hglobal.discontinuities.only (embedding i)).mp
        hglobalDiscontinuous with hfirst | hsecond
    · rw [hfirst]
      exact hglobal.firstParticleCollisionAt
    · rw [hsecond]
      exact hglobal.secondParticleCollisionAt
  · rintro ⟨j, omega, hglobal⟩
    obtain ⟨collisionPart, firstLine, secondLine, hfirst, hsecond, _⟩ :=
      definition514CollisionAtPair_internal_to_component M Hprev context
        ambientLabels z0 certificate terminal (embedding i) j omega hglobal
    have hparts : collisionPart = part := by
      change ambientLabels
        (definition514ComponentLineEmbedding M Hprev collisionPart firstLine) =
          ambientLabels (definition514ComponentLineEmbedding M Hprev part
            (componentLabels.symm i)) at hfirst
      exact congrArg Sigma.fst
        ((definition514ComponentLinesEquiv M Hprev).injective
          (ambientLabels.injective hfirst))
    subst collisionPart
    let second := componentLabels secondLine
    refine ⟨second, omega, ?_⟩
    apply definition514CollisionAtPair_restrict_component M Hprev ambientLabels
      part componentLabels certificate.trajectory terminal i second omega
    dsimp only [second]
    change CollisionAtPair epsilon certificate.trajectory terminal
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels i)
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels secondLine)))) omega
    rw [Equiv.symm_apply_apply, hsecond]
    exact hglobal

/-- The same exact participation equivalence in Definition 1.1's original
collision predicate, derived through admissibility on both trajectories. -/
theorem definition514ProjectedComponentOriginalParticleCollisionAt_iff
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (i : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (terminal : ℝ≥0) :
    OriginalParticleCollisionAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory) i terminal ↔
      OriginalParticleCollisionAt epsilon certificate.trajectory
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels i) terminal := by
  rw [← (definition514ProjectedComponentTrajectory_admissible M Hprev context
    ambientLabels z0 certificate part componentLabels).particleCollisionAt_iff_originalParticleCollisionAt]
  rw [← certificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt]
  exact definition514ProjectedComponentParticleCollisionAt_iff M Hprev context
    ambientLabels z0 certificate part componentLabels i terminal

/-- Equation (1.3) of the genuine global certificate restricts pointwise to
the exact projected trajectory of every actual component. -/
theorem definition514ProjectedComponentOriginalFreeFlightTrajectory
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    OriginalFreeFlightTrajectory epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) := by
  intro i terminal hlocal
  have hglobal : ¬ OriginalParticleCollisionAt epsilon certificate.trajectory
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels i) terminal := by
    intro hcollision
    exact hlocal
      ((definition514ProjectedComponentOriginalParticleCollisionAt_iff M Hprev
        context ambientLabels z0 certificate part componentLabels i terminal).mpr
          hcollision)
  have hfree := certificate.originalFreeFlightTrajectory
    (definition514ComponentIndexEmbedding M Hprev ambientLabels part
      componentLabels i) terminal hglobal
  exact hfree

/-- The projected component follows the exact affine free-flight formula on
every open interval containing no collision of the selected local particle. -/
theorem definition514ProjectedComponentIntervalFreeFlightTrajectory
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    OriginalIntervalFreeFlightTrajectory epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) :=
  (definition514ProjectedComponentOriginalFreeFlightTrajectory M Hprev context
    ambientLabels z0 certificate part componentLabels).intervalFreeFlight

end

end Boltzmann.HardSphere
