module

public import Boltzmann.HardSphere.Definition514ProjectedCollisionOccurrenceEmbedding

/-!
# Projected local admissibility on the Definition 5.14 associated horizon

Ambient admissibility on the shifted Definition-3.22 time window restricts to
each literal Definition-5.14 component as soon as ambient collision times are
covered by the projected component trajectories.  The cover is kept exact:
it is the same carrier statement already shown equivalent to surjectivity of
the canonical dependent collision-occurrence embedding.

This transport uses the literal normalized component-index embedding and the
unchanged associated horizon.  It does not assume global admissibility, an
ordinary layer-one topological reduction, a C-molecule specialization, or any
operator/integral factorization.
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

/-- Canonical Definition-5.14 component restrictions preserve the complete
shifted associated-reduction window. -/
theorem definition514Ambient_component_associatedReductionTimeWindow_eq
    (tau : ℝ≥0)
    (part : Option (Definition514SingleRoot M Hprev)) :
    associatedReductionTimeWindow M.1.data tau =
      associatedReductionTimeWindow
        (definition514ComponentPart M Hprev part).data tau := by
  unfold associatedReductionTimeWindow
  rw [definition514Ambient_component_associatedTransportTime_eq M Hprev]

/-- Exact local admissibility obtained from ambient shifted-window
admissibility and the canonical collision cover.  The cover supplies no
regularity by itself; it is used only for the collision-law field. -/
theorem definition514ProjectedComponentTrajectory_admissibleOn_associatedWindow_of_cover
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (ambientAdmissible : AdmissibleTrajectoryOn epsilon trajectory
      (associatedReductionTimeWindow M.1.data layerWidth.1))
    (cover : Definition514ProjectedCollisionOccurrenceCover
      (epsilon := epsilon) M Hprev ambientLabels componentLabels trajectory
        (associatedTransportTime M.1.data layerWidth.1))
    (part : Option (Definition514SingleRoot M Hprev)) :
    AdmissibleTrajectoryOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        (componentLabels part) trajectory)
      (associatedReductionTimeWindow
        (definition514ComponentPart M Hprev part).data layerWidth.1) := by
  rw [← definition514Ambient_component_associatedReductionTimeWindow_eq M
    Hprev layerWidth.1 part]
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part (componentLabels part)
  refine
    { piecewiseAffine := ?_
      positionContinuous := ?_
      velocityLeftContinuous := ?_
      discontinuityTimesDiscrete := ?_
      collisionLaw := ?_ }
  · intro particle
    rcases ambientAdmissible.piecewiseAffine (embedding particle) with
      ⟨breakTimes, hdiscrete, hfree⟩
    refine ⟨breakTimes, hdiscrete, ?_⟩
    intro a b ha hb hab hbreaks
    change ParticleFreeFlightOn trajectory (embedding particle) (Set.Ioo a b)
    exact hfree a b ha hb hab hbreaks
  · intro particle
    change ContinuousOn (trajectoryPosition trajectory (embedding particle))
      (associatedReductionTimeWindow M.1.data layerWidth.1)
    exact ambientAdmissible.positionContinuous (embedding particle)
  · intro particle terminal hterminal
    change ContinuousWithinAt
      (trajectoryVelocity trajectory (embedding particle))
      (associatedReductionTimeWindow M.1.data layerWidth.1 ∩ Set.Iic terminal)
        terminal
    exact ambientAdmissible.velocityLeftContinuous (embedding particle)
      terminal hterminal
  · apply ambientAdmissible.discontinuityTimesDiscrete.mono
    rintro terminal ⟨hdiscontinuous, hterminal⟩
    rcases hdiscontinuous with ⟨particle, hparticle⟩
    refine ⟨⟨embedding particle, ?_⟩, hterminal⟩
    exact (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part (componentLabels part) trajectory particle
        terminal).mp hparticle
  · intro terminal hterminal hdiscontinuous
    rcases hdiscontinuous with ⟨particle, hparticle⟩
    have hambientParticle : VelocityDiscontinuousAt trajectory
        (embedding particle) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part (componentLabels part) trajectory particle
          terminal).mp hparticle
    have hambientCollision : CollisionAt epsilon trajectory terminal :=
      ambientAdmissible.collisionLaw hterminal
        ⟨embedding particle, hambientParticle⟩
    obtain ⟨collisionPart, hlocalCollision⟩ :=
      cover terminal hterminal hambientCollision
    rcases hambientCollision with
      ⟨ambientFirst, ambientSecond, _ambientOmega, hambientPair⟩
    rcases hlocalCollision with
      ⟨localFirst, localSecond, localOmega, hlocalPair⟩
    have hlocalFirst : VelocityDiscontinuousAt trajectory
        (definition514ComponentIndexEmbedding M Hprev ambientLabels
          collisionPart (componentLabels collisionPart) localFirst) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels collisionPart (componentLabels collisionPart) trajectory
          localFirst terminal).mp hlocalPair.discontinuities.first
    have hlocalSecond : VelocityDiscontinuousAt trajectory
        (definition514ComponentIndexEmbedding M Hprev ambientLabels
          collisionPart (componentLabels collisionPart) localSecond) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels collisionPart (componentLabels collisionPart) trajectory
          localSecond terminal).mp hlocalPair.discontinuities.second
    have hpart : collisionPart = part := by
      rcases (hambientPair.discontinuities.only (embedding particle)).mp
          hambientParticle with hfirst | hsecond
      · rcases (hambientPair.discontinuities.only
          (definition514ComponentIndexEmbedding M Hprev ambientLabels
            collisionPart (componentLabels collisionPart) localFirst)).mp
            hlocalFirst with hlocalFirst' | hlocalSecond'
        · exact (definition514ComponentIndexEmbedding_eq_implies_part_eq M
            Hprev ambientLabels (componentLabels part)
              (componentLabels collisionPart) particle localFirst
                (hfirst.trans hlocalFirst'.symm)).symm
        · rcases (hambientPair.discontinuities.only
            (definition514ComponentIndexEmbedding M Hprev ambientLabels
              collisionPart (componentLabels collisionPart) localSecond)).mp
                hlocalSecond with hsecondFirst | hsecondSecond
          · exact (definition514ComponentIndexEmbedding_eq_implies_part_eq M
              Hprev ambientLabels (componentLabels part)
                (componentLabels collisionPart) particle localSecond
                  (hfirst.trans hsecondFirst.symm)).symm
          · exact False.elim (hlocalPair.discontinuities.distinct
              ((definition514ComponentIndexEmbedding M Hprev ambientLabels
                collisionPart (componentLabels collisionPart)).injective
                  (hlocalSecond'.trans hsecondSecond.symm)))
      · rcases (hambientPair.discontinuities.only
          (definition514ComponentIndexEmbedding M Hprev ambientLabels
            collisionPart (componentLabels collisionPart) localFirst)).mp
            hlocalFirst with hlocalFirst' | hlocalSecond'
        · rcases (hambientPair.discontinuities.only
            (definition514ComponentIndexEmbedding M Hprev ambientLabels
              collisionPart (componentLabels collisionPart) localSecond)).mp
                hlocalSecond with hsecondFirst | hsecondSecond
          · exact False.elim (hlocalPair.discontinuities.distinct
              ((definition514ComponentIndexEmbedding M Hprev ambientLabels
                collisionPart (componentLabels collisionPart)).injective
                  (hlocalFirst'.trans hsecondFirst.symm)))
          · exact (definition514ComponentIndexEmbedding_eq_implies_part_eq M
              Hprev ambientLabels (componentLabels part)
                (componentLabels collisionPart) particle localSecond
                  (hsecond.trans hsecondSecond.symm)).symm
        · exact (definition514ComponentIndexEmbedding_eq_implies_part_eq M
            Hprev ambientLabels (componentLabels part)
              (componentLabels collisionPart) particle localFirst
                (hsecond.trans hlocalSecond'.symm)).symm
    subst collisionPart
    exact ⟨localFirst, localSecond, localOmega, hlocalPair⟩

end

end Boltzmann.HardSphere
