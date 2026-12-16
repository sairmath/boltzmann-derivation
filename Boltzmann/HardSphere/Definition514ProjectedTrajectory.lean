module

public import Boltzmann.HardSphere.Definition514CanonicalComponentDecomposition
public import Boltzmann.HardSphere.Trajectory

/-!
# Projected trajectories on canonical Definition 5.14 components

This file restricts an ambient normalized trajectory to one canonical
residual-or-single component through the exact inherited-line embedding and
the ambient and component normalized charts. It records the corresponding
collision-time carrier and the elementary transport laws for discontinuities,
pre-collisionality, and collisions.

The construction is trajectory-level only: it does not construct a local
governing oracle, a modified-dynamics certificate, or any flow or integral
factorization.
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

/-- Collision times of one canonical component, read inside a specified
ambient trajectory through the exact inherited-line embedding. -/
def definition514ComponentCollisionTimes
    {d : ℕ} (epsilon : ℝ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (part : Option (Definition514SingleRoot M Hprev)) : Set ℝ≥0 :=
  {terminal | ∃
    (first second : (definition514ComponentPart M Hprev part).data.incidence.Line)
    (omega : Velocity d),
      CollisionAtPair epsilon trajectory terminal
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part first))
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part second))
        omega}

/-- The exact injection from a component's normalized zero-based particles
to the original ambient normalized particles. -/
def definition514ComponentIndexEmbedding
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount ↪
      Fin M.1.data.incidence.lineCount where
  toFun i := ambientLabels
    (definition514ComponentLineEmbedding M Hprev part (componentLabels.symm i))
  inj' first second h := by
    apply componentLabels.symm.injective
    apply (definition514ComponentLineEmbedding M Hprev part).injective
    exact ambientLabels.injective h

/-- Restriction of an ambient normalized trajectory to one canonical
component, expressed in the component's supplied normalized chart. -/
def definition514ProjectedComponentTrajectory
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount) :
    RawTrajectory d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount :=
  fun terminal i => trajectory terminal
    (definition514ComponentIndexEmbedding M Hprev ambientLabels part componentLabels i)

/-- A local velocity discontinuity is literally the ambient discontinuity at
the embedded particle index. -/
theorem definition514ProjectedComponentVelocityDiscontinuousAt_iff
    {d : ℕ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (i : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (terminal : ℝ≥0) :
    VelocityDiscontinuousAt
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) i terminal ↔
      VelocityDiscontinuousAt trajectory
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels i) terminal := by
  rfl

/-- Equality of embedded particle indices determines equality of their
canonical component slots. -/
theorem definition514ComponentIndexEmbedding_eq_implies_part_eq
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    {firstPart secondPart : Option (Definition514SingleRoot M Hprev)}
    (firstLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev firstPart).data.incidence)
    (secondLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev secondPart).data.incidence)
    (first : Fin
      (definition514ComponentPart M Hprev firstPart).data.incidence.lineCount)
    (second : Fin
      (definition514ComponentPart M Hprev secondPart).data.incidence.lineCount)
    (heq : definition514ComponentIndexEmbedding M Hprev ambientLabels firstPart
        firstLabels first =
      definition514ComponentIndexEmbedding M Hprev ambientLabels secondPart
        secondLabels second) :
    firstPart = secondPart := by
  exact congrArg Sigma.fst ((definition514ComponentLinesEquiv M Hprev).injective
    (ambientLabels.injective heq))

/-- A global collision between two embedded indices restricts to the genuine
collision event of the projected component trajectory. -/
theorem definition514CollisionAtPair_restrict_component
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (terminal : ℝ≥0)
    (first second : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (omega : Velocity d)
    (hcollision : CollisionAtPair epsilon trajectory terminal
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels first)
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels second) omega) :
    CollisionAtPair epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels trajectory) terminal first second omega := by
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(fun heq => hcollision.precollisional.1 (congrArg embedding heq)),
      hcollision.precollisional.2⟩
  · refine ⟨(fun heq => hcollision.discontinuities.distinct (congrArg embedding heq)),
      hcollision.discontinuities.first, hcollision.discontinuities.second, ?_⟩
    intro k
    rw [definition514ProjectedComponentVelocityDiscontinuousAt_iff]
    rw [hcollision.discontinuities.only]
    exact or_congr embedding.injective.eq_iff embedding.injective.eq_iff
  · exact hcollision.outgoing

/-- Ordered pre-collisionality is literally preserved by component
projection, with the same normal and non-strict sign convention. -/
theorem definition514ProjectedComponentPrecollisionalAt_iff
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (terminal : ℝ≥0)
    (first second : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (omega : Velocity d) :
    PrecollisionalAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) terminal first second omega ↔
      PrecollisionalAt epsilon trajectory terminal
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels first)
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels second) omega := by
  simp only [PrecollisionalAt, definition514ProjectedComponentTrajectory]
  exact and_congr
    (definition514ComponentIndexEmbedding M Hprev ambientLabels part
      componentLabels).injective.eq_iff.not.symm
    Iff.rfl

end

end Boltzmann.HardSphere
