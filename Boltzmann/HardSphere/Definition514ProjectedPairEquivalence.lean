module

public import Boltzmann.HardSphere.Definition514ProjectedComponentFreeFlight

/-!
# Pair predicates on an actual Definition 5.14 component projection

This file upgrades the component particle-participation statement to exact unordered
pair statements.  A component pair is mapped into the ambient normalized
carrier by the literal canonical injection.  Pre-collisionality is unchanged
because the projected phase points are definitionally the ambient phase
points.  For collisions, the reverse implication uses the global
certificate's exactly-two collision law: the two embedded local velocity
discontinuities must be precisely the two ambient collision endpoints.

All statements concern the projection of one supplied global certificate.
They do not identify the projected rule with an independently evaluated
component oracle and do not assert a flow or Penrose-operator factorization.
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

/-- Map a component's unordered distinct particle pair along its exact
injection into the ambient normalized carrier. -/
def definition514MapComponentPairToAmbient
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (pair : DistinctParticlePair
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    DistinctParticlePair M.1.data.incidence.lineCount :=
  ⟨Sym2.map
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part
        componentLabels) pair.1,
    by
      intro hdiag
      exact pair.2 ((Sym2.isDiag_map
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels).injective).mp hdiag)⟩

@[simp]
theorem definition514MapComponentPairToAmbient_mk
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (first second : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (hne : first ≠ second) :
    definition514MapComponentPairToAmbient M Hprev ambientLabels part
        componentLabels (distinctParticlePair first second hne) =
      distinctParticlePair
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels first)
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels second)
        ((definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels).injective.ne hne) := by
  apply Subtype.ext
  rfl

/-- For a genuine global certificate, a displayed component pair collides in
the projected trajectory iff its exact embedded ambient pair collides. -/
theorem definition514ProjectedComponentExistsCollisionAtPair_iff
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
    (first second : Fin
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (hne : first ≠ second) :
    (∃ omega : Velocity d,
      CollisionAtPair epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory) terminal first second omega) ↔
      ∃ omega : Velocity d,
        CollisionAtPair epsilon certificate.trajectory terminal
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            componentLabels first)
          (definition514ComponentIndexEmbedding M Hprev ambientLabels part
            componentLabels second) omega := by
  let projected := definition514ProjectedComponentTrajectory M Hprev
    ambientLabels part componentLabels certificate.trajectory
  let embedding := definition514ComponentIndexEmbedding M Hprev ambientLabels
    part componentLabels
  constructor
  · rintro ⟨omega, hlocal⟩
    have hfirst : VelocityDiscontinuousAt certificate.trajectory
        (embedding first) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels certificate.trajectory first
          terminal).mp hlocal.discontinuities.first
    have hsecond : VelocityDiscontinuousAt certificate.trajectory
        (embedding second) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels certificate.trajectory second
          terminal).mp hlocal.discontinuities.second
    obtain ⟨i, j, nu, hglobal⟩ := certificate.admissible.collisionLaw
      ⟨embedding first, hfirst⟩
    rcases (hglobal.discontinuities.only (embedding first)).mp hfirst with
      hfi | hfj <;>
      rcases (hglobal.discontinuities.only (embedding second)).mp hsecond with
        hsi | hsj
    · exact False.elim (hne (embedding.injective (hfi.trans hsi.symm)))
    · subst i
      subst j
      exact ⟨nu, hglobal⟩
    · subst i
      subst j
      exact ⟨-nu, hglobal.swap⟩
    · exact False.elim (hne (embedding.injective (hfj.trans hsj.symm)))
  · rintro ⟨omega, hglobal⟩
    exact ⟨omega, definition514CollisionAtPair_restrict_component M Hprev
      ambientLabels part componentLabels certificate.trajectory terminal first
        second omega hglobal⟩

/-- Exact unordered-pair collision equivalence for every component pair. -/
theorem definition514ProjectedComponentParticlePairCollisionAt_iff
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
      ParticlePairCollisionAt epsilon certificate.trajectory terminal
        (definition514MapComponentPairToAmbient M Hprev ambientLabels part
          componentLabels pair) := by
  rcases pair with ⟨pair, hpair⟩
  induction pair using Sym2.inductionOn with
  | _ first second =>
      have hne : first ≠ second := by simpa using hpair
      rw [show (⟨Sym2.mk first second, hpair⟩ :
          DistinctParticlePair
            (definition514ComponentPart M Hprev part).data.incidence.lineCount) =
          distinctParticlePair first second hne by rfl]
      rw [definition514MapComponentPairToAmbient_mk]
      rw [particlePairCollisionAt_distinctParticlePair_iff hne]
      rw [particlePairCollisionAt_distinctParticlePair_iff
        ((definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels).injective.ne hne)]
      exact definition514ProjectedComponentExistsCollisionAtPair_iff M Hprev
        context ambientLabels z0 certificate part componentLabels terminal first
          second hne

/-- Exact unordered-pair pre-collision equivalence for every component pair. -/
theorem definition514ProjectedComponentParticlePairPrecollisionalAt_iff
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount)
    (terminal : ℝ≥0)
    (pair : DistinctParticlePair
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    ParticlePairPrecollisionalAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels trajectory) terminal pair ↔
      ParticlePairPrecollisionalAt epsilon trajectory terminal
        (definition514MapComponentPairToAmbient M Hprev ambientLabels part
          componentLabels pair) := by
  rcases pair with ⟨pair, hpair⟩
  induction pair using Sym2.inductionOn with
  | _ first second =>
      have hne : first ≠ second := by simpa using hpair
      rw [show (⟨Sym2.mk first second, hpair⟩ :
          DistinctParticlePair
            (definition514ComponentPart M Hprev part).data.incidence.lineCount) =
          distinctParticlePair first second hne by rfl]
      rw [definition514MapComponentPairToAmbient_mk]
      rw [particlePairPrecollisionalAt_distinctParticlePair_iff hne]
      rw [particlePairPrecollisionalAt_distinctParticlePair_iff
        ((definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels).injective.ne hne)]
      exact exists_congr fun omega =>
        definition514ProjectedComponentPrecollisionalAt_iff M Hprev
          ambientLabels part componentLabels trajectory terminal first second omega

end

end Boltzmann.HardSphere
