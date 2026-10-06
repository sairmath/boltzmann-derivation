module

public import Boltzmann.HardSphere.Definition514ProjectedDynamicsCertificate

/-!
# Generic projected certificates on the actual Definition-5.14 components

An arbitrary ambient governing property and its actual modified-dynamics
certificate suffice for component projection once every ambient collision
is known to have both endpoints in one actual component. The explicit
`Definition514InternalCollisionLaw` below is exactly that source-shaped
condition on actual line embeddings; it is not a flow equality, prescription
oracle, or a new assumption about the paper's general contexts. Applying
this generic theorem to such a context requires proving that condition.

All normalized charts and residual/single-root slots are the existing actual
Definition-5.14 maps, including an empty residual. The governing property on
each projected trajectory evaluates the SUPPLIED CERTIFIED GLOBAL HISTORY.
It deliberately ignores its local-history argument, so the resulting genuine
certificate does not identify an independently prescribed local dynamics.
No deletion/restriction compatibility, oracle naturality, flow conjugacy, or
Penrose-operator factorization is asserted.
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

/-- The explicit containment condition needed for projection: each actual
ambient collision has both exact normalized endpoints in one actual
component, with distinct original component lines. -/
def Definition514InternalCollisionLaw
    {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (trajectory : RawTrajectory d M.1.data.incidence.lineCount) : Prop :=
  ∀ (terminal : ℝ≥0) (i j : Fin M.1.data.incidence.lineCount)
    (omega : Velocity d),
    CollisionAtPair epsilon trajectory terminal i j omega →
      ∃ (part : Option (Definition514SingleRoot M Hprev))
        (first second : (definition514ComponentPart M Hprev part).data.incidence.Line),
        ambientLabels (definition514ComponentLineEmbedding M Hprev part first) = i ∧
        ambientLabels (definition514ComponentLineEmbedding M Hprev part second) = j ∧
        first ≠ second

private theorem particleCollisionAt_iff_discontinuous
    {d N : ℕ} {epsilon : ℝ} {trajectory : RawTrajectory d N}
    (admissible : AdmissibleTrajectory epsilon trajectory)
    (i : Fin N) (terminal : ℝ≥0) :
    ParticleCollisionAt epsilon trajectory i terminal ↔
      VelocityDiscontinuousAt trajectory i terminal := by
  constructor
  · rintro ⟨j, omega, collision⟩
    exact collision.discontinuities.first
  · intro hdiscontinuous
    obtain ⟨first, second, omega, collision⟩ :=
      admissible.collisionLaw ⟨i, hdiscontinuous⟩
    rcases (collision.discontinuities.only i).mp hdiscontinuous with hfirst | hsecond
    · rw [hfirst]
      exact collision.firstParticleCollisionAt
    · rw [hsecond]
      exact collision.secondParticleCollisionAt

variable {d : ℕ} {epsilon : ℝ}
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    {Pro : ModifiedGoverningProperty d M.1.data.incidence.lineCount epsilon}
    {z0 : Configuration d M.1.data.incidence.lineCount}
    (certificate : ModifiedDynamicsCertificate epsilon Pro z0)

/-- Every actual component projection is admissible under the explicit
internal-collision law; no source C-molecule condition is used. -/
theorem definition514GenericProjectedComponentTrajectory_admissible
    (internalCollisions : Definition514InternalCollisionLaw M Hprev
      (epsilon := epsilon) ambientLabels certificate.trajectory)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    AdmissibleTrajectory epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) := by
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
  · rintro terminal ⟨localIndex, hlocal⟩
    have hglobalLocal : VelocityDiscontinuousAt certificate.trajectory
        (embedding localIndex) terminal :=
      (definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
        ambientLabels part componentLabels certificate.trajectory localIndex
          terminal).mp hlocal
    obtain ⟨i, j, omega, hcollision⟩ := certificate.admissible.collisionLaw
      ⟨embedding localIndex, hglobalLocal⟩
    obtain ⟨collisionPart, firstLine, secondLine, hfirst, hsecond, _⟩ :=
      internalCollisions terminal i j omega hcollision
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
    apply definition514CollisionAtPair_restrict_component M Hprev ambientLabels
      part componentLabels certificate.trajectory terminal first second omega
    dsimp only [first, second]
    change CollisionAtPair epsilon certificate.trajectory terminal
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels firstLine))))
      (ambientLabels (definition514ComponentLineEmbedding M Hprev part
        (componentLabels.symm (componentLabels secondLine)))) omega
    simpa only [Equiv.symm_apply_apply, hfirst, hsecond] using hcollision

/-- Exact particle collision participation follows from admissibility on
both trajectories and the literal embedded velocity-discontinuity reader. -/
theorem definition514GenericProjectedComponentParticleCollisionAt_iff
    (internalCollisions : Definition514InternalCollisionLaw M Hprev
      (epsilon := epsilon) ambientLabels certificate.trajectory)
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
  exact (particleCollisionAt_iff_discontinuous
    (definition514GenericProjectedComponentTrajectory_admissible M Hprev
      ambientLabels certificate internalCollisions part componentLabels) i terminal).trans
    ((definition514ProjectedComponentVelocityDiscontinuousAt_iff M Hprev
      ambientLabels part componentLabels certificate.trajectory i terminal).trans
      (particleCollisionAt_iff_discontinuous certificate.admissible
        (definition514ComponentIndexEmbedding M Hprev ambientLabels part
          componentLabels i) terminal).symm)

/-- The actual ambient equation-(1.3) clause restricts to every projected
component, with the exact original particle-collision convention. -/
theorem definition514GenericProjectedComponentOriginalFreeFlightTrajectory
    (internalCollisions : Definition514InternalCollisionLaw M Hprev
      (epsilon := epsilon) ambientLabels certificate.trajectory)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    OriginalFreeFlightTrajectory epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) := by
  intro i terminal hlocal
  have participation := definition514GenericProjectedComponentParticleCollisionAt_iff
    M Hprev ambientLabels certificate internalCollisions part componentLabels i terminal
  rw [(definition514GenericProjectedComponentTrajectory_admissible M Hprev
    ambientLabels certificate internalCollisions part componentLabels
      ).particleCollisionAt_iff_originalParticleCollisionAt,
    certificate.admissible.particleCollisionAt_iff_originalParticleCollisionAt]
    at participation
  exact certificate.originalFreeFlightTrajectory
    (definition514ComponentIndexEmbedding M Hprev ambientLabels part componentLabels i)
    terminal (fun hglobal => hlocal (participation.mpr hglobal))

/-- The displayed local pair collides exactly when its embedded ambient
pair collides. This uses only the ambient certificate, not the internal-law
premise: two local discontinuities exhaust the ambient collision's pair. -/
theorem definition514GenericProjectedComponentExistsCollisionAtPair_iff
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

/-- Unordered-pair collision equivalence on the genuine component and
ambient carriers, using the existing exact pair map. -/
theorem definition514GenericProjectedComponentParticlePairCollisionAt_iff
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
      exact definition514GenericProjectedComponentExistsCollisionAtPair_iff M Hprev
        ambientLabels certificate part componentLabels terminal first second hne

/-- Pull an arbitrary ambient rule back to local pairs while retaining the
actual certified GLOBAL history. This is not an independent local oracle. -/
def definition514GenericProjectedGoverningProperty
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    ModifiedGoverningProperty d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount epsilon :=
  fun terminal _localHistory pair =>
    Pro terminal (certificate.history terminal)
      (definition514MapComponentPairToAmbient M Hprev ambientLabels part
        componentLabels pair)

/-- The generic projection satisfies the actual collision iff for the
trajectory-relative governing property and its proved admissibility. -/
theorem definition514GenericProjectedPairCollision_iff_enabled
    (internalCollisions : Definition514InternalCollisionLaw M Hprev
      (epsilon := epsilon) ambientLabels certificate.trajectory)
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
        (definition514GenericProjectedGoverningProperty M Hprev ambientLabels
          certificate part componentLabels)
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory)
        (definition514GenericProjectedComponentTrajectory_admissible M Hprev
          ambientLabels certificate internalCollisions part componentLabels)
        terminal pair := by
  rw [definition514GenericProjectedComponentParticlePairCollisionAt_iff M Hprev
    ambientLabels certificate part componentLabels terminal pair]
  rw [certificate.pairCollision_iff]
  rw [← definition514ProjectedComponentParticlePairPrecollisionalAt_iff
    M Hprev ambientLabels part componentLabels certificate.trajectory terminal pair]
  rfl

/-- A genuine certificate for the actual component projection under the
explicit trajectory-relative rule, conditional only on collision containment
in addition to the supplied arbitrary ambient certificate. -/
def definition514GenericProjectedDynamicsCertificate
    (internalCollisions : Definition514InternalCollisionLaw M Hprev
      (epsilon := epsilon) ambientLabels certificate.trajectory)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence) :
    ModifiedDynamicsCertificate epsilon
      (definition514GenericProjectedGoverningProperty M Hprev ambientLabels
        certificate part componentLabels)
      (definition514ProjectedInitialConfiguration M Hprev ambientLabels part
        componentLabels z0) where
  dimension_at_least_two := certificate.dimension_at_least_two
  diameter_positive := certificate.diameter_positive
  trajectory := definition514ProjectedComponentTrajectory M Hprev ambientLabels
    part componentLabels certificate.trajectory
  admissible := definition514GenericProjectedComponentTrajectory_admissible M Hprev
    ambientLabels certificate internalCollisions part componentLabels
  initial := by
    funext i
    exact congrFun certificate.initial
      (definition514ComponentIndexEmbedding M Hprev ambientLabels part componentLabels i)
  collision_iff_enabled := by
    intro terminal pair
    exact definition514GenericProjectedPairCollision_iff_enabled M Hprev ambientLabels
      certificate internalCollisions part componentLabels terminal pair
  freeFlight := by
    intro i terminal hnotEnabled
    apply definition514GenericProjectedComponentOriginalFreeFlightTrajectory M Hprev
      ambientLabels certificate internalCollisions part componentLabels i terminal
    intro hcollision
    have hparticle : ParticleCollisionAt epsilon
        (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
          componentLabels certificate.trajectory) i terminal :=
      ((definition514GenericProjectedComponentTrajectory_admissible M Hprev
        ambientLabels certificate internalCollisions part componentLabels
        ).particleCollisionAt_iff_originalParticleCollisionAt i terminal).mpr hcollision
    rcases hparticle with ⟨j, omega, hpairCollision⟩
    apply hnotEnabled
    refine ⟨j, hpairCollision.precollisional.1, ?_⟩
    exact (definition514GenericProjectedPairCollision_iff_enabled M Hprev ambientLabels
      certificate internalCollisions part componentLabels terminal
      (distinctParticlePair i j hpairCollision.precollisional.1)).mp
        ((particlePairCollisionAt_distinctParticlePair_iff
          hpairCollision.precollisional.1).mpr ⟨omega, hpairCollision⟩)

end

end Boltzmann.HardSphere
