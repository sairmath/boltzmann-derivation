module

public import Boltzmann.HardSphere.AlexanderConcreteRegularSet
public import Boltzmann.HardSphere.AlexanderPostcollisionGap
public import Boltzmann.HardSphere.AlexanderFiniteTrajectory
public import Boltzmann.HardSphere.BFKPhysicalTrajectoryExtension

/-!
# Actual regular initial seeds

Outside the proved dynamical exceptional set, a positive rational initial
checkpoint is chosen before any contact. A zero-collision physical history
then satisfies every governing rule through that checkpoint and reaches
another state in the same explicit conull set. The empty particle system
is handled separately rather than inventing a default particle label.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set
open scoped NNReal

namespace BFK.PhysicalFiniteTrajectory

/-- Actual zero-collision history with the requested ambient phase state. -/
def initialSeed {N d : ℕ} {ε : ℝ} (default : Fin N)
    (Z : Boltzmann.Configuration d N) (duration : ℝ) (hduration : 0 < duration) :
    PhysicalFiniteTrajectory N d ε :=
  freeFlight default (WithLp.toLp 2 fun k => (Z k).1)
    (WithLp.toLp 2 fun k => (Z k).2) duration hduration

/-- The seed's raw trajectory is exactly simultaneous physical free
transport at every time, not just at the initial checkpoint. -/
theorem initialSeed_rawTrajectory {N d : ℕ} {ε : ℝ} (default : Fin N)
    (Z : Boltzmann.Configuration d N) (duration : ℝ) (hduration : 0 < duration)
    (t : ℝ≥0) :
    (initialSeed (ε := ε) default Z duration hduration).rawTrajectory t =
      configurationFreeTransport (t : ℝ) Z := by
  funext k
  simp [initialSeed, freeFlight, rawTrajectory, configurationFreeTransport,
    Boltzmann.Kinetic.freeTransport]

/-- A genuine rational free-flight seed, its exact initial phase and
checkpoint, the full governing collision iff through that checkpoint, and
the actual regular-set membership at its endpoint. No governing-rule
measurability or trajectory-existence premise is required. -/
theorem exists_regular_initialSeed {N d : ℕ} {ε : ℝ} (hepsilon : 0 < ε)
    (default : Fin N) (Pro : ModifiedGoverningProperty d N ε)
    (Z : Boltzmann.Configuration d N)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    ∃ (q : ℚ) (hq : 0 < (q : ℝ)) (p : PhysicalFiniteTrajectory N d ε),
      p.collisionCount = 0 ∧ p.knotTime (p.collisionCount + 1) = (q : ℝ) ∧
      p.rawTrajectory 0 = Z ∧
      (∀ t : ℝ≥0, t ≤ ⟨(q : ℝ), hq.le⟩ → ∀ pair : DistinctParticlePair N,
        ParticlePairCollisionAt ε p.rawTrajectory t pair ↔
          ModifiedCollisionEnabledAt Pro p.rawTrajectory p.rawTrajectory_admissible t pair) ∧
      (∀ t : ℝ≥0, t ≤ ⟨(q : ℝ), hq.le⟩ → ∀ i j : Fin N,
        dist (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ≠ ε) ∧
      p.rawTrajectory ⟨(q : ℝ), hq.le⟩ ∉ alexanderDynamicalExceptionalSet d N ε := by
  have hbase := notMem_linearExceptionalSet_of_dynamical regular
  have hcontact (i j : Fin N) : dist (Z i).1 (Z j).1 ≠ ε := by
    intro h
    exact hbase (Or.inl (Or.inl ⟨i, j, h⟩))
  have hgap := exists_linearContactFree_right_gap hepsilon Z
    (fun i j _ hc => False.elim (hcontact i j hc))
  obtain ⟨q, hq, hfree⟩ := exists_rational_postCollision_checkpoint ε 0 Z hgap
  let p := initialSeed (ε := ε) default Z (q : ℝ) hq
  have hraw (t : ℝ≥0) : p.rawTrajectory t = configurationFreeTransport (t : ℝ) Z :=
    initialSeed_rawTrajectory default Z (q : ℝ) hq t
  have hnone (t : ℝ≥0) (ht : t ≤ ⟨(q : ℝ), hq.le⟩) (i j : Fin N) :
      dist (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 ≠ ε := by
    intro hc
    rw [hraw] at hc
    by_cases hz : t = 0
    · subst t
      exact hcontact i j (by simpa [configurationFreeTransport] using hc)
    · have htpos : 0 < (t : ℝ) := by
        exact_mod_cast (lt_of_le_of_ne (show (0 : ℝ≥0) ≤ t from zero_le) (Ne.symm hz))
      exact hfree (t : ℝ) htpos (by simpa using (show (t : ℝ) ≤ (q : ℝ) from ht)) i j hc
  refine ⟨q, hq, p, rfl, ?_, ?_, ?_, hnone, ?_⟩
  · simp [p, initialSeed, freeFlight, knotTime]
  · rw [hraw]
    funext k
    simp [configurationFreeTransport]
  · intro t ht pair
    have hpre : ¬ ParticlePairPrecollisionalAt ε p.rawTrajectory t pair := by
      rintro ⟨i, j, omega, _, pre⟩
      have hc := contactAtNormal_dist hepsilon.le pre.2.1
      change dist (p.rawTrajectory t i).1 (p.rawTrajectory t j).1 = ε at hc
      exact hnone t ht i j hc
    exact ⟨fun h => False.elim (hpre h.precollisional),
      fun h => False.elim (hpre h.1)⟩
  · rw [hraw]
    exact configurationFreeTransport_notMem_dynamicalExceptionalSet regular q

end BFK.PhysicalFiniteTrajectory

/-- The empty particle system has an actual modified trajectory for any
governing rule; no unused default label in `Fin 0` is requested. -/
def emptyParticleModifiedDynamicsCertificate {d : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d 0 epsilon) (Z : Boltzmann.Configuration d 0) :
    ModifiedDynamicsCertificate epsilon Pro Z where
  dimension_at_least_two := hd
  diameter_positive := hepsilon
  trajectory := fun _ => Z
  admissible := {
    piecewiseAffine := fun i => Fin.elim0 i
    positionContinuous := fun i => Fin.elim0 i
    velocityLeftContinuous := fun i => Fin.elim0 i
    discontinuityTimesDiscrete := by
      have he : velocityDiscontinuityTimes (fun _ => Z) = ∅ := by
        ext t
        simp [velocityDiscontinuityTimes]
      rw [he]
      exact (Set.finite_empty : (∅ : Set ℝ≥0).Finite).isDiscrete
    collisionLaw := by
      rintro t ⟨i, _⟩
      exact Fin.elim0 i }
  initial := rfl
  collision_iff_enabled := by
    intro t pair
    constructor
    · rintro ⟨i, _, _, _, _⟩
      exact Fin.elim0 i
    · rintro ⟨⟨i, _, _, _, _⟩, _⟩
      exact Fin.elim0 i
  freeFlight := fun i => Fin.elim0 i

/-- Existence and full-trajectory uniqueness for the empty particle system. -/
theorem modifiedDynamicsWellDefinedAt_zero_particles {d : ℕ} {epsilon : ℝ}
    (hd : 2 ≤ d) (hepsilon : 0 < epsilon)
    (Pro : ModifiedGoverningProperty d 0 epsilon) (Z : Boltzmann.Configuration d 0) :
    ModifiedDynamicsWellDefinedAt epsilon Pro Z := by
  refine ⟨emptyParticleModifiedDynamicsCertificate hd hepsilon Pro Z, ?_⟩
  intro other
  funext t i
  exact Fin.elim0 i

end Boltzmann.HardSphere
