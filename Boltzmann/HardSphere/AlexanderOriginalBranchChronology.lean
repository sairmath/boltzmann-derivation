module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse
public import Boltzmann.HardSphere.AlexanderOneCollisionRealization
public import Mathlib.Topology.Compactness.Compact

/-!
# Actual one-collision chronology on a finite horizon

These are the two actual configuration flights surrounding the selected
nongrazing collision, parametrized on the fixed compact interval `[0,1]`.
The chronology domain strengthens the selected-pair root domain by excluding
geometric contacts of every different unordered particle pair on both whole
flights, including their endpoints. The selected pair is not required to be
strictly separated at its own collision.

The openness argument uses genuine continuity of the variable collision
root and oriented normal and the compact tube/projection lemma. It does not
replace the compact interval with a countable collection of pointwise tests.

This module does not assert that the selected branch already realizes the
original flow. Comparison with an actual finite prefix is a separate next
dependency. The setting is finitely many labeled equal spheres in Euclidean
space, not a periodic configuration space or a general billiard domain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set
open Boltzmann.Kinetic
open scoped Topology

/-- The actual incoming flight, with `u = 1` its incoming collision value. -/
def oneCollisionIncomingFlight {d N : ℕ} (ε : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) (u : ℝ) : Boltzmann.Configuration d N :=
  configurationFreeTransport (u * oneCollisionTime ε i j Z) Z

/-- The actual outgoing flight, starting from the elastic update of the
incoming collision configuration. Its remaining duration is `T - τ`. -/
def oneCollisionOutgoingFlight {d N : ℕ} (ε T : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) (u : ℝ) : Boltzmann.Configuration d N :=
  configurationFreeTransport (u * (T - oneCollisionTime ε i j Z))
    (configurationCollisionUpdate
      (configurationFreeTransport (oneCollisionTime ε i j Z) Z) i j
      (oneCollisionNormal ε i j Z))

/-- Exact one-collision chronology on a positive finite horizon. The
excluded pairs are unordered: neither orientation of the selected pair is
treated as an additional pair. Both closed flight intervals are retained. -/
def oneCollisionChronologyDomain {d N : ℕ} (ε T : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  {Z | 0 < ε ∧ i ≠ j ∧ 0 < T ∧ Z ∈ oneCollisionDomain ε T i j ∧
    ∀ k l : Fin N, k ≠ l → ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
      ∀ u ∈ Icc (0 : ℝ) 1,
        ε < dist (oneCollisionIncomingFlight ε i j Z u k).1
          (oneCollisionIncomingFlight ε i j Z u l).1 ∧
        ε < dist (oneCollisionOutgoingFlight ε T i j Z u k).1
          (oneCollisionOutgoingFlight ε T i j Z u l).1}

/-- Joint continuity of the genuine incoming flight at each base-domain
configuration, allowing both the configuration and flight parameter to vary. -/
theorem continuousAt_oneCollisionIncomingFlight {d N : ℕ} {ε T : ℝ}
    {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionDomain ε T i j) (u : ℝ) :
    ContinuousAt (fun p : Boltzmann.Configuration d N × ℝ =>
      oneCollisionIncomingFlight ε i j p.1 p.2) (Z, u) := by
  have time : ContinuousAt
      (fun p : Boltzmann.Configuration d N × ℝ => oneCollisionTime ε i j p.1)
      (Z, u) := by
    have root : ContinuousAt (oneCollisionTime ε i j) Z :=
      (contDiffAt_oneCollisionTime ε i j Z (ne_of_gt hZ.1)
        (ne_of_gt hZ.2.1)).continuousAt
    exact root.comp (x := (Z, u))
      (f := fun p : Boltzmann.Configuration d N × ℝ => p.1) continuousAt_fst
  apply continuousAt_pi.mpr
  intro k
  unfold oneCollisionIncomingFlight configurationFreeTransport freeTransport
  fun_prop

/-- Joint continuity of the actual outgoing flight. The source of this
continuity is the genuine variable root and variable oriented normal; no
continuity premise for a chosen branch is introduced. -/
theorem continuousAt_oneCollisionOutgoingFlight {d N : ℕ} {ε T : ℝ}
    {i j : Fin N} {Z : Boltzmann.Configuration d N}
    (hij : i ≠ j) (hZ : Z ∈ oneCollisionDomain ε T i j) (u : ℝ) :
    ContinuousAt (fun p : Boltzmann.Configuration d N × ℝ =>
      oneCollisionOutgoingFlight ε T i j p.1 p.2) (Z, u) := by
  have time : ContinuousAt
      (fun p : Boltzmann.Configuration d N × ℝ => oneCollisionTime ε i j p.1)
      (Z, u) := by
    have root : ContinuousAt (oneCollisionTime ε i j) Z :=
      (contDiffAt_oneCollisionTime ε i j Z (ne_of_gt hZ.1)
        (ne_of_gt hZ.2.1)).continuousAt
    exact root.comp (x := (Z, u))
      (f := fun p : Boltzmann.Configuration d N × ℝ => p.1) continuousAt_fst
  have normal : ContinuousAt
      (fun p : Boltzmann.Configuration d N × ℝ => oneCollisionNormal ε i j p.1)
      (Z, u) := by
    have normalAt : ContinuousAt (oneCollisionNormal ε i j) Z :=
      (contDiffAt_oneCollisionNormal ε i j Z (ne_of_gt hZ.1)
        (ne_of_gt hZ.2.1)).continuousAt
    exact normalAt.comp (x := (Z, u))
      (f := fun p : Boltzmann.Configuration d N × ℝ => p.1) continuousAt_fst
  apply continuousAt_pi.mpr
  intro k
  by_cases hki : k = i
  · subst k
    simp only [oneCollisionOutgoingFlight, configurationFreeTransport,
      configurationCollisionUpdate_apply_first _ _ _ _ hij]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    fun_prop
  · by_cases hkj : k = j
    · subst k
      simp only [oneCollisionOutgoingFlight, configurationFreeTransport,
        configurationCollisionUpdate_apply_second]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      fun_prop
    · simp only [oneCollisionOutgoingFlight, configurationFreeTransport,
        configurationCollisionUpdate_apply_other _ _ _ _ _ hki hkj]
      unfold freeTransport
      fun_prop

/-- The actual chronology domain is open. Strict separation persists
uniformly over each whole compact flight, and there are only finitely many
particle-label pairs. Positivity, orientation and the selected root domain
remain explicit in the resulting neighborhood. -/
theorem isOpen_oneCollisionChronologyDomain {d N : ℕ} (ε T : ℝ) (i j : Fin N) :
    IsOpen (oneCollisionChronologyDomain (d := d) ε T i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Z hZ
  rcases hZ with ⟨hε, hij, hT, hbase, separated⟩
  have pairNeighborhood : ∀ k l : Fin N, ∀ᶠ W in 𝓝 Z,
      k ≠ l → ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
        ∀ u ∈ Icc (0 : ℝ) 1,
          ε < dist (oneCollisionIncomingFlight ε i j W u k).1
            (oneCollisionIncomingFlight ε i j W u l).1 ∧
          ε < dist (oneCollisionOutgoingFlight ε T i j W u k).1
            (oneCollisionOutgoingFlight ε T i j W u l).1 := by
    intro k l
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun _ distinct _ => (distinct hkl).elim
    by_cases selected : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
    · exact Filter.Eventually.of_forall fun _ _ other => (other selected).elim
    have uniform : ∀ᶠ W in 𝓝 Z, ∀ u ∈ Icc (0 : ℝ) 1,
        ε < dist (oneCollisionIncomingFlight ε i j W u k).1
          (oneCollisionIncomingFlight ε i j W u l).1 ∧
        ε < dist (oneCollisionOutgoingFlight ε T i j W u k).1
          (oneCollisionOutgoingFlight ε T i j W u l).1 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro u hu
      have incoming := continuousAt_oneCollisionIncomingFlight hbase u
      have outgoing := continuousAt_oneCollisionOutgoingFlight hij hbase u
      have incomingDistance : ContinuousAt
          (fun p : Boltzmann.Configuration d N × ℝ =>
            dist (oneCollisionIncomingFlight ε i j p.1 p.2 k).1
              (oneCollisionIncomingFlight ε i j p.1 p.2 l).1) (Z, u) :=
        ((continuousAt_pi.mp incoming) k).fst.dist
          ((continuousAt_pi.mp incoming) l).fst
      have outgoingDistance : ContinuousAt
          (fun p : Boltzmann.Configuration d N × ℝ =>
            dist (oneCollisionOutgoingFlight ε T i j p.1 p.2 k).1
              (oneCollisionOutgoingFlight ε T i j p.1 p.2 l).1) (Z, u) :=
        ((continuousAt_pi.mp outgoing) k).fst.dist
          ((continuousAt_pi.mp outgoing) l).fst
      exact (incomingDistance.eventually_const_lt (separated k l hkl selected u hu).1).and
        (outgoingDistance.eventually_const_lt (separated k l hkl selected u hu).2)
    exact uniform.mono fun _ h _ _ => h
  have allPairs : ∀ᶠ W in 𝓝 Z, ∀ k l : Fin N,
      k ≠ l → ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)) →
        ∀ u ∈ Icc (0 : ℝ) 1,
          ε < dist (oneCollisionIncomingFlight ε i j W u k).1
            (oneCollisionIncomingFlight ε i j W u l).1 ∧
          ε < dist (oneCollisionOutgoingFlight ε T i j W u k).1
            (oneCollisionOutgoingFlight ε T i j W u l).1 :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr (pairNeighborhood k)
  filter_upwards [(isOpen_oneCollisionDomain ε T i j).mem_nhds hbase, allPairs]
    with W hW others
  exact ⟨hε, hij, hT, hW, others⟩

/-- In particular this actual chronology test is Borel measurable, before
any identification with an original-flow branch has been asserted. -/
theorem measurableSet_oneCollisionChronologyDomain {d N : ℕ}
    (ε T : ℝ) (i j : Fin N) :
    MeasurableSet (oneCollisionChronologyDomain (d := d) ε T i j) :=
  (isOpen_oneCollisionChronologyDomain ε T i j).measurableSet

/-- Every other unordered pair has no actual geometric contact anywhere
on the whole incoming flight, including its two endpoints. -/
theorem oneCollisionChronologyDomain_noOtherIncomingContact
    {d N : ℕ} {ε T : ℝ} {i j k l : Fin N}
    {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    (hkl : k ≠ l) (other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ω : Boltzmann.Velocity d) :
    ¬ ContactAtNormal ε (oneCollisionIncomingFlight ε i j Z u k).1
      (oneCollisionIncomingFlight ε i j Z u l).1 ω := by
  intro contact
  exact (ne_of_gt (hZ.2.2.2.2 k l hkl other u hu).1)
    (contactAtNormal_dist hZ.1.le contact)

/-- Every other unordered pair has no actual geometric contact anywhere
on the whole outgoing flight, including its two endpoints. -/
theorem oneCollisionChronologyDomain_noOtherOutgoingContact
    {d N : ℕ} {ε T : ℝ} {i j k l : Fin N}
    {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j)
    (hkl : k ≠ l) (other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i)))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ω : Boltzmann.Velocity d) :
    ¬ ContactAtNormal ε (oneCollisionOutgoingFlight ε T i j Z u k).1
      (oneCollisionOutgoingFlight ε T i j Z u l).1 ω := by
  intro contact
  exact (ne_of_gt (hZ.2.2.2.2 k l hkl other u hu).2)
    (contactAtNormal_dist hZ.1.le contact)

/-- The selected pair still has its genuine strict incoming collision at
the end of the incoming flight. It was not accidentally excluded together
with the other unordered pairs. -/
theorem oneCollisionChronologyDomain_selectedPrecollisional
    {d N : ℕ} {ε T : ℝ} {i j : Fin N}
    {Z : Boltzmann.Configuration d N}
    (hZ : Z ∈ oneCollisionChronologyDomain ε T i j) :
    PrecollisionalAtNormal ε (oneCollisionIncomingFlight ε i j Z 1 i)
      (oneCollisionIncomingFlight ε i j Z 1 j) (oneCollisionNormal ε i j Z) ∧
      collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) < 0 := by
  simpa only [oneCollisionIncomingFlight, configurationFreeTransport, one_mul] using
    oneCollisionDomain_precollisional hZ.1 i j Z hZ.2.2.2.1

end Boltzmann.HardSphere
