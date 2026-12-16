module

public import Boltzmann.HardSphere.AlexanderFiniteWindowShiftRegularity

/-!
# Actual physical recognition and consistency of the whole-window shift

The single whole-domain shift agrees with any given literal original
trajectory through its initial class, not only with a selected path or
with the global invariant core. Its physical values are independent of
the nonemptiness witness used for off-source total extensions. Evaluation
also agrees across any two finite horizons at a common initial class.

The exact zero-time identity follows directly from the same incoming
phase occurring at both endpoint observations. These are genuine phase
and source statements; no equality is inferred from cardinalities or
from the existing almost-everywhere global representative.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- Throughout the full finite-window source, the actual shift agrees
with ANY literal original through the same initial incoming class, at
the displayed interior observation time. Global existence is not required. -/
theorem alexanderFiniteWindowShift_eq_givenOriginal
    {d N : ℕ} {ε a b : ℝ} {Γ : ℝ → Boltzmann.Configuration d N}
    (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness q : alexanderOrdinaryFiniteWindowDomain d N hε T)
    (original : OriginalHardSphereTrajectoryOnOpenInterval ε Γ a b)
    (zeroTime : (0 : ℝ) ∈ Ioo a b) (observation : s ∈ Ioo a b)
    (initial : original.alexanderCollisionQuotientTrajectory hε ⟨0, zeroTime⟩ = q.1) :
    alexanderFiniteWindowShift hd hε T s time witness q.1 =
      original.alexanderCollisionQuotientTrajectory hε ⟨s, observation⟩ := by
  obtain ⟨e, physical, _smooth, _volume, source, value⟩ :=
    original.exists_finite_local_diffeomorphism hd hε zeroTime observation
  have inSource : q.1 ∈ e.source := by
    rw [← initial]
    exact source
  rw [alexanderFiniteWindowShift_apply,
    alexanderFiniteWindowEvaluation_eq_of_originalIntervalTransition hd hε T s time physical q inSource,
    ← initial]
  exact value

/-- Different domain witnesses affect only unspecified off-carrier
extensions: the genuine physical values agree on the WHOLE actual source. -/
theorem alexanderFiniteWindowShift_eqOn_of_witness
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (s : ℝ) (time : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (first second : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    EqOn (alexanderFiniteWindowShift hd hε T s time first)
      (alexanderFiniteWindowShift hd hε T s time second)
      (alexanderOrdinaryFiniteWindowDomain d N hε T) := by
  intro q member
  rw [alexanderFiniteWindowShift_apply hd hε T s time first ⟨q, member⟩,
    alexanderFiniteWindowShift_apply hd hε T s time second ⟨q, member⟩]

/-- Independently chosen finite horizons give the same physical
evaluation at every common initial class and actual observation time. -/
theorem alexanderFiniteWindowEvaluation_consistent
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T S : ℝ≥0) (s : ℝ)
    (timeT : s ∈ Icc (-(T : ℝ)) (T : ℝ))
    (timeS : s ∈ Icc (-(S : ℝ)) (S : ℝ))
    (q : alexanderOrdinaryFiniteWindowDomain d N hε T)
    (r : alexanderOrdinaryFiniteWindowDomain d N hε S)
    (initial : q.1 = r.1) :
    alexanderFiniteWindowEvaluation hd hε T s timeT q =
      alexanderFiniteWindowEvaluation hd hε S s timeS r := by
  have sourceR : q.1 ∈ (alexanderFiniteWindowSelectedMap hd hε S s timeS r).source := by
    rw [initial]
    exact mem_alexanderFiniteWindowSelectedMap_source hd hε S s timeS r
  have same := (originalIntervalTransition_alexanderFiniteWindowSelectedMap hd hε T s timeT q).eq_of_common_source
    (originalIntervalTransition_alexanderFiniteWindowSelectedMap hd hε S s timeS r)
    (mem_alexanderFiniteWindowSelectedMap_source hd hε T s timeT q) sourceR
  exact same.trans (congrArg (alexanderFiniteWindowSelectedMap hd hε S s timeS r) initial)

/-- An original transition with the same two observation times is
the identity on its actual source, by equality of its literal endpoint phases. -/
theorem OriginalIntervalTransition.sameTime_eq_on_source
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a : ℝ}
    {e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (physical : OriginalIntervalTransition hε a a e)
    {q : AlexanderCollisionQuotient d N ε hε} (source : q ∈ e.source) : e q = q := by
  obtain ⟨_Γ, _u, _v, _original, _firstTime, _secondTime, za, zb, firstPhase, secondPhase,
    initial, final⟩ := physical q source
  have phases : zb = za := by
    apply Subtype.ext
    apply Subtype.ext
    exact secondPhase.symm.trans firstPhase
  exact final.symm.trans ((congrArg (alexanderCollisionQuotientMk hε) phases).trans initial)

/-- The actual full-domain zero-time shift is exactly the identity
on every physical source point, independently of the off-source extension. -/
theorem alexanderFiniteWindowShift_zero
    {d N : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (T : ℝ≥0) (time : (0 : ℝ) ∈ Icc (-(T : ℝ)) (T : ℝ))
    (witness q : alexanderOrdinaryFiniteWindowDomain d N hε T) :
    alexanderFiniteWindowShift hd hε T 0 time witness q.1 = q.1 := by
  apply (originalIntervalTransition_alexanderFiniteWindowShift hd hε T 0 time witness).sameTime_eq_on_source
  rw [alexanderFiniteWindowShift_source]
  exact q.property

end Boltzmann.HardSphere
