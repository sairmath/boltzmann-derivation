module

public import Boltzmann.HardSphere.AlexanderOriginalLocalQuotientContinuity
public import Boltzmann.HardSphere.AlexanderOriginalLocalGluing
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Literal original witnesses for actual open interval transitions

This internal compositional predicate records a genuine open partial
homeomorphism and literal local original trajectories between its displayed
endpoint times. The source and target classes are the actual projections
of those incoming phase values. No synthetic trajectory, new quotient,
extension beyond its own open interval, or equality of arbitrary boundary
representatives is built into the interface.

The composition theorem proves actual phase equality at a common interior
cut from the two derived incoming signs and genuine quotient equality.
Two-sided local uniqueness then identifies the overlap and the existing
phase-level gluing theorem constructs the composed original. Physical
applications must construct this predicate from the actual matching maps;
it is not a replacement premise in a finite-window existence theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Every point of this actual open transition has a literal original
witness between the two displayed interior times, with the genuine
incoming endpoint classes and the exact source-target map. -/
def OriginalIntervalTransition {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (a b : ℝ) (e : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)) : Prop :=
  ∀ q ∈ e.source, ∃ Γ : ℝ → Boltzmann.Configuration d N, ∃ u v : ℝ,
    OriginalHardSphereTrajectoryOnOpenInterval ε Γ u v ∧
    a ∈ Ioo u v ∧ b ∈ Ioo u v ∧
    ∃ za zb : AlexanderOrdinaryConfiguration d N ε,
      Γ a = za.1.1 ∧ Γ b = zb.1.1 ∧
      alexanderCollisionQuotientMk hε za = q ∧
      alexanderCollisionQuotientMk hε zb = e q

/-- Composing actual ordered interval transitions constructs literal
original trajectories on their union. Equality of the intermediate phase
is derived from actual incoming uniqueness, not from quotient equality
alone or a supplied compatibility certificate. -/
theorem OriginalIntervalTransition.trans {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {a b c : ℝ}
    {e f : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (first : OriginalIntervalTransition hε a b e)
    (second : OriginalIntervalTransition hε b c f)
    (hab : a ≤ b) (hbc : b ≤ c) :
    OriginalIntervalTransition hε a c (e.trans f) := by
  intro q source
  obtain ⟨sourceFirst, sourceSecond⟩ := source
  obtain ⟨Γ, u, v, original, firstStart, firstEnd, za, zb, atStart, atEnd,
    initial, intermediate⟩ := first q sourceFirst
  obtain ⟨Δ, u', v', other, secondStart, secondEnd, zb', zc, atStart', atEnd',
    intermediate', final⟩ := second (e q) sourceSecond
  have incoming : AllActiveContactsStrictIncoming ε zb.1.1 := by
    rw [← atEnd]
    exact original.allActiveContactsStrictIncoming hε firstEnd
  have incoming' : AllActiveContactsStrictIncoming ε zb'.1.1 := by
    rw [← atStart']
    exact other.allActiveContactsStrictIncoming hε secondStart
  have sameOrdinary : zb = zb' :=
    alexanderCollisionQuotientMk_injOn_strictIncoming hε incoming incoming'
      (intermediate.trans intermediate'.symm)
  have samePhase : Γ b = Δ b :=
    atEnd.trans ((congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1)
      sameOrdinary).trans atStart'.symm)
  have overlap := original.eqOn_inter_of_eq_at other hε firstEnd secondStart samePhase
  have glued := originalOnOpenInterval_glue_of_overlap original other firstEnd secondStart overlap
  have leftValue : originalRealPathGlue Γ Δ b a = za.1.1 := by
    rw [originalRealPathGlue, ite_eq_left hab]
    exact atStart
  have rightValue : originalRealPathGlue Γ Δ b c = zc.1.1 := by
    unfold originalRealPathGlue
    by_cases before : c ≤ b
    · rw [ite_eq_left before]
      have equal : c = b := le_antisymm before hbc
      rw [equal]
      exact samePhase.trans (equal ▸ atEnd')
    · rw [ite_eq_right before]
      exact atEnd'
  refine ⟨originalRealPathGlue Γ Δ b, u, v', glued,
    ⟨firstStart.1, hab.trans_lt secondStart.2⟩,
    ⟨firstEnd.1.trans_le hbc, secondEnd.2⟩,
    za, zc, leftValue, rightValue, initial, ?_⟩
  exact final

end Boltzmann.HardSphere
