module

public import Boltzmann.HardSphere.AlexanderOriginalIntervalTransitionVolume

/-!
# Genuine value uniqueness across actual interval transition maps

Two independently constructed partial maps with literal original
witnesses agree at every common source point. Incoming quotient
uniqueness first gives equality of their initial phases; two-sided
original uniqueness then identifies the terminal phases. Inverting the
same witnesses proves joint injectivity even for different partial maps.

This is the physical compatibility needed to assemble one finite-time
shift on the entire full-window domain. No map compatibility premise,
cardinality argument or global-core membership is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Independently constructed original interval maps agree at every
common source point, including points outside the global invariant core. -/
theorem OriginalIntervalTransition.eq_of_common_source
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e f : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (first : OriginalIntervalTransition hε a b e)
    (second : OriginalIntervalTransition hε a b f)
    {q : AlexanderCollisionQuotient d N ε hε}
    (inFirst : q ∈ e.source) (inSecond : q ∈ f.source) : e q = f q := by
  obtain ⟨Γ, u, v, original, firstStart, firstEnd, za, zb, atStart, atEnd,
    initial, final⟩ := first q inFirst
  obtain ⟨Δ, u', v', other, secondStart, secondEnd, za', zb', atStart', atEnd',
    initial', final'⟩ := second q inSecond
  have incoming : AllActiveContactsStrictIncoming ε za.1.1 := by
    rw [← atStart]
    exact original.allActiveContactsStrictIncoming hε firstStart
  have incoming' : AllActiveContactsStrictIncoming ε za'.1.1 := by
    rw [← atStart']
    exact other.allActiveContactsStrictIncoming hε secondStart
  have same := alexanderCollisionQuotientMk_injOn_strictIncoming hε incoming incoming'
    (initial.trans initial'.symm)
  have startPhase : Γ a = Δ a := atStart.trans
    ((congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) same).trans atStart'.symm)
  have endPhase := original.eq_at_of_eq_at other hε firstStart secondStart firstEnd secondEnd startPhase
  have endOrdinary : zb = zb' := by
    apply Subtype.ext
    apply Subtype.ext
    exact atEnd.symm.trans (endPhase.trans atEnd')
  exact final.symm.trans ((congrArg (alexanderCollisionQuotientMk hε) endOrdinary).trans final')

/-- Equal outputs of any two original interval maps force equal
incoming inputs. Actual inverse witnesses prove this on their genuine
targets, with no global realization or cardinality premise. -/
theorem OriginalIntervalTransition.eq_of_eq_outputs
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {a b : ℝ}
    {e f : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (first : OriginalIntervalTransition hε a b e)
    (second : OriginalIntervalTransition hε a b f)
    {q r : AlexanderCollisionQuotient d N ε hε}
    (inFirst : q ∈ e.source) (inSecond : r ∈ f.source)
    (same : e q = f r) : q = r := by
  have target : e q ∈ f.target := by
    rw [same]
    exact f.map_source inSecond
  have inverses := first.symm.eq_of_common_source second.symm (e.map_source inFirst) target
  rw [e.left_inv inFirst, same, f.left_inv inSecond] at inverses
  exact inverses

end Boltzmann.HardSphere
