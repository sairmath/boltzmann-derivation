module

public import Boltzmann.HardSphere.AlexanderOrdinaryFiniteWindowOpenness

/-!
# A genuine global original from all literal finite windows

Finite-window witnesses have actual incoming initial representatives of
one genuine quotient class. Incoming uniqueness therefore gives literal
phase agreement at zero. Two-sided local uniqueness identifies every
common observation. Choosing a sufficiently large integer window for each
real time consequently constructs one path which is locally equal to an
actual original around every time. Local primitive-law gluing proves all
global original laws, without a global-realization certificate.

This supplies the exact reverse inclusion needed to identify the global
physical carrier with the countable intersection of full window domains.
It does not replace that carrier by a merely sufficient residual subset.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter Set Topology
open scoped NNReal

/-- Membership in every full integer window constructs a literal
whole-real original with the same actual incoming initial quotient class.
No compatibility or global extension certificate is supplied. -/
theorem exists_realTimeOriginal_of_mem_all_ordinaryFiniteWindows
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : AlexanderCollisionQuotient d N ε hε)
    (windows : ∀ n : ℕ, q ∈ alexanderOrdinaryFiniteWindowDomain d N hε (n : ℝ≥0)) :
    ∃ Γ : ℝ → Boltzmann.Configuration d N,
      RealTimeOriginalHardSphereTrajectory ε Γ ∧
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        Γ 0 = z.1.1 ∧ alexanderCollisionQuotientMk hε z = q := by
  classical
  have witnesses (n : ℕ) : ∃ Δ : ℝ → Boltzmann.Configuration d N, ∃ a b : ℝ,
      a < -(n : ℝ) ∧ (n : ℝ) < b ∧
      OriginalHardSphereTrajectoryOnOpenInterval ε Δ a b ∧
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        Δ 0 = z.1.1 ∧ alexanderCollisionQuotientMk hε z = q := windows n
  choose paths leftEnd rightEnd before after originals states starts projects using witnesses
  have zeroTime (n : ℕ) : (0 : ℝ) ∈ Ioo (leftEnd n) (rightEnd n) := by
    have nonnegative : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor <;> linarith only [before n, after n, nonnegative]
  have common (m n : ℕ) : paths m 0 = paths n 0 := by
    have incoming (k : ℕ) : AllActiveContactsStrictIncoming ε (states k).1.1 := by
      rw [← starts k]
      exact (originals k).allActiveContactsStrictIncoming hε (zeroTime k)
    have same := alexanderCollisionQuotientMk_injOn_strictIncoming hε (incoming m) (incoming n)
      ((projects m).trans (projects n).symm)
    exact (starts m).trans
      ((congrArg (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) same).trans
        (starts n).symm)
  have observed (n : ℕ) (t : ℝ) (bound : |t| < (n : ℝ)) :
      t ∈ Ioo (leftEnd n) (rightEnd n) :=
    ⟨(before n).trans (abs_lt.mp bound).1, (abs_lt.mp bound).2.trans (after n)⟩
  have largeWindow (t : ℝ) : ∃ n : ℕ, |t| < (n : ℝ) := exists_nat_gt |t|
  choose index bounds using largeWindow
  let Γ : ℝ → Boltzmann.Configuration d N := fun t => paths (index t) t
  have original : RealTimeOriginalHardSphereTrajectory ε Γ := by
    apply realTimeOriginal_of_local_openInterval_realizations
    intro t
    refine ⟨leftEnd (index t), rightEnd (index t), paths (index t),
      observed (index t) t (bounds t), originals (index t), ?_⟩
    have center : t ∈ Ioo (-(index t : ℝ)) (index t : ℝ) := abs_lt.mp (bounds t)
    filter_upwards [isOpen_Ioo.mem_nhds center] with s near
    change paths (index s) s = paths (index t) s
    exact (originals (index s)).eq_at_of_eq_at (originals (index t)) hε
      (zeroTime (index s)) (zeroTime (index t)) (observed (index s) s (bounds s))
      ⟨(before (index t)).trans near.1, near.2.trans (after (index t))⟩
      (common (index s) (index t))
  exact ⟨Γ, original, states 0, (common (index 0) 0).trans (starts 0), projects 0⟩

end Boltzmann.HardSphere
