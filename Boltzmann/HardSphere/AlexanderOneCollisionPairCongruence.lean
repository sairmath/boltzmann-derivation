module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse

/-!
# Exact selected-pair locality of the actual collision formulas

The actual relative position and velocity of a fixed ordered pair depend
only on the two literal phase values at those labels. Their computed
smaller root and oriented normal therefore agree when those same two
phase values agree. The actual branch then agrees at either selected
coordinate. Actual velocity reversal preserves those two equalities,
so the already defined inverse agrees at the selected coordinates too.

No equality is asserted at an unrelated label: its free-flight output
still depends on its own possibly different input phase. In particular,
these lemmas do not treat a full matching trajectory as a single-pair
branch on all particles.

The diameter and observation time are arbitrary real parameters. There
is no root-domain, horizon, nonoverlap, contact, distinctness, incoming
sign or trajectory-realization premise. The existing literal functions
are used without replacement extensions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

/-- Equality of the actual two selected phase values identifies the
computed smaller root for that same ordered pair. -/
theorem oneCollisionTime_eq_of_pair_eq {d N : ℕ}
    (ε : ℝ) (i j : Fin N) (z w : Boltzmann.Configuration d N)
    (first : z i = w i) (second : z j = w j) :
    oneCollisionTime ε i j z = oneCollisionTime ε i j w := by
  unfold oneCollisionTime oneCollisionRelativePosition oneCollisionRelativeVelocity
  rw [first, second]

/-- The same two actual phase equalities identify the literal oriented
normal, including degenerate values of the fixed algebraic parameters. -/
theorem oneCollisionNormal_eq_of_pair_eq {d N : ℕ}
    (ε : ℝ) (i j : Fin N) (z w : Boltzmann.Configuration d N)
    (first : z i = w i) (second : z j = w j) :
    oneCollisionNormal ε i j z = oneCollisionNormal ε i j w := by
  unfold oneCollisionNormal oneCollisionRelativePosition oneCollisionRelativeVelocity
  rw [first, second]

/-- At either of the two selected labels, the actual branch depends
only on those two input phases. No conclusion is made for another label,
and no distinctness or physical-domain assumption is required. -/
theorem oneCollisionBranch_apply_eq_of_pair_eq {d N : ℕ}
    (ε t : ℝ) (i j k : Fin N) (z w : Boltzmann.Configuration d N)
    (first : z i = w i) (second : z j = w j) (selected : k = i ∨ k = j) :
    oneCollisionBranch ε t i j z k = oneCollisionBranch ε t i j w k := by
  have time := oneCollisionTime_eq_of_pair_eq ε i j z w first second
  have normal := oneCollisionNormal_eq_of_pair_eq ε i j z w first second
  rcases selected with rfl | rfl
  all_goals simp only [oneCollisionBranch, time, normal, first, second]

/-- Selected-coordinate locality of the actual inverse formula follows
through the genuine reversed inputs and final velocity reversal. Only
the same selected phase values are compared; unrelated inputs need not
agree and the full output configurations are not identified. -/
theorem oneCollisionInverse_apply_eq_of_pair_eq {d N : ℕ}
    (ε t : ℝ) (i j k : Fin N) (z w : Boltzmann.Configuration d N)
    (first : z i = w i) (second : z j = w j) (selected : k = i ∨ k = j) :
    oneCollisionInverse ε t i j z k = oneCollisionInverse ε t i j w k := by
  have reversedFirst : reverseConfigurationVelocities z i = reverseConfigurationVelocities w i := by
    change ((z i).1, -(z i).2) = ((w i).1, -(w i).2)
    rw [first]
  have reversedSecond : reverseConfigurationVelocities z j = reverseConfigurationVelocities w j := by
    change ((z j).1, -(z j).2) = ((w j).1, -(w j).2)
    rw [second]
  have branch := oneCollisionBranch_apply_eq_of_pair_eq ε t i j k
    (reverseConfigurationVelocities z) (reverseConfigurationVelocities w)
    reversedFirst reversedSecond selected
  exact congrArg (fun p : Boltzmann.PhasePoint d => (p.1, -p.2)) branch

end Boltzmann.HardSphere
