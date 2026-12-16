module

public import Boltzmann.HardSphere.BFKSubsystemWindowExtraction
public import Boltzmann.HardSphere.BFKCollisionBound

/-!
# The genuine BFK bound for an isolated particle subset in a time window

The finite-carrier kernel constructs its restricted physical path and
applies BFK with the ACTUAL subset cardinality. Neither a restricted
certificate nor a collision-count estimate is a premise. No Section 15
particle grouping, molecule counting or Proposition 15.2 is proved here.

Port note: this is the kernel theorem of the module of the same name on
the unmerged branch commit `8d780c695` ("Prove isolated subsystem BFK
bounds on exact time windows"), with its statement and proof unchanged.
The branch module's original-trajectory consumers and window-kind wrappers
are not ported, because the only consumer on the Theorem 1 path is the
E-dynamics certificate specialization in
`Boltzmann.HardSphere.Section15QuantitativeBFKWindow`, which uses this kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal

/-- The finite-carrier kernel counts real internal collisions, using a
constructed subsystem path rather than the parent's larger BFK constant.
Empty event sets, including empty and singleton particle subsets, need no
inhabitant of the finite-path certificate's auxiliary label fields. -/
theorem subsystemCollisionCount_le_bFKCollisionBound {d N : ℕ} {ε : ℝ}
    {γ : RawTrajectory d N} (positive : 0 < ε)
    (admissible : AdmissibleTrajectory ε γ) (free : FreeFlightTrajectory ε γ)
    (S : Finset (Fin N)) (W : Set ℝ≥0) (connected : OrdConnected W)
    (isolated : NoCrossBoundaryCollisions ε γ S W)
    (finite : (subsystemCollisionTimes ε γ S W).Finite) :
    ((subsystemCollisionTimes ε γ S W).ncard : ℝ) ≤ bFKCollisionBound S.card := by
  by_cases nonempty : (subsystemCollisionTimes ε γ S W).Nonempty
  · obtain ⟨p, count, _realization⟩ :=
      exists_subsystemPhysicalPath admissible free S W connected isolated finite nonempty
    rw [← count]
    exact p.collisionCount_le_bFKCollisionBound positive
  · have empty := Set.not_nonempty_iff_eq_empty.mp nonempty
    rw [empty, Set.ncard_empty, Nat.cast_zero]
    exact bFKCollisionBound_nonneg S.card

end Boltzmann.HardSphere
