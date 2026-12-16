module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.HardSphere.RegularTrajectory

/-!
# Finiteness supplied by the genuine associated reduction itself

Source: Definition 3.8(1), pp.27--28, arXiv:2408.07818v3.
The actual collision equivalence identifies the complete original closed
collision-time set with the image of the finite C-atom carrier. Thus no
separate finite-history assumption is needed on that window. Global
admissibility is still explicit: the source reduction only supplies local
admissibility and cannot justify a claim about an arbitrary future.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AssociatedTopologicalReduction
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {tau : ℝ≥0}
  (reduction : AssociatedTopologicalReduction data epsilon gamma tau)

include reduction

/-- The exact closed collision-time set is the image of the actual
C-atoms, including both boundary times. -/
theorem section5_collisionTimesUpTo_eq_range :
    collisionTimesUpTo epsilon gamma (associatedTransportTime data tau) =
      Set.range (fun atom : data.incidence.CollisionAtom =>
        (reduction.events.collisionEquiv atom).time) := by
  ext time
  constructor
  · rintro ⟨collision, bound⟩
    let event : CollisionOccurrenceOn epsilon gamma (associatedTransportTime data tau) :=
      ⟨time, ⟨⟨zero_le, bound⟩, collision⟩⟩
    refine ⟨reduction.events.collisionEquiv.symm event, ?_⟩
    simp only [Equiv.apply_symm_apply]
    rfl
  · rintro ⟨atom, rfl⟩
    exact ⟨(reduction.events.collisionEquiv atom).collisionAt,
      (reduction.events.collisionEquiv atom).time_mem_window.2⟩

/-- Finiteness follows from the finite actual atom carrier, not BFK or an
almost-everywhere assertion. -/
theorem section5_collisionTimesUpTo_finite :
    (collisionTimesUpTo epsilon gamma (associatedTransportTime data tau)).Finite := by
  rw [reduction.section5_collisionTimesUpTo_eq_range]
  exact Set.finite_range _

/-- With explicit global admissibility, the genuine reduction supplies the
finite-history witness at every query in its original closed horizon. -/
theorem section5_regularTrajectoryOn_of_admissible
    (admissible : AdmissibleTrajectory epsilon gamma)
    (query : ℝ≥0) (bound : query ≤ associatedTransportTime data tau) :
    RegularTrajectoryOn epsilon gamma query := by
  exact (RegularTrajectoryOn.mk admissible reduction.section5_collisionTimesUpTo_finite).mono bound

/-- The exact closed-horizon collision count equals the number of C-atoms.
No factor for ordered pair orientations or total atoms is inserted. -/
theorem section5_collisionCount_eq_collisionAtom_card
    (regular : RegularTrajectoryOn epsilon gamma (associatedTransportTime data tau)) :
    regular.collisionCount = Fintype.card data.incidence.CollisionAtom := by
  classical
  change (collisionTimesUpTo epsilon gamma (associatedTransportTime data tau)).ncard = _
  rw [reduction.section5_collisionTimesUpTo_eq_range]
  rw [← Nat.card_eq_fintype_card]
  apply Set.ncard_range_of_injective
  intro first second same
  apply reduction.events.collisionEquiv.injective
  exact Subtype.ext same

end
end Boltzmann.Molecule.AssociatedTopologicalReduction
