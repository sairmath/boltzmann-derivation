module

public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.Molecule.AssociatedReductionCollisionTimeInjectivity

/-!
# Actual E-reductions enumerate every pre-collisional time

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and 4.1,
Remark 4.2 and Appendix A, printed pages 27--28, 35 and 186--188.
An EXISTING E-dynamics certificate has the constant-true governing gate.
Its already proved collision iff and absence of overlap events imply that
any actual associated reduction of that SAME trajectory is C-only.

The reduction's original collision-occurrence equivalence then associates
every pre-collisional time in its ORIGINAL closed local window to a unique
original C-atom. The exact ordered physical labels and normal are retained
in the premise; the conclusion identifies the time, not a newly chosen
normal or a separately assumed molecular pair. In particular, no actual
pre-collision can occur at an unlisted time. The paper's non-strict incoming
sign is unchanged; no strictness or no-missed-contact assumption is added.

Actual event and absolute-clock injectivity are consequences of the same
C-only reduction, not genericity hypotheses. These results do not construct
E-dynamics or a reduction, prove separation or E/O comparison, identify a
post-collision frontier at its incoming left endpoint, or establish a
governed chronological partition or selected-flow measurability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

variable {d N : ℕ} {data : MoleculeData} {epsilon : ℝ} {tau : ℝ≥0}
  {z0 : Configuration d N}

/-- Every original atom in an actual reduction of the SAME certified
E-trajectory is C: an O-atom would supply an actual forbidden overlap. -/
theorem associatedReduction_isCMolecule
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau) :
    data.incidence.IsCMolecule := by
  intro atom
  cases kind : data.incidence.atomKind atom with
  | C => rfl
  | O =>
      let event := r.events.overlapEmbedding ⟨atom, kind⟩
      obtain ⟨first, second, normal, _pair, overlap⟩ := event.overlapAtUnorderedPair
      exact (certificate.not_overlapAt event.time ⟨first, second, normal, overlap⟩).elim

/-- The actual event times of this E-reduction are injective because its
original atoms are all C and its collision correspondence is bijective. -/
theorem associatedReduction_eventTime_injective
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau) :
    Function.Injective r.events.eventTime :=
  r.eventTime_injective_of_isCMolecule (certificate.associatedReduction_isCMolecule r)

/-- Adding the SAME original clock origin preserves the derived event-time
injectivity; no independent absolute-time ordering premise is supplied. -/
theorem associatedReduction_absoluteClockAtomTimes_injective
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau) :
    Function.Injective r.absoluteClockAtomTimes :=
  r.absoluteClockAtomTimes_injective_of_isCMolecule
    (certificate.associatedReduction_isCMolecule r)

/-- Every actual pre-collision in the ORIGINAL closed reduction window has
one and only one original C-atom at that exact time. Existence uses the
already proved E gate and the SAME stored collision-occurrence equivalence. -/
theorem associatedReduction_collisionAtom_existsUnique_of_precollisional
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    {time : ℝ≥0} (window : time ∈ associatedReductionTimeWindow data tau)
    {first second : Fin N} {normal : Velocity d}
    (contact : PrecollisionalAt epsilon certificate.trajectory time first second normal) :
    ∃! atom : data.incidence.CollisionAtom, r.events.eventTime atom.1 = time := by
  have collision : CollisionAt epsilon certificate.trajectory time :=
    (certificate.collisionAt_iff_exists_precollisional time).mpr
      ⟨first, second, normal, contact⟩
  let event : CollisionOccurrenceOn epsilon certificate.trajectory
      (associatedTransportTime data tau) := ⟨time, window, collision⟩
  let atom := r.events.collisionEquiv.symm event
  have atomTime : r.events.eventTime atom.1 = time := by
    calc
      r.events.eventTime atom.1 = (r.events.collisionEquiv atom).time :=
        r.events.collision_time atom
      _ = event.time := congrArg CollisionOccurrenceOn.time
        (r.events.collisionEquiv.apply_symm_apply event)
      _ = time := rfl
  refine ⟨atom, atomTime, ?_⟩
  intro other otherTime
  apply Subtype.ext
  exact certificate.associatedReduction_eventTime_injective r
    (otherTime.trans atomTime.symm)

/-- At any time in the original window omitted by the actual atom-time
enumeration, NO ordered physical pair has a pre-collisional witness. This
is a derived gap consequence, not a no-missed-contact field or hypothesis. -/
theorem associatedReduction_not_precollisional_of_no_eventTime
    (certificate : ExtendedDynamicsCertificate epsilon z0)
    (r : AssociatedTopologicalReduction data epsilon certificate.trajectory tau)
    {time : ℝ≥0} (window : time ∈ associatedReductionTimeWindow data tau)
    (unlisted : ∀ atom : data.incidence.Atom, r.events.eventTime atom ≠ time)
    (first second : Fin N) (normal : Velocity d) :
    ¬ PrecollisionalAt epsilon certificate.trajectory time first second normal := by
  intro contact
  obtain ⟨atom, atomTime, _unique⟩ :=
    certificate.associatedReduction_collisionAtom_existsUnique_of_precollisional r window contact
  exact unlisted atom.1 atomTime

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
