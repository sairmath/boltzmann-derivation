module

public import Boltzmann.HardSphere.RootedPenroseCreationDeletion
public import Boltzmann.HardSphere.RootedPenroseRetainedRerooting
public import Boltzmann.Molecule.ODeletionComponentRestrictionNormalization

/-!
# Complete O-deletion on the physical equation-(5.26) retained image

Every retained molecule actually produced from an equation-(5.25) creation
trace is a restriction to whole components.  The trace supplies a complete
O-deletion of the full created target, component restriction preserves the
exact local deletion domain, and external rerooting does not change incidence.
Thus the retained image used by equation (5.26) is completely O-deletable.

This result is support-relative.  It does not assert that an arbitrary static
exact-`F` representative lies in the equation-(5.26) image.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510RetainedDiscardedRestrictionRealization

/-- The retained equation-(5.26) restriction of a creation trace remains in
the exact local domain of complete O-deletion. -/
theorem retainedWithExternalRoots_noFixedEndIncidentToOAtom
    {N ell s Lambda : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell}
    {s_le_N : s ≤ N}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    {trace : Definition510CreationTrace base F.1 schedule target}
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    NoFixedEndIncidentToOAtom
      realization.retainedWithExternalRoots.data := by
  have sourceNoFixed : NoFixedEndIncidentToOAtom target.data :=
    trace.allODeletion.source_noFixedEndIncidentToOAtom
  exact realization.retainedRestriction.target_noFixedEndIncidentToOAtom
    sourceNoFixed

/-- Consequently every retained restriction actually produced in the
equation-(5.26) split has a complete O-deletion. -/
theorem retainedWithExternalRoots_allODeletedCMolecule_nonempty
    {N ell s Lambda : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell}
    {s_le_N : s ≤ N}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {schedule : Definition510OverlapSchedule base F.1}
    {target : LabeledMolecule}
    {trace : Definition510CreationTrace base F.1 schedule target}
    (realization :
      Definition510RetainedDiscardedRestrictionRealization F trace) :
    Nonempty (AllODeletedCMolecule
      realization.retainedWithExternalRoots.data) :=
  allODeletedCMolecule_nonempty_of_noFixedEndIncidentToOAtom
    realization.retainedWithExternalRoots.data
    realization.retainedWithExternalRoots.wellFormed
    realization.retainedWithExternalRoots_noFixedEndIncidentToOAtom

end Definition510RetainedDiscardedRestrictionRealization

end

end Boltzmann.HardSphere
