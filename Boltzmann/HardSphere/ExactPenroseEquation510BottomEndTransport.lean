module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterLineBridge

/-!
# Discharge of the bottom-end transport boundary

The certified bottom end of a particle line transports along one O-atom
deletion: the surgery's bottom-end equivalence maps the source bottom end
to a target bottom end on the mapped line, and uniqueness of the bottom
end on a line identifies it with the target's certified selection.  The
complete-deletion version follows by chain induction, and the named
bottom-end transport boundary of the reconstruction line bridge holds for
every complete deletion.

Everything here is proved; no boundary is consumed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The certified bottom end of a line transports along one O-atom
deletion. -/
theorem definition57ODeletion_bottomEndOf_map
    {source target : MoleculeData} (deletion : ODeletion source target)
    (hsource : source.WellFormed) (htarget : target.WellFormed)
    (line : source.incidence.Line) :
    (htarget.lineEndWellFormed.bottomEndOf (deletion.lineEquiv line)).1 =
      deletion.edgeMap
        ((hsource.lineEndWellFormed.bottomEndOf line).1) :=
  (htarget.lineEndWellFormed.existsUnique_bottomEnd
      (deletion.lineEquiv line)).unique
    ⟨(htarget.lineEndWellFormed.bottomEndOf (deletion.lineEquiv line)).2,
      htarget.lineEndWellFormed.lineOfEdge_bottomEndOf
        (deletion.lineEquiv line)⟩
    ⟨by
      rw [← deletion.bottomEndEquiv_edge]
      exact (deletion.bottomEndEquiv
        (hsource.lineEndWellFormed.bottomEndOf line)).2,
      by
      rw [deletion.lineOfEdge_map]
      exact congrArg deletion.lineEquiv
        (hsource.lineEndWellFormed.lineOfEdge_bottomEndOf line)⟩

/-- The certified bottom end of a line transports along a complete
deletion sequence. -/
theorem definition57AllODeletion_bottomEndOf_map
    {source target : MoleculeData} (deletion : AllODeletion source target) :
    ∀ (hsource : source.WellFormed) (htarget : target.WellFormed)
      (line : source.incidence.Line),
    (htarget.lineEndWellFormed.bottomEndOf
        (AllODeletion.lineEquiv deletion line)).1 =
      definition57AllODeletionEdgeMap deletion
        ((hsource.lineEndWellFormed.bottomEndOf line).1) := by
  induction deletion with
  | done data _ _ =>
      intro hsource htarget line
      exact (htarget.lineEndWellFormed.existsUnique_bottomEnd _).unique
        ⟨(htarget.lineEndWellFormed.bottomEndOf _).2,
          htarget.lineEndWellFormed.lineOfEdge_bottomEndOf _⟩
        ⟨(hsource.lineEndWellFormed.bottomEndOf line).2,
          hsource.lineEndWellFormed.lineOfEdge_bottomEndOf line⟩
  | @step src mid tgt first rest ih =>
      intro hsource htarget line
      exact (ih first.targetWellFormed htarget (first.lineEquiv line)).trans
        (congrArg (definition57AllODeletionEdgeMap rest)
          (definition57ODeletion_bottomEndOf_map first hsource
            first.targetWellFormed line))

/-- The named bottom-end transport boundary of the reconstruction line
bridge holds for every complete deletion. -/
theorem definition57AllODeletionBottomEndTransport_proved
    {source target : MoleculeData} (deletion : AllODeletion source target)
    (hsource : source.WellFormed) (htarget : target.WellFormed) :
    Definition57AllODeletionBottomEndTransport deletion hsource htarget :=
  fun line =>
    definition57AllODeletion_bottomEndOf_map deletion hsource htarget line

end

end Boltzmann.HardSphere
