module

public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Governing

/-!
# Strictly completed atoms of an actual associated reduction

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.8 and 3.17,
printed pages 27--28 and 30. An actual reduction already orders each
parent strictly after its child. Its literal atoms whose event times are
strictly earlier than a query therefore form a descendant-closed finite
subset. At the time of any actual C-atom, that atom is not completed and
every proper descendant is completed: the exact enabled-atom clause of
the printed governing gate follows, without an assumed readiness rule.

This is not yet a history-reduction construction. The finite atom subset
must still be realized with its exact cut/free-end carriers, and its
history-locality, layer convention and particle labeling must be proved.
No prefix oracle, full governing gate or prescribed dynamics is claimed.
For a prescribed C-molecule there are no O-atoms in the completed subset;
the elementary order statements themselves also apply to general data.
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
  (r : AssociatedTopologicalReduction data epsilon gamma tau)

/-- The literal finite set of ambient atoms strictly before the query. -/
def completedBefore (query : ℝ≥0) : AtomSubmolecule data :=
  Finset.univ.filter (fun atom ↦ r.events.eventTime atom < query)

/-- The one-step actual event order extends to every nonempty parent path. -/
theorem eventTime_lt_of_precedes {lower upper : data.incidence.Atom}
    (hprecedes : data.incidence.Precedes lower upper) :
    r.events.eventTime lower < r.events.eventTime upper := by
  change Relation.TransGen data.incidence.Parent upper lower at hprecedes
  induction hprecedes using Relation.TransGen.trans_induction_on with
  | single hparent => exact r.parent_time_order hparent
  | trans _ _ hfirst hsecond => exact lt_trans hsecond hfirst

/-- The actual strict-past atom set contains every descendant of each of
its members, with the reflexive descendant convention retained. -/
theorem completedBefore_descendant_closed (query : ℝ≥0)
    {atom descendant : data.incidence.Atom}
    (hatom : atom ∈ r.completedBefore query)
    (hdescendant : data.incidence.IsDescendant descendant atom) :
    descendant ∈ r.completedBefore query := by
  have htime : r.events.eventTime atom < query := by
    simpa only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and] using hatom
  rcases (data.incidence.isDescendant_iff_eq_or_precedes descendant atom).mp
      hdescendant with rfl | hprecedes
  · exact hatom
  · have hbefore := lt_trans (r.eventTime_lt_of_precedes hprecedes) htime
    simpa only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and] using hbefore

/-- Every represented C-atom satisfies the literal next-atom readiness
clause at its own event time, before inserting that event into the past. -/
theorem isEnabledNextCollisionAtom_completedBefore
    (atom : data.incidence.CollisionAtom) :
    IsEnabledNextCollisionAtom data
      (r.completedBefore (r.events.eventTime atom.1)) atom.1 := by
  refine ⟨atom.2, ?_, ?_⟩
  · simp only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and,
      lt_self_iff_false, not_false_eq_true]
  · intro descendant hdescendant
    rcases (mem_properDescendantsOf data atom.1 descendant).mp hdescendant with
      ⟨hne, hdescendant⟩
    have hprecedes :=
      ((data.incidence.isDescendant_iff_eq_or_precedes descendant atom.1).mp
        hdescendant).resolve_left hne
    have htime := r.eventTime_lt_of_precedes hprecedes
    simpa only [completedBefore, Finset.mem_filter, Finset.mem_univ, true_and] using htime

end

end Boltzmann.Molecule.AssociatedTopologicalReduction
