module

public import Boltzmann.Molecule.Section14PairCreatorGeometry

/-!
# Free references on the literal first-pair prefix

The record retains the position of a three-piece and an actual free port.
Its nonserial condition is required only for a later reference; the root
reference is the first cut. Newly created fixed ends supply all these data
from the actual recorded DOWN execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Classical
noncomputable section

/-- An earlier three-piece and its actual free reference, with its literal
position in the first-pair prefix. -/
structure Section14FreeReference (M : RawIncidence)
    (steps : List (Finset M.Atom × Finset M.Atom)) where
  before : List (Finset M.Atom × Finset M.Atom)
  remaining : Finset M.Atom
  creator : M.Atom
  after : List (Finset M.Atom × Finset M.Atom)
  port : M.Port
  record : steps = before ++ (remaining, {creator}) :: after
  three : M.PieceIsThree remaining {creator}
  owner : M.portAtom port = creator
  free : ((CutComponent.remainderOf M remaining).piece {creator}).IsFreePort port
  later_nonserial : before ≠ [] → ∀ fixed : M.Port,
    M.portAtom fixed = creator → M.portForm remaining fixed = .nonemptyEnd .fixed →
      M.atomKind creator = .O → ¬ M.SerialPortsAt port fixed

private theorem recorded_subset {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin) : fin.remaining ⊆ st.remaining := by
  induction run with
  | nil _ => exact Finset.Subset.refl _
  | bookkeeping step _ _ ih => exact ih.trans (M.downStep_remaining_subset step)
  | cut step _ _ ih => exact ih.trans (M.downStep_remaining_subset step)

/-- An atom appearing in any recorded cut no longer survives at the end
of that literal DOWN prefix. -/
theorem section14_recorded_down_removed {M : RawIncidence} {st fin : DownState M}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin)
    (entry : Finset M.Atom × Finset M.Atom) (member : entry ∈ steps)
    {atom : M.Atom} (cut : atom ∈ entry.2) : atom ∉ fin.remaining := by
  induction run with
  | nil _ => exact False.elim (List.not_mem_nil member)
  | bookkeeping _ _ _ ih => exact ih member
  | @cut st next fin A steps step _ tail ih =>
      rcases List.mem_cons.mp member with equal | member
      · have atCut : atom ∈ A := by simpa only [equal] using cut
        have removed : atom ∉ next.remaining := by
          cases step <;> simp_all
        exact fun survives => removed (recorded_subset tail survives)
      · exact ih member

/-- Every fixed end created during the prefix has an actual earlier free
reference, including the nonserial condition used by Definition 9.4. -/
theorem section14_down_created_reference (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {st fin : DownState M} {steps : List (Finset M.Atom × Finset M.Atom)}
    (run : M.proposition133DownRecordedRun st steps fin)
    (threes : ∀ entry ∈ steps, M.PieceIsThree entry.1 entry.2)
    {fixed : M.Port} (survives : M.portAtom fixed ∈ fin.remaining)
    (initial : M.portForm st.remaining fixed ≠ .nonemptyEnd .fixed)
    (form : M.portForm fin.remaining fixed = .nonemptyEnd .fixed) :
    ∃ ref : Section14FreeReference M steps,
      M.SameMaximalOvSegment (M.portEdge fixed) (M.portEdge ref.port) ∧
      ref.creator ∉ fin.remaining := by
  obtain ⟨before, after, S, creator, port, record, three, owner, same, sees, intact, different, free⟩ :=
    M.section14_down_fixed_port_creator path acyclic regular run threes survives initial form
  let ref : Section14FreeReference M steps :=
    ⟨before, S, creator, after, port, record, three, owner, free, fun _ fixed fixedOwner fixedForm isO =>
      M.section14_creator_not_serial path regular owner fixedOwner different sees
        ((M.segmentIntact_congr S same).mp intact) fixedForm isO⟩
  refine ⟨ref, same, ?_⟩
  exact section14_recorded_down_removed run (S, {creator})
    (by rw [record]; exact List.mem_append_right _ List.mem_cons_self) (Finset.mem_singleton_self _)

end
end Boltzmann.Molecule.RawIncidence
