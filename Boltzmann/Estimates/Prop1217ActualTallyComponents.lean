module

public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory
public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Cutting.UpRunSequence

/-!
# The actual component list and its earlier atoms

Read each component at its recorded cutting state.  The free-first tree
order used by the physical data implies membership in the actual earlier
component list, including when the prior atom was specified in a subset
of an earlier piece.  No new cutting sequence or physical data is chosen.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The component cut at each recorded state of this same tally. -/
def q1217TallyComponents {M : RawIncidence} (T : M.proposition1217Tally) : M.CutMolecule :=
  T.steps.map fun sa => (CutComponent.remainderOf M sa.1).piece sa.2

private theorem support_iff {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (n : M.Atom) :
    n ∈ (q1217StepsCutTree M steps).support ↔ ∃ sa ∈ steps, n ∈ sa.2 := by
  induction steps with
  | nil => simp [q1217StepsCutTree]
  | cons sa rest ih => simp [q1217StepsCutTree, ih]

private theorem prior_atom_in_take {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom))
    (disjoint : steps.Pairwise fun sa sb => Disjoint sa.2 sb.2)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom}
    (atIndex : steps[i]? = some sa) (nonempty : sa.2.Nonempty)
    {A : Finset M.Atom} (order : M.CutPrecedes (q1217StepsCutTree M steps) A sa.2)
    {n : M.Atom} (member : n ∈ A) : ∃ sb ∈ steps.take i, n ∈ sb.2 := by
  induction steps generalizing i with
  | nil => simp at atIndex
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp disjoint
    cases i with
    | zero =>
      have same : first = sa := by simpa using atIndex
      subst first
      have impossible (subset : sa.2 ⊆ (q1217StepsCutTree M rest).support) : False := by
        obtain ⟨a, inPiece⟩ := nonempty
        obtain ⟨sb, inRest, inOther⟩ := (support_iff rest a).mp (subset inPiece)
        exact Finset.disjoint_left.mp (head sb inRest) inPiece inOther
      cases order with
      | split _ subset => exact (impossible subset).elim
      | free order => cases order
      | fixed order => exact (impossible (M.cutPrecedes_subset _ order).2).elim
    | succ i =>
      have next : rest[i]? = some sa := by simpa using atIndex
      cases order with
      | split subset _ => exact ⟨first, by simp, subset member⟩
      | free order => cases order
      | fixed order =>
        obtain ⟨sb, before, atom⟩ := ih tail next order
        exact ⟨sb, by simpa only [List.take_succ_cons, List.mem_cons] using Or.inr before, atom⟩

/-- A prior atom in the actual tree belongs to a piece strictly before
the current step in the recorded list. -/
theorem q1217_actual_prior_atom_step {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    {n : M.Atom} (prior : M.PriorAtom (q1217_actual_tally_splittingData D T) sa.2 n) :
    ∃ sb ∈ T.steps.take i, n ∈ sb.2 := by
  obtain ⟨A, order, member⟩ := prior
  exact prior_atom_in_take T.steps (q1217_run_pairwise_disjoint T.toproposition1217Run)
    atIndex (proposition1217_pieceIsElementary_nonempty
      (T.elementary sa (List.mem_of_getElem? atIndex))) order member

/-- The same earlier step is literally a Definition 9.4 component. -/
theorem q1217_actual_prior_atom_component {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    {n : M.Atom} (prior : M.PriorAtom (q1217_actual_tally_splittingData D T) sa.2 n) :
    ∃ X ∈ (q1217TallyComponents T).take i, n ∈ X.atoms := by
  obtain ⟨sb, before, member⟩ := q1217_actual_prior_atom_step D T atIndex prior
  refine ⟨(CutComponent.remainderOf M sb.1).piece sb.2, ?_, member⟩
  rw [q1217TallyComponents, ← List.map_take]
  exact List.mem_map.mpr ⟨sb, before, rfl⟩

/-- Every recorded component has its actual elementary shape. -/
theorem q1217_actual_tally_component_elementary {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (T : M.proposition1217Tally) {X : M.CutComponent} (member : X ∈ q1217TallyComponents T) :
    X.IsElementary := by
  obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp member
  exact (CutComponent.piece_remainderOf_isElementary_iff M path acyclic regular sa.1 sa.2).mpr
    (T.elementary sa inSteps)

end Boltzmann.HardSphere
