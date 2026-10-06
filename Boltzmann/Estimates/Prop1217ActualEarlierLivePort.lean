module

public import Boltzmann.Estimates.Prop1217ActualTallyComponents

/-!
# Prior witnesses have actual earlier live ports

Every atom of an elementary component has positive degree.  Consequently
the time clause's prior atom has a live port in its actual earlier
component.  For a specified prior free end or bond, the exact recorded
port is live in that same component.  Both conclusions use the existing
tally history rather than a separate chronological premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem elementary_live_port {M : RawIncidence} {X : M.CutComponent}
    (elementary : X.IsElementary) {n : M.Atom} (member : n ∈ X.atoms) :
    ∃ p : M.Port, M.portAtom p = n ∧ X.IsLivePort p := by
  classical
  have positive : 0 < X.degree n := by
    rcases elementary with two | three | four | pairThree | pairFour
    · obtain ⟨a, atoms, degree, _⟩ := two
      have same : n = a := Finset.mem_singleton.mp (atoms ▸ member)
      simp [same, degree]
    · obtain ⟨a, atoms, degree⟩ := three
      have same : n = a := Finset.mem_singleton.mp (atoms ▸ member)
      simp [same, degree]
    · obtain ⟨a, atoms, degree⟩ := four
      have same : n = a := Finset.mem_singleton.mp (atoms ▸ member)
      simp [same, degree]
    · obtain ⟨a, b, _, atoms, _, first, second⟩ := pairThree
      have which : n = a ∨ n = b := by simpa [atoms] using member
      rcases which with rfl | rfl <;> simp [first, second]
    · obtain ⟨a, b, _, atoms, _, first, second⟩ := pairFour
      have which : n = a ∨ n = b := by simpa [atoms] using member
      rcases which with rfl | rfl <;> simp [first, second]
  obtain ⟨p, nonfixed⟩ := Finset.card_pos.mp positive
  obtain ⟨atAtom, form⟩ := Finset.mem_filter.mp nonfixed
  have owner := (M.mem_portsAtAtom n p).mp atAtom
  exact ⟨p, owner, owner ▸ member, form⟩

/-- The original time clause's prior atom has an actual live port in the
earlier part of this very component list. -/
theorem q1217_actual_prior_atom_live_port {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    {n : M.Atom} (prior : M.PriorAtom (q1217_actual_tally_splittingData D T) sa.2 n) :
    ∃ p : M.Port, GoodnessContext.EarlierLivePort ((q1217TallyComponents T).take i) n p := by
  obtain ⟨X, before, member⟩ := q1217_actual_prior_atom_component D T atIndex prior
  obtain ⟨p, owner, live⟩ := elementary_live_port
    (q1217_actual_tally_component_elementary path acyclic regular T
      (List.mem_of_mem_take before)) member
  exact ⟨p, X, before, member, owner, live⟩

private theorem same_step_of_atom {M : RawIncidence} (T : M.proposition1217Tally)
    {sa sb : Finset M.Atom × Finset M.Atom} (first : sa ∈ T.steps) (second : sb ∈ T.steps)
    {n : M.Atom} (inFirst : n ∈ sa.2) (inSecond : n ∈ sb.2) : sa = sb := by
  by_contra different
  rcases q1217_tally_steps_compare T first second different with ⟨_, disjoint⟩ | ⟨_, disjoint⟩
  · exact Finset.disjoint_left.mp disjoint inFirst (T.piece_subset sb second inSecond)
  · exact Finset.disjoint_left.mp disjoint inSecond (T.piece_subset sa first inFirst)

/-- A specified prior free end or bond is live in its actual earlier
component, with exactly the original port identity and owner. -/
theorem q1217_actual_prior_free_bond_live_port {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    {n : M.Atom} {p : M.Port}
    (prior : M.PriorFreeEndOrBond (q1217_actual_tally_splittingData D T) sa.2 n p) :
    GoodnessContext.EarlierLivePort ((q1217TallyComponents T).take i) n p := by
  obtain ⟨A, order, atom, owner, sb, inSteps, samePiece, portMember, form⟩ := prior
  obtain ⟨sc, before, inPiece⟩ := q1217_actual_prior_atom_step D T atIndex ⟨A, order, atom⟩
  have same : sc = sb := same_step_of_atom T (List.mem_of_mem_take before) inSteps inPiece
    (samePiece.symm ▸ atom)
  subst sc
  refine ⟨(CutComponent.remainderOf M sb.1).piece sb.2, ?_, inPiece, owner, portMember, ?_⟩
  · rw [q1217TallyComponents, ← List.map_take]
    exact List.mem_map.mpr ⟨sb, before, rfl⟩
  · rw [CutComponent.piece_remainderOf_portForm M path acyclic regular sb.1 sb.2 portMember]
    rcases form with form | form <;> simp [form]

end Boltzmann.HardSphere
