module

public import Boltzmann.Molecule.Section15GrowthChain

/-!+# Genuine new-stage attachments in Proposition 15.1, case (1)

Locked source: arXiv:2408.07818v3, printed page 186, Figure 68.
After the literal closure `C = X(A) union A`, an outside atom has at most
one original bond to C. Consequently every two-bond activation at the end
of the recorded one-bond growth to B has an original bond whose other end
is in `B \ C`. This endpoint occurs in the actual ordered growth list.

All witnesses below keep their original bond and atom identities, including
the second distinct bond of the activation. The ordered-step statement
records the genuine intermediate carrier and its unique attaching bond.
This is not yet the source cutting algorithm: no actual `{33A}` shape,
goodness conclusion, subcase count or Proposition 15.1 inequality is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- If a particular original bond reaches B but does not reach C, its same
other endpoint belongs to the literal difference `B \ C`. -/
theorem section15BondTo_sdiff_of_not (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {B C : Finset M.Atom}
    {m : M.Atom} {edge : M.BondEdge}
    (attached : M.Section15BondTo h B m edge)
    (notOld : ¬M.Section15BondTo h C m edge) :
    M.Section15BondTo h (B \ C) m edge := by
  rcases attached with ⟨atParent, inB⟩ | ⟨atChild, inB⟩
  · exact Or.inl ⟨atParent, Finset.mem_sdiff.mpr
      ⟨inB, fun inC => notOld (Or.inl ⟨atParent, inC⟩)⟩⟩
  · exact Or.inr ⟨atChild, Finset.mem_sdiff.mpr
      ⟨inB, fun inC => notOld (Or.inr ⟨atChild, inC⟩)⟩⟩

/-- Keep both distinct original activation bonds, choosing one that ends
in the genuine new part beyond the saturated previous stage. -/
theorem section15XZero_new_stage_bond (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (containsClosure : M.section15X h A ∪ A ⊆ B) {m : M.Atom}
    (active : m ∈ M.section15XZero h B) :
    ∃ edge other : M.BondEdge, edge ≠ other ∧
      M.Section15BondTo h (B \ (M.section15X h A ∪ A)) m edge ∧
      M.Section15BondTo h B m other := by
  obtain ⟨outside, first, second, distinct, firstBond, secondBond⟩ :=
    (M.mem_section15XZero h B m).mp active
  have outsideClosure : m ∉ M.section15X h A ∪ A := fun member =>
    outside (containsClosure member)
  by_cases firstOld : M.Section15BondTo h (M.section15X h A ∪ A) m first
  · have secondNew : ¬M.Section15BondTo h (M.section15X h A ∪ A) m second :=
      fun secondOld => distinct
        (M.section15X_outside_at_most_one_bond h A outsideClosure firstOld secondOld)
    exact ⟨second, first, distinct.symm,
      M.section15BondTo_sdiff_of_not h secondBond secondNew, firstBond⟩
  · exact ⟨first, second, distinct,
      M.section15BondTo_sdiff_of_not h firstBond firstOld, secondBond⟩

/-- Expose the literal new endpoint as well as the original attaching edge
and its orientation. No adjacency graph discards the edge identity. -/
theorem section15XZero_new_stage_endpoint (M : RawIncidence)
    (h : M.BondOrientationWellFormed) {A B : Finset M.Atom}
    (containsClosure : M.section15X h A ∪ A ⊆ B) {m : M.Atom}
    (active : m ∈ M.section15XZero h B) :
    ∃ (n : M.Atom) (edge other : M.BondEdge),
      n ∈ B \ (M.section15X h A ∪ A) ∧ edge ≠ other ∧
      ((h.parentAtom edge = m ∧ h.childAtom edge = n) ∨
        (h.childAtom edge = m ∧ h.parentAtom edge = n)) ∧
      M.Section15BondTo h B m other := by
  obtain ⟨edge, other, distinct, newBond, otherBond⟩ :=
    M.section15XZero_new_stage_bond h containsClosure active
  rcases newBond with ⟨atParent, member⟩ | ⟨atChild, member⟩
  · exact ⟨h.childAtom edge, edge, other, member, distinct,
      Or.inl ⟨atParent, rfl⟩, otherBond⟩
  · exact ⟨h.parentAtom edge, edge, other, member, distinct,
      Or.inr ⟨atChild, rfl⟩, otherBond⟩

/-- Every atom of the literal added difference occurs in the recorded
growth list; no arbitrary enumeration is substituted for that trace. -/
theorem Section15OneBondGrowth.mem_recorded_of_mem_difference {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B) {n : M.Atom}
    (member : n ∈ B \ C) : n ∈ added := by
  obtain ⟨inB, outside⟩ := Finset.mem_sdiff.mp member
  rw [growth.final_eq] at inB
  exact List.mem_toFinset.mp ((Finset.mem_union.mp inB).resolve_left outside)

/-- At every recorded insertion the prefix determines the actual original
current set, and the insertion has exactly one original bond into it. -/
theorem Section15OneBondGrowth.recorded_step {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h C added B) {n : M.Atom}
    (member : n ∈ added) :
    ∃ (before after : List M.Atom) (bond : M.BondEdge),
      added = before ++ n :: after ∧ n ∉ C ∪ before.toFinset ∧
      M.Section15BondTo h (C ∪ before.toFinset) n bond ∧
      (∀ edge, M.Section15BondTo h (C ∪ before.toFinset) n edge → edge = bond) := by
  induction growth with
  | nil => simp at member
  | @cons C B rest first outside bond attached unique _ _ ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨[], rest, bond, rfl, by simpa using outside,
          by simpa using attached, by simpa using unique⟩
      · obtain ⟨before, after, attaching, trace, fresh, incident, only⟩ := ih later
        refine ⟨first :: before, after, attaching, ?_, ?_, ?_, ?_⟩
        · simp only [List.cons_append, trace]
        · simpa only [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using fresh
        · simpa only [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using incident
        · simpa only [List.toFinset_cons, Finset.union_insert, Finset.insert_union] using only

/-- Each activated atom at a completed growth stage has a real new
neighbor at a specific recorded insertion, together with both its own
distinct activation bonds and the insertion's unique earlier attachment. -/
theorem Section15OneBondGrowth.activation_recorded_step {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    {m : M.Atom} (active : m ∈ M.section15XZero h B) :
    ∃ (n : M.Atom) (edge other attaching : M.BondEdge) (before after : List M.Atom),
      n ∈ B \ (M.section15X h A ∪ A) ∧ edge ≠ other ∧
      ((h.parentAtom edge = m ∧ h.childAtom edge = n) ∨
        (h.childAtom edge = m ∧ h.parentAtom edge = n)) ∧
      M.Section15BondTo h B m other ∧ added = before ++ n :: after ∧
      n ∉ (M.section15X h A ∪ A) ∪ before.toFinset ∧
      M.Section15BondTo h ((M.section15X h A ∪ A) ∪ before.toFinset) n attaching ∧
      (∀ e, M.Section15BondTo h ((M.section15X h A ∪ A) ∪ before.toFinset) n e →
        e = attaching) := by
  obtain ⟨n, edge, other, new, distinct, endpoints, secondBond⟩ :=
    M.section15XZero_new_stage_endpoint h growth.subset active
  obtain ⟨before, after, attaching, trace, fresh, incident, only⟩ :=
    growth.recorded_step (growth.mem_recorded_of_mem_difference new)
  exact ⟨n, edge, other, attaching, before, after, new, distinct, endpoints,
    secondBond, trace, fresh, incident, only⟩

/-- Choose a genuine case-(1) activation when the next stage is active;
the new endpoint occurs in the same recorded original growth list. -/
theorem Section15OneBondGrowth.exists_activation_witness {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth h (M.section15X h A ∪ A) added B)
    (active : (M.section15XZero h B).Nonempty) :
    ∃ (m n : M.Atom) (edge other : M.BondEdge),
      m ∈ M.section15XZero h B ∧ n ∈ B \ (M.section15X h A ∪ A) ∧ n ∈ added ∧
      edge ≠ other ∧
      ((h.parentAtom edge = m ∧ h.childAtom edge = n) ∨
        (h.childAtom edge = m ∧ h.parentAtom edge = n)) ∧
      M.Section15BondTo h B m other := by
  obtain ⟨m, member⟩ := active
  obtain ⟨n, edge, other, new, distinct, endpoints, secondBond⟩ :=
    M.section15XZero_new_stage_endpoint h growth.subset member
  exact ⟨m, n, edge, other, member, new, growth.mem_recorded_of_mem_difference new,
    distinct, endpoints, secondBond⟩

/-- Specialization to any actual transition in the constructed Figure 68
chain. Only the next stage's genuine nonempty activation is requested. -/
theorem Section15ClosureGrowth.entry_activation_witness {M : RawIncidence}
    {h : M.BondOrientationWellFormed} {A B : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom × List M.Atom)}
    (chain : M.Section15ClosureGrowth h A steps B)
    (entry : Finset M.Atom × Finset M.Atom × List M.Atom) (member : entry ∈ steps)
    (active : (M.section15XZero h entry.2.1).Nonempty) :
    ∃ (m n : M.Atom) (edge other : M.BondEdge),
      m ∈ M.section15XZero h entry.2.1 ∧
      n ∈ entry.2.1 \ (M.section15X h entry.1 ∪ entry.1) ∧ n ∈ entry.2.2 ∧
      edge ≠ other ∧
      ((h.parentAtom edge = m ∧ h.childAtom edge = n) ∨
        (h.childAtom edge = m ∧ h.parentAtom edge = n)) ∧
      M.Section15BondTo h entry.2.1 m other :=
  (chain.entry_spec entry member).2.1.exists_activation_witness active

end
end Boltzmann.Molecule.RawIncidence
