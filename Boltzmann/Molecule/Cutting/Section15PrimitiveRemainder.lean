module

public import Boltzmann.Molecule.Cutting.Section15PrimitiveFirstCut
public import Boltzmann.Molecule.Cutting.ToyCutUpEncoding

/-!
# The actual primitive-pair remainder starts a legal UP continuation

Source: arXiv:2408.07818v3, Proposition 12.5 Choice 1 (page 133), used
in Proposition 15.1 (page 185). After the first free pair cut, the original
parent's descendant phase is retained, with that parent already removed.
Primitivity proves MONO from the original ports, and the existing UP
termination and shape results apply. Fullness and NoTwo remain explicit;
this is not an unconditional closure of Proposition 15.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Choice 1's saved UP phase after removing the original parent-child pair. -/
def section15PrimitiveRemainderState (M : RawIncidence) (a b : M.Atom) : UpState M :=
  ⟨Finset.univ \ {a, b}, M.descendantsIn (Finset.univ \ {a, b}) a, {a}⟩

/-- The removed phase anchor makes the surviving-anchor degree condition
vacuous; all other fields retain their literal original carriers. -/
theorem section15PrimitiveRemainder_invariant (M : RawIncidence) (a b : M.Atom) :
    M.UpInvariant (M.section15PrimitiveRemainderState a b) := by
  refine ⟨?_, Or.inr ⟨a, rfl, rfl⟩, ?_⟩
  · exact Finset.filter_subset _ _
  · intro n anchor live
    have equal : a = n := Finset.singleton_inj.mp anchor
    subst n
    simp [section15PrimitiveRemainderState] at live

/-- No new fixed end violates the descendant phase: a bottom violation
would be an alternative parent path to the child, and a top violation
outside the phase would itself place that atom in the phase. -/
theorem Section15PrimitivePair.remainder_mono {M : RawIncidence}
    {layers : LayerData M} {a b : M.Atom}
    (primitive : M.Section15PrimitivePair layers a b)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull) :
    M.MonoProperty (M.section15PrimitiveRemainderState a b) := by
  have original (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  constructor
  · intro p member kind side fixed
    have focused := (Finset.mem_sdiff.mp member).1
    have desc := (M.mem_descendantsIn _ _ _).mp focused
    have live := desc.1
    obtain ⟨child, _, removed, parent, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path (Finset.subset_univ _)
        kind side live (original p) fixed
    have parent := ((M.toy_ovParentIn_iff path acyclic allC).mp parent).2.2
    have removedPair : child = a ∨ child = b := by
      have member : child ∈ ({a, b} : Finset M.Atom) := by
        by_contra absent
        exact removed (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    have different : M.portAtom p ≠ a := by
      have := (Finset.mem_sdiff.mp live).2
      exact fun equal => this (by simp [equal])
    rcases desc.2 with equal | route
    · exact different equal
    · rcases removedPair with rfl | rfl
      · exact acyclic _ (route.tail parent)
      · exact primitive.no_other_parent_in_descendants different
          ((M.mem_descendantsOf _ _).mpr route.to_reflTransGen) parent
  · intro p member kind side fixed
    have live := (Finset.mem_sdiff.mp member).1
    have outside := (Finset.mem_sdiff.mp member).2
    obtain ⟨parent, _, removed, relation, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path (Finset.subset_univ _)
        kind side live (original p) fixed
    have relation := ((M.toy_ovParentIn_iff path acyclic allC).mp relation).2.2
    have removedPair : parent = a ∨ parent = b := by
      have member : parent ∈ ({a, b} : Finset M.Atom) := by
        by_contra absent
        exact removed (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    apply outside
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · apply (M.mem_descendantsIn _ _ _).mpr
      refine ⟨live, Or.inr ?_⟩
      rcases removedPair with rfl | rfl
      · exact Relation.TransGen.single relation
      · exact (Relation.TransGen.single primitive.2.1).tail relation
    · have := (Finset.mem_sdiff.mp live).2
      simp only [section15PrimitiveRemainderState, Finset.mem_insert,
        Finset.mem_singleton] at this ⊢
      exact fun equal => this (Or.inl equal)

/-- The existing UP algorithm exhausts the saved primitive-pair phase.
No alternative executor or presumed cut list is introduced. -/
theorem section15PrimitiveRemainder_exists_complete (M : RawIncidence)
    (acyclic : M.ParentAcyclic) (a b : M.Atom) :
    ∃ fin steps, M.ToyUpRun (M.section15PrimitiveRemainderState a b) steps fin ∧
      fin.remaining = ∅ := by
  obtain ⟨fin, reach, exhausted⟩ := M.exists_terminal_upRun acyclic _
    (M.section15PrimitiveRemainder_invariant a b)
  obtain ⟨steps, run⟩ := M.toyUpRun_of_upReaches reach
  exact ⟨fin, steps, run, exhausted⟩

private theorem primitive_run_no_four {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (connected : M.IsOvConnected Finset.univ)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st)
    (mono : M.MonoProperty st) (proper : st.remaining ≠ Finset.univ) :
    ∀ entry ∈ steps, ¬ M.PieceIsFour entry.1.remaining entry.2 := by
  induction run with
  | nil => simp
  | @cons st next fin A steps step _ ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact fun four => proper (M.remaining_eq_univ_of_pieceIsFour path acyclic
          (M.isRegular_of_isCMolecule allC) top bottom connected step inv mono four)
      · apply ih (step.upInvariant inv)
          (M.monoProperty_step path acyclic (M.isRegular_of_isCMolecule allC)
            top bottom step inv mono) ?_ entry member
        intro equal
        exact proper (Finset.eq_univ_iff_forall.mpr fun atom =>
          step.remaining_subset (equal ▸ Finset.mem_univ atom))

/-- Every nonempty original UP cut after the primitive first pair is
elementary, and none is a four. The latter is proved from connectedness,
MONO and the actually removed pair, not supplied as a cut hypothesis. -/
theorem Section15PrimitivePair.remainder_entry_spec {M : RawIncidence}
    {layers : LayerData M} {a b : M.Atom}
    (primitive : M.Section15PrimitivePair layers a b)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    (noTwo : M.NoTwoOvSegments) (connected : M.IsOvConnected Finset.univ)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun (M.section15PrimitiveRemainderState a b) steps fin) :
    ∀ entry ∈ steps, M.MonoProperty entry.1 ∧
      (entry.2.Nonempty → M.PieceIsElementary entry.1.remaining entry.2) ∧
      ¬ M.PieceIsFour entry.1.remaining entry.2 := by
  have inv := M.section15PrimitiveRemainder_invariant a b
  have mono := primitive.remainder_mono path acyclic allC full
  have spec := run.entry_spec M path acyclic (M.isRegular_of_isCMolecule allC)
    top bottom noTwo inv mono
  have proper : (M.section15PrimitiveRemainderState a b).remaining ≠ Finset.univ := by
    intro equal
    have absent : a ∉ (M.section15PrimitiveRemainderState a b).remaining := by
      simp [section15PrimitiveRemainderState]
    exact absent (equal.symm ▸ Finset.mem_univ a)
  have noFour := primitive_run_no_four path acyclic allC top bottom connected run inv mono proper
  exact fun entry member => ⟨(spec entry member).2.1, (spec entry member).2.2,
    noFour entry member⟩

end
end Boltzmann.Molecule.RawIncidence
