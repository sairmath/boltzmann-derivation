module

public import Boltzmann.Molecule.Cutting.Section15NonfullStrongPair
public import Boltzmann.Molecule.Cutting.Section15PrimitiveSequence

/-!
# Primitive remainder from original one-sided endpoint compatibility

Source: Proposition 12.5 Choice 1 and Proposition 15.1, pages 133 and 185.
The two endpoint assumptions below inspect ORIGINAL edge forms (state univ),
not post-cut MONO or an output classification. Primitivity excludes every
newly created offending fixed end. Original fixed ends on the other two
sides remain allowed. This is strictly weaker than ambient fullness but is
not implied by arbitrary nonfull input or by the local strong-pair test.
The continuation reuses the exact saved fixed output and existing UP replay;
all actual outputs and the terminal native-empty residual are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

namespace RawIncidence

/-- Only the original bottom endpoints in the descendant phase and the
original top endpoints outside it need be free of fixed ends. -/
theorem Section15PrimitivePair.remainder_mono_of_original_endpoints
    {M : RawIncidence} {layers : LayerData M} {a b : M.Atom}
    (primitive : M.Section15PrimitivePair layers a b)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (originalBottom : M.NoCBottomFixedEndIn Finset.univ
      (M.descendantsIn (Finset.univ \ {a, b}) a))
    (originalTop : M.NoCTopFixedEndIn Finset.univ
      ((Finset.univ \ {a, b}) \ M.descendantsIn (Finset.univ \ {a, b}) a)) :
    M.MonoProperty (M.section15PrimitiveRemainderState a b) := by
  constructor
  · intro p member kind side fixed
    have focused := (Finset.mem_sdiff.mp member).1
    have desc := (M.mem_descendantsIn _ _ _).mp focused
    have live := desc.1
    obtain ⟨child, _, removed, parent, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path (Finset.subset_univ _)
        kind side live (originalBottom p focused kind side) fixed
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
    have notAnchor : M.portAtom p ∉ ({a} : Finset M.Atom) := by
      intro member
      have equal := Finset.mem_singleton.mp member
      exact (Finset.mem_sdiff.mp live).2 (by simp [equal])
    have outsideFocus : M.portAtom p ∉ M.descendantsIn (Finset.univ \ {a, b}) a := by
      intro focused
      exact outside (Finset.mem_sdiff.mpr ⟨focused, notAnchor⟩)
    obtain ⟨parent, _, removed, relation, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path (Finset.subset_univ _)
        kind side live
        (originalTop p (Finset.mem_sdiff.mpr ⟨live, outsideFocus⟩) kind side) fixed
    have relation := ((M.toy_ovParentIn_iff path acyclic allC).mp relation).2.2
    have removedPair : parent = a ∨ parent = b := by
      have member : parent ∈ ({a, b} : Finset M.Atom) := by
        by_contra absent
        exact removed (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    apply outsideFocus
    apply (M.mem_descendantsIn _ _ _).mpr
    refine ⟨live, Or.inr ?_⟩
    rcases removedPair with rfl | rfl
    · exact Relation.TransGen.single relation
    · exact (Relation.TransGen.single primitive.2.1).tail relation

private theorem nonfull_primitive_run_no_four {M : RawIncidence}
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

/-- The same genuine UP entries are elementary and never four under
the strictly local original-endpoint conditions. -/
theorem Section15PrimitivePair.remainder_entry_spec_of_original_endpoints
    {M : RawIncidence} {layers : LayerData M} {a b : M.Atom}
    (primitive : M.Section15PrimitivePair layers a b)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (connected : M.IsOvConnected Finset.univ)
    (originalBottom : M.NoCBottomFixedEndIn Finset.univ
      (M.descendantsIn (Finset.univ \ {a, b}) a))
    (originalTop : M.NoCTopFixedEndIn Finset.univ
      ((Finset.univ \ {a, b}) \ M.descendantsIn (Finset.univ \ {a, b}) a))
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun (M.section15PrimitiveRemainderState a b) steps fin) :
    ∀ entry ∈ steps, M.MonoProperty entry.1 ∧
      (entry.2.Nonempty → M.PieceIsElementary entry.1.remaining entry.2) ∧
      ¬ M.PieceIsFour entry.1.remaining entry.2 := by
  have inv := M.section15PrimitiveRemainder_invariant a b
  have mono := primitive.remainder_mono_of_original_endpoints path acyclic allC originalBottom originalTop
  have spec := run.entry_spec M path acyclic (M.isRegular_of_isCMolecule allC)
    top bottom noTwo inv mono
  have proper : (M.section15PrimitiveRemainderState a b).remaining ≠ Finset.univ := by
    intro equal
    have absent : a ∉ (M.section15PrimitiveRemainderState a b).remaining := by
      simp [section15PrimitiveRemainderState]
    exact absent (equal.symm ▸ Finset.mem_univ a)
  have noFour := nonfull_primitive_run_no_four path acyclic allC top bottom connected run inv mono proper
  exact fun entry member => ⟨(spec entry member).2.1, (spec entry member).2.2, noFour entry member⟩

end RawIncidence

namespace MoleculeData

/-- An actual complete primitive continuation under ORIGINAL endpoint
compatibility, without ambient fullness. The first pair's original reader
certifies good44; later actual outputs have one native component and no
four/B/44. The final residual is retained and proved native-empty. Original
empty ends in the FIRST free output are not silently discarded. -/
theorem section15NonfullPrimitive_exists_actual_sequence (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b)
    (originalBottom : data.incidence.NoCBottomFixedEndIn Finset.univ
      (data.incidence.descendantsIn (Finset.univ \ {a, b}) a))
    (originalTop : data.incidence.NoCTopFixedEndIn Finset.univ
      ((Finset.univ \ {a, b}) \ data.incidence.descendantsIn (Finset.univ \ {a, b}) a)) :
    ∃ ops : List (RawIncidence.ToyMainAction data.incidence),
      ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ ∧
      (data.toyCutOutput wf {a, b} true).incidence.Section15GoodFortyFour d epsilon
        (data.toyCutOutputReader wf {a, b} true d '' support) ∧
      (∀ output ∈ (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs,
        output.WellFormed ∧ output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
        output.incidence.emptyEndEdges = ∅ ∧ Nat.card output.incidence.MoleculeComponent = 1) ∧
      (∀ output ∈ (data.toyCutOutput wf {a, b} true) ::
        (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs,
        ¬ output.incidence.PieceIsFour Finset.univ Finset.univ) ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent := by
  obtain ⟨fin, steps, run, exhausted⟩ :=
    data.incidence.section15PrimitiveRemainder_exists_complete wf.parentAcyclic a b
  obtain ⟨ops, paired, _, fold⟩ := run.toyCut_exists_mainActions
  have empty : ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ :=
    fold.trans exhausted
  let actual := data.section15PrimitiveRemainderReplay wf allC a b ops
  have inv := data.incidence.section15PrimitiveRemainder_invariant a b
  have mono := primitive.remainder_mono_of_original_endpoints
    wf.linePathWellFormed wf.parentAcyclic allC originalBottom originalTop
  have shapes := run.section15_actual_output_shapes wf.linePathWellFormed allC paired inv
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b)
  have entries := primitive.remainder_entry_spec_of_original_endpoints
    wf.linePathWellFormed wf.parentAcyclic allC wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts noTwo connected originalBottom originalTop run
  have sourceShapes := run.section15_piece_shapes wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo inv mono
  have noEmpty := data.incidence.toyCutMainActions_emptyEndEdges allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
    (data.section15Residual_fixed_noEmpty wf {a, b})
  have kinds := data.incidence.toyCutMainActions_isCMolecule allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
  have later : ∀ output ∈ actual.outputs,
      output.WellFormed ∧ output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ ∧
      output.incidence.emptyEndEdges = ∅ ∧ Nat.card output.incidence.MoleculeComponent = 1 := by
    intro output member
    obtain ⟨entry, entryMember, related⟩ := RawIncidence.section15_list_related shapes output member
    obtain ⟨originalMember, nonempty⟩ := List.mem_filter.mp entryMember
    have positive := Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true nonempty)
    have elementary := related.1.mpr ((entries entry originalMember).2.1 positive)
    have noFour := fun four => (entries entry originalMember).2.2 (related.2.1.mp four)
    have exclude := RawIncidence.section15Trans_shapes_exclude_bad_pairs
      (sourceShapes entry originalMember positive)
    exact ⟨actual.outputsWellFormed output member, elementary, noFour,
      fun shape => exclude.1 (related.thirtyThreeB.mp shape),
      fun shape => exclude.2 (related.2.2.2.2.mp shape),
      noEmpty.1 output member, output.toy_wholeElementary_moleculeComponent_card
        (actual.outputsWellFormed output member) (kinds.1 output member)
        (noEmpty.1 output member) elementary⟩
  have first := data.section15NonfullStrongPair_first_goodFortyFour wf allC d epsilon support strong
  refine ⟨ops, empty, first, later, ?_,
    (data.section15PrimitiveRemainder_actual_residual wf allC a b ops empty).2.2⟩
  intro output member four
  rcases List.mem_cons.mp member with rfl | member
  · have one := (data.toyCutOutput wf {a, b} true).incidence.card_eq_one_of_pieceIsFour four
    have two := (data.toyCutOutput wf {a, b} true).incidence.card_eq_two_of_pieceIsFortyFour first.1
    omega
  · exact (later output member).2.2.1 four

end MoleculeData
end
end Boltzmann.Molecule
