module

public import Boltzmann.Molecule.Cutting.Section15PrimitiveRemainderActual

/-!
# A completed primitive-pair first-cut branch on actual molecules

Source: arXiv:2408.07818v3, Proposition 12.5 Choice 1 and Proposition
15.1. The exact first free output, subsequent saved-remainder UP outputs,
and final residual are kept separate. The first output is good under the
literal strong-pair tests; later outputs exclude four, thirty-three B and
forty-four. This is the full-input structural branch, not the complete
unqualified Proposition 15.1 or a native bad-component counting theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The later UP outputs exclude B and forty-four by the existing local
UP theorem, transported through the same actual saved-state maps. -/
theorem section15PrimitiveRemainder_actual_no_bad_pairs (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    {fin : RawIncidence.UpState data.incidence}
    {steps : List (RawIncidence.UpState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyUpRun
      (data.incidence.section15PrimitiveRemainderState a b) steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    ∀ output ∈ (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs,
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have inv := data.incidence.section15PrimitiveRemainder_invariant a b
  have actual := run.section15_actual_output_shapes wf.linePathWellFormed allC paired inv
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b)
  have source := run.section15_piece_shapes wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo inv
    (primitive.remainder_mono wf.linePathWellFormed wf.parentAcyclic allC full)
  intro output member
  obtain ⟨entry, member, related⟩ := RawIncidence.section15_list_related actual output member
  obtain ⟨member, nonempty⟩ := List.mem_filter.mp member
  have exclude := RawIncidence.section15Trans_shapes_exclude_bad_pairs
    (source entry member (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true nonempty)))
  exact ⟨fun shape => exclude.1 (related.thirtyThreeB.mp shape),
    fun shape => exclude.2 (related.2.2.2.2.mp shape)⟩

/-- The source primitive first-cut branch, in the explicit full connected
C-molecule context. Its actual first free output is good on the original
support's literal reader image, all later outputs have one native
component and none of the exceptional shapes, and the retained final
residual has no native component. No original empty-end assumption is
made, and none is inferred for the FIRST free output. -/
theorem section15Primitive_exists_actual_sequence (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b) :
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
  have later := data.section15PrimitiveRemainder_actual_outputs wf allC full noTwo
    connected primitive run paired
  have pairs := data.section15PrimitiveRemainder_actual_no_bad_pairs wf allC full noTwo
    primitive run paired
  have first := data.section15Strong_actual_first_pair_goodFortyFour wf allC full
    d epsilon support strong
  refine ⟨ops, empty, first, ?_, ?_,
    (data.section15PrimitiveRemainder_actual_residual wf allC a b ops empty).2.2⟩
  · intro output member
    obtain ⟨formed, elementary, noFour, noEmpty, component⟩ := later output member
    exact ⟨formed, elementary, noFour, (pairs output member).1,
      (pairs output member).2, noEmpty, component⟩
  · intro output member four
    rcases List.mem_cons.mp member with rfl | member
    · have one := (data.toyCutOutput wf {a, b} true).incidence.card_eq_one_of_pieceIsFour four
      have two := (data.toyCutOutput wf {a, b} true).incidence.card_eq_two_of_pieceIsFortyFour first.1
      omega
    · exact (later output member).2.2.1 four

end
end Boltzmann.Molecule.MoleculeData
