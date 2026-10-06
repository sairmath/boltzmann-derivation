module

public import Boltzmann.Molecule.Cutting.Section15PrimitiveRemainder
public import Boltzmann.Molecule.Cutting.ToyCutUpActual
public import Boltzmann.Molecule.Cutting.Section15ResidualSweep

/-!
# Literal actual execution after a primitive strongly degenerate first cut

Source: arXiv:2408.07818v3, Proposition 12.5 Choice 1 and Proposition
15.1. The existing UP run is replayed on the actual saved FIXED first
output, not on an unrelated isomorphic substitute. All output molecules
and the final residual are retained. No source absence of empty ends is
assumed: the fixed first cut has none. The first FREE pair can retain
original empty ends, and is deliberately not covered by the later-output
native-component assertion below. Fullness and NoTwo remain explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The first actual fixed cut keeps the original surviving-atom map. -/
def section15PrimitiveRemainderMap (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom) :
    (data.incidence.toyRefinementPiece (Finset.univ \ {a, b})
      (Finset.univ \ {a, b})).ToyCutIncidenceMap
        (data.toyCutOutput wf {a, b} false).incidence := by
  simpa only [data.toyCutInitialStateSelection_eq] using
    data.incidence.toyCutStateTransition Finset.univ data.incidence.toyCutInitialStateMap
      allC wf {a, b}

/-- The existing complete-molecule executor, starting from the literal
saved fixed output of the first pair cut. -/
def section15PrimitiveRemainderReplay (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence)) :
    data.incidence.ToyCutMainResult
      (ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b})) :=
  data.incidence.toyCutMainActions allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops

private theorem primitive_related {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (paired : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp
  | @cons x y xs ys h _ ih =>
      intro a member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨y, List.mem_cons_self, h⟩
      · obtain ⟨b, member, related⟩ := ih a member
        exact ⟨b, List.mem_cons_of_mem _ member, related⟩

/-- Every actual later output has elementary atom shape, is not a four,
has no empty ends, and has exactly one native molecule component.
The source full/no-two/connected context establishes these conclusions;
none is supplied as an execution premise. -/
theorem section15PrimitiveRemainder_actual_outputs (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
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
      output.WellFormed ∧ output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      output.incidence.emptyEndEdges = ∅ ∧ Nat.card output.incidence.MoleculeComponent = 1 := by
  let actual := data.section15PrimitiveRemainderReplay wf allC a b ops
  have shapes := run.toyCut_outputs_shapes wf.linePathWellFormed allC paired
    (data.incidence.section15PrimitiveRemainder_invariant a b)
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b)
  have entries := primitive.remainder_entry_spec wf.linePathWellFormed wf.parentAcyclic
    allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full noTwo connected run
  have empty := data.incidence.toyCutMainActions_emptyEndEdges allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
    (data.section15Residual_fixed_noEmpty wf {a, b})
  have kinds := data.incidence.toyCutMainActions_isCMolecule allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
  intro output member
  obtain ⟨entry, entryMember, related⟩ := primitive_related shapes output member
  obtain ⟨originalMember, nonempty⟩ := List.mem_filter.mp entryMember
  have elementary := related.1.mpr ((entries entry originalMember).2.1
    (Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true nonempty)))
  have noFour := fun four => (entries entry originalMember).2.2 (related.2.1.mp four)
  exact ⟨actual.outputsWellFormed output member, elementary, noFour,
    empty.1 output member, output.toy_wholeElementary_moleculeComponent_card
      (actual.outputsWellFormed output member) (kinds.1 output member)
      (empty.1 output member) elementary⟩

/-- The precise actual final residual has no native molecule components
when the encoded surviving-atom fold is exhausted. The original first
free output and every later output remain present. -/
theorem section15PrimitiveRemainder_actual_residual (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (a b : data.incidence.Atom)
    (ops : List (RawIncidence.ToyMainAction data.incidence))
    (exhausted : ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅) :
    let actual := data.section15PrimitiveRemainderReplay wf allC a b ops
    actual.remainder.incidence.atomCount = 0 ∧
      actual.remainder.incidence.emptyEndEdges = ∅ ∧
      IsEmpty actual.remainder.incidence.MoleculeComponent := by
  let actual := data.section15PrimitiveRemainderReplay wf allC a b ops
  have atoms : actual.remainder.incidence.atomCount = 0 :=
    (data.incidence.toyCutMainResult_atomCount _ actual).trans (by rw [exhausted]; rfl)
  have empty := (data.incidence.toyCutMainActions_emptyEndEdges allC
    (Finset.univ \ {a, b}) (data.toyCutOutput wf {a, b} false)
    (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
    (data.section15Residual_fixed_noEmpty wf {a, b})).2
  exact ⟨atoms, empty, actual.remainder.toy_emptyRemainder_moleculeComponent_isEmpty
    actual.remainderWellFormed atoms empty⟩

/-- A genuine complete actual continuation exists after the literal
first pair cut. The action list is derived from the existing terminating
UP run, with its original order, cuts and exact final surviving carrier. -/
theorem section15PrimitiveRemainder_exists_actual_complete (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b) :
    ∃ ops : List (RawIncidence.ToyMainAction data.incidence),
      ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ ∧
      (∀ output ∈ (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs,
        output.WellFormed ∧ output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
        output.incidence.emptyEndEdges = ∅ ∧ Nat.card output.incidence.MoleculeComponent = 1) ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent := by
  obtain ⟨fin, steps, run, exhausted⟩ :=
    data.incidence.section15PrimitiveRemainder_exists_complete wf.parentAcyclic a b
  obtain ⟨ops, paired, _, fold⟩ := run.toyCut_exists_mainActions
  have empty : ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ :=
    fold.trans exhausted
  exact ⟨ops, empty, data.section15PrimitiveRemainder_actual_outputs wf allC full noTwo
    connected primitive run paired,
    (data.section15PrimitiveRemainder_actual_residual wf allC a b ops empty).2.2⟩

end
end Boltzmann.Molecule.MoleculeData
