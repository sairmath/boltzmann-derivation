module

public import Boltzmann.Molecule.Cutting.ToyCutDownShapes
public import Boltzmann.Molecule.Cutting.ToyCutUpCountTransfer
public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent

/-!
# Original DOWN counts on the actual encoded outputs

A supplied initial DOWN run selects original atoms through the reversed
algorithmic order. Its action encoding is executed on the original complete
molecule, retaining its original ports, layers and associated-variable readers.
Pointwise shape comparison gives elementary outputs and the exact original
four and thirty-three counters. Empty selection records are omitted without
changing either counter. The explicit no-empty-end hypothesis separately
identifies each whole output with one native complete component.

The NoTwo and no-bottom-fixed-end hypotheses remain explicit. The final
four-count statement transfers Proposition 11.12 to these actual outputs;
this is part of the DOWN operation semantics invoked in Remark 11.25, and
does not establish Proposition 11.24's lower bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

attribute [local instance] Classical.propDecidable

private theorem exists_related {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (paired : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp only [List.not_mem_nil, false_implies, implies_true]
  | @cons x y xs ys h _ ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨y, List.mem_cons_self .., h⟩
      · obtain ⟨b, hb, hab⟩ := ih a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- Execute the same encoded initial DOWN run on the original molecule.
Every actual output is well formed and elementary, and its two filtered
shape counts equal the original DOWN counters at the original pre-cut states.
These equalities also apply to a partial run. -/
theorem toyCutDown_actual_outputs (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments)
    (hnoBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : RawIncidence.UpState data.incidence.toyReverse}
    {steps : List (RawIncidence.UpState data.incidence.toyReverse ×
      Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    (∀ output ∈ actual.outputs, output.WellFormed ∧
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        data.incidence.toyReverse.toyUpCount data.incidence.PieceIsFour steps ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        data.incidence.toyReverse.toyUpCount data.incidence.PieceIsThirtyThree steps := by
  let M := data.incidence
  let actual := M.toyCutMainActions hC Finset.univ data hdata M.toyCutInitialStateMap ops
  have shapes := RawIncidence.ToyDownRun.toyCut_outputs_shapes M
    hdata.linePathWellFormed hC run paired M.toyReverse.toyUp_initial_invariant
    data hdata M.toyCutInitialStateMap
  have original := M.toyDown_mono_and_elementary hdata.linePathWellFormed
    hdata.parentAcyclic hC htop hbottom h104 hnoBottom run
  have four := M.toyReverse.toyCutOutput_count_eq_of_nonempty_entries M.PieceIsFour
    (fun output => output.incidence.PieceIsFour Finset.univ Finset.univ)
    (fun S h => by
      have hc := M.card_eq_one_of_pieceIsFour (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.1) shapes)
  have thirtyThree := M.toyReverse.toyCutOutput_count_eq_of_nonempty_entries
    M.PieceIsThirtyThree
    (fun output => output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)
    (fun S h => by
      have hc := M.card_eq_two_of_pieceIsThirtyThree (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.2) shapes)
  refine ⟨?_, four, thirtyThree⟩
  intro output member
  obtain ⟨entry, he, hp⟩ := exists_related shapes output member
  obtain ⟨hentry, hne⟩ := List.mem_filter.mp he
  have hnonempty : entry.2.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (of_decide_eq_true hne)
  exact ⟨actual.outputsWellFormed output member,
    hp.1.mpr ((original entry hentry).2 hnonempty)⟩

/-- An original input without empty edges gives one complete edge component
in each elementary output of the same actual DOWN execution. The no-empty
condition is propagated through the cuts on the original molecule. -/
theorem toyCutDown_actual_components (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments)
    (hnoBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ)
    (hempty : data.incidence.emptyEndEdges = ∅)
    {fin : RawIncidence.UpState data.incidence.toyReverse}
    {steps : List (RawIncidence.UpState data.incidence.toyReverse ×
      Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    ∀ output ∈ actual.outputs, Nat.card output.incidence.MoleculeComponent = 1 := by
  have shapes := data.toyCutDown_actual_outputs hdata hC htop hbottom h104 hnoBottom
    run paired
  have allC := data.incidence.toyCutMainActions_isCMolecule hC Finset.univ
    data hdata data.incidence.toyCutInitialStateMap ops
  have noEmpty := data.incidence.toyCutMainActions_emptyEndEdges hC Finset.univ
    data hdata data.incidence.toyCutInitialStateMap ops hempty
  dsimp only
  intro output member
  exact output.toy_wholeElementary_moleculeComponent_card (shapes.1 output member).1
    (allC.1 output member) (noEmpty.1 output member) (shapes.1 output member).2

/-- Proposition 11.12(2) on the actual outputs of the same complete DOWN
run: a nonempty connected input gives at most one four, and gives one
exactly when the original input is full. -/
theorem toyCutDown_actual_four_count (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments)
    (hconn : data.incidence.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset data.incidence.Atom).Nonempty)
    (hnoBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ)
    {fin : RawIncidence.UpState data.incidence.toyReverse}
    {steps : List (RawIncidence.UpState data.incidence.toyReverse ×
      Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyDownRun data.incidence.toyReverse.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hfin : fin.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    let fourCount := (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length
    fourCount ≤ 1 ∧ (fourCount = 1 ↔ data.incidence.IsFull) := by
  have counts := data.toyCutDown_actual_outputs hdata hC htop hbottom h104 hnoBottom
    run paired
  dsimp only
  rw [counts.2.1]
  exact data.incidence.toyDown_four_count hdata.linePathWellFormed hdata.parentAcyclic
    hC htop hbottom hconn hne hnoBottom run hfin

end Boltzmann.Molecule.MoleculeData
