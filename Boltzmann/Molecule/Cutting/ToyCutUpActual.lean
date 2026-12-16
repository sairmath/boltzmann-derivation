module

public import Boltzmann.Molecule.Cutting.ToyCutUpShapes
public import Boltzmann.Molecule.Cutting.ToyCutUpCountTransfer
public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent

/-!
# Original UP counts on the same actual encoded outputs

A supplied initial UP run and its position-preserving action encoding are
executed on the original complete molecule. The existing pointwise shape
comparison gives elementary outputs and exact equality of the original
four and thirty-three counters, including omission of empty control records.
The separate explicit no-empty-end condition identifies each whole output
with one native complete component. No new run, numerical gain, or goodness
assumption is introduced; the source NoTwo and no-top-fixed-end hypotheses
remain explicit.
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

/-- The supplied initial UP run and the same encoded action list have
well-formed elementary actual outputs and exactly the original four and
thirty-three counts. Completeness is unnecessary for these equalities. -/
theorem toyCutUp_actual_outputs (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments) (hnoTop : data.incidence.NoCTopFixedEnd)
    {fin : RawIncidence.UpState data.incidence}
    {steps : List (RawIncidence.UpState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyUpRun data.incidence.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    (∀ output ∈ actual.outputs, output.WellFormed ∧
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        data.incidence.toyUpCount data.incidence.PieceIsFour steps ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        data.incidence.toyUpCount data.incidence.PieceIsThirtyThree steps := by
  let M := data.incidence
  let actual := M.toyCutMainActions hC Finset.univ data hdata M.toyCutInitialStateMap ops
  have shapes := run.toyCut_outputs_shapes hdata.linePathWellFormed hC paired
    M.toyUp_initial_invariant data hdata M.toyCutInitialStateMap
  have original := M.toyUp_mono_and_elementary hdata.linePathWellFormed hdata.parentAcyclic
    hC htop hbottom h104 hnoTop run
  have four := M.toyCutOutput_count_eq_of_nonempty_entries M.PieceIsFour
    (fun output => output.incidence.PieceIsFour Finset.univ Finset.univ)
    (fun S h => by
      have hc := M.card_eq_one_of_pieceIsFour (S := S) h
      simp only [Finset.card_empty] at hc
      omega)
    (List.Forall₂.imp (fun _ _ hp => hp.2.1) shapes)
  have thirtyThree := M.toyCutOutput_count_eq_of_nonempty_entries M.PieceIsThirtyThree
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

/-- If the actual input has no empty edges, every elementary output of
the same supplied initial UP run has exactly one complete edge component.
The no-empty premise is propagated through the actual cuts, not inferred
from the atom-only output shape. -/
theorem toyCutUp_actual_components (data : MoleculeData) (hdata : data.WellFormed)
    (hC : data.IsCMolecule) (htop : data.incidence.AtomsHaveTwoTopPorts)
    (hbottom : data.incidence.AtomsHaveTwoBottomPorts)
    (h104 : data.incidence.NoTwoOvSegments) (hnoTop : data.incidence.NoCTopFixedEnd)
    (hempty : data.incidence.emptyEndEdges = ∅)
    {fin : RawIncidence.UpState data.incidence}
    {steps : List (RawIncidence.UpState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyUpRun data.incidence.initialUpState steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let actual := data.incidence.toyCutMainActions hC Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    ∀ output ∈ actual.outputs, Nat.card output.incidence.MoleculeComponent = 1 := by
  have shapes := data.toyCutUp_actual_outputs hdata hC htop hbottom h104 hnoTop run paired
  have allC := data.incidence.toyCutMainActions_isCMolecule hC Finset.univ
    data hdata data.incidence.toyCutInitialStateMap ops
  have noEmpty := data.incidence.toyCutMainActions_emptyEndEdges hC Finset.univ
    data hdata data.incidence.toyCutInitialStateMap ops hempty
  dsimp only
  intro output member
  exact output.toy_wholeElementary_moleculeComponent_card (shapes.1 output member).1
    (allC.1 output member) (noEmpty.1 output member) (shapes.1 output member).2

end Boltzmann.Molecule.MoleculeData
