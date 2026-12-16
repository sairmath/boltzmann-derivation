module

public import Boltzmann.Molecule.Cutting.ToyCutTwoConnShapes
public import Boltzmann.Molecule.Cutting.ToyTwoConnResult
public import Boltzmann.Molecule.Cutting.ToyCutUpCountTransfer
public import Boltzmann.Molecule.Cutting.ToyCutExecutionC
public import Boltzmann.Molecule.Cutting.ToyCutMainEmptyLinks
public import Boltzmann.Molecule.Cutting.ToyCutWholeComponent

/-!
# Model III counts on the same actual two-phase outputs

Locked source: Definition 11.21 and Proposition 11.22, printed pages 119--120.
A supplied two-connection run is executed with its actual original cuts, in
order. Its lower/upper mixed pair is kept whole; empty control records emit
no molecule. Shape equivalences hold at each original nonempty record before
counts are transferred. No new executor, run, output certificate or Model I
legality assertion is introduced. The original model retains NoTwo explicitly.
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

/-- The supplied initial two-connection run and the same encoded action list have
well-formed elementary actual outputs and exactly the original four and
thirty-three counts. Completeness is unnecessary for these equalities. -/
theorem toyCutTwoConn_actual_outputs (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyTwoLayerStructure orientation U D rho)
    {fin : RawIncidence.ToyTwoConnState data.incidence}
    {steps : List (RawIncidence.ToyTwoConnState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let actual := data.incidence.toyCutMainActions hmodel.cMolecule Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    (∀ output ∈ actual.outputs, output.WellFormed ∧
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        data.incidence.toyUpCount data.incidence.PieceIsFour (steps.map fun e => (e.1.up, e.2)) ∧
    (actual.outputs.filter fun output =>
      decide (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length =
        data.incidence.toyUpCount data.incidence.PieceIsThirtyThree (steps.map fun e => (e.1.up, e.2)) := by
  let M := data.incidence
  let actual := M.toyCutMainActions hmodel.cMolecule Finset.univ data hdata M.toyCutInitialStateMap ops
  have shapes := run.toyCut_outputs_shapes hdata.linePathWellFormed hmodel.cMolecule paired
    (M.toyTwoConn_initial_carrierInvariant U D hmodel.cover) data hdata M.toyCutInitialStateMap
  have original := RawIncidence.toyTwoConn_refinement_elementary
    hdata.linePathWellFormed hdata.parentAcyclic hdata.atomsHaveTwoTopPorts
    hdata.atomsHaveTwoBottomPorts hmodel run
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
  obtain ⟨source, hsource, hprojection⟩ := List.mem_map.mp hentry
  have helementary := original source hsource (by simpa only [← hprojection] using hnonempty)
  exact ⟨actual.outputsWellFormed output member,
    hp.1.mpr (by simpa only [← hprojection] using helementary)⟩

/-- If the actual input has no empty edges, every elementary output of
the same supplied initial two-connection run has exactly one complete edge component.
The no-empty premise is propagated through the actual cuts, not inferred
from the atom-only output shape. -/
theorem toyCutTwoConn_actual_components (data : MoleculeData) (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ}
    (hmodel : data.incidence.ToyTwoLayerStructure orientation U D rho)
    (hempty : data.incidence.emptyEndEdges = ∅)
    {fin : RawIncidence.ToyTwoConnState data.incidence}
    {steps : List (RawIncidence.ToyTwoConnState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops) :
    let actual := data.incidence.toyCutMainActions hmodel.cMolecule Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    ∀ output ∈ actual.outputs, Nat.card output.incidence.MoleculeComponent = 1 := by
  have shapes := data.toyCutTwoConn_actual_outputs hdata hmodel run paired
  have allC := data.incidence.toyCutMainActions_isCMolecule hmodel.cMolecule Finset.univ
    data hdata data.incidence.toyCutInitialStateMap ops
  have noEmpty := data.incidence.toyCutMainActions_emptyEndEdges hmodel.cMolecule Finset.univ
    data hdata data.incidence.toyCutInitialStateMap ops hempty
  dsimp only
  intro output member
  exact output.toy_wholeElementary_moleculeComponent_card (shapes.1 output member).1
    (allC.1 output member) (noEmpty.1 output member) (shapes.1 output member).2

/-- Proposition 11.22 on the actual outputs of the supplied complete run.
The exact original counters are transferred from each record before the
original numerical theorem is applied; no replacement run is selected. -/
theorem toyCutTwoConn_actual_proposition1122 (data : MoleculeData)
    (hdata : data.WellFormed)
    {orientation : data.incidence.BondOrientationWellFormed}
    {U D : Finset data.incidence.Atom} {rho : ℕ} {c : ℚ}
    (hmodel : data.incidence.ToyModelIII orientation U D rho c) (hrho : 0 < rho)
    {fin : RawIncidence.ToyTwoConnState data.incidence}
    {steps : List (RawIncidence.ToyTwoConnState data.incidence × Finset data.incidence.Atom)}
    {ops : List (RawIncidence.ToyMainAction data.incidence)}
    (run : data.incidence.ToyTwoConnRun U D data.incidence.toyTwoConnInitial steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (hfin : fin.up.remaining = ∅) :
    let actual := data.incidence.toyCutMainActions hmodel.1.cMolecule Finset.univ data hdata
      data.incidence.toyCutInitialStateMap ops
    (actual.outputs.filter fun output => decide
      (output.incidence.PieceIsFour Finset.univ Finset.univ)).length = 1 ∧
    ((data.incidence.toyTwoConnections orientation U D).card : ℚ) / 2 ≤
      ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℚ) ∧
    (c / 2) * (data.incidence.toyX orientation U D).card ≤
      ((actual.outputs.filter fun output => decide
        (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ)).length : ℚ) := by
  have counts := data.toyCutTwoConn_actual_outputs hdata hmodel.1 run paired
  have original := RawIncidence.toy_proposition1122 hdata.linePathWellFormed
    hdata.parentAcyclic hdata.atomsHaveTwoTopPorts hdata.atomsHaveTwoBottomPorts
    hmodel hrho run hfin
  dsimp only
  refine ⟨counts.2.1.trans original.2.1, ?_, ?_⟩
  · rw [counts.2.2]
    exact original.2.2.1
  · rw [counts.2.2]
    exact original.2.2.2

end Boltzmann.Molecule.MoleculeData
