module

public import Boltzmann.Molecule.Cutting.Section15ActualSweep
public import Boltzmann.Molecule.Cutting.ToyCutStateFreeMap
public import Boltzmann.Molecule.Cutting.ToyRefinementThirtyThreeKinds
public import Boltzmann.Molecule.Cutting.ToyCutUpActual
public import Boltzmann.Molecule.Cutting.ToyCutDownActual
public import Boltzmann.Molecule.Cutting.Section15TransInvariantShapes

/-!
# Exact actual-output shape transport for the final TRANS sweeps

Locked source: arXiv:2408.07818v3, Proposition 15.6, page 182.
The A/B distinction is transported through the actual free-output map,
including the additional singleton deletion in its definition. The maps
are produced by the existing cut executor, not supplied output certificates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The source shape predicates compared with the whole actual output.
The A-subtype is kept separately; thirty-three is not called physical good. -/
def Section15TransOutputShapes (M : RawIncidence) (output : MoleculeData)
    (S A : Finset M.Atom) : Prop :=
  (output.incidence.PieceIsElementary Finset.univ Finset.univ ↔ M.PieceIsElementary S A) ∧
  (output.incidence.PieceIsFour Finset.univ Finset.univ ↔ M.PieceIsFour S A) ∧
  (output.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔ M.PieceIsThirtyThree S A) ∧
  (output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ↔ M.PieceIsThirtyThreeA S A) ∧
  (output.incidence.PieceIsFortyFour Finset.univ Finset.univ ↔ M.PieceIsFortyFour S A)

/-- A literal selected free output has precisely its original current
piece's shapes, including the A/B-sensitive internal deletion. -/
theorem section15Trans_actual_free_shapes (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule) (wf : data.WellFormed)
    (A : Finset M.Atom) (hAS : A ⊆ S) :
    M.Section15TransOutputShapes
      (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true) S A := by
  let map := M.toyCutStateFreeMap S stateMap path hC wf A hAS
  have hR := M.toyRefinementPiece_isCMolecule hC S A
  have hN := map.isCMolecule hR
  have elementary := toyReline_pieceIsElementary map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have four := toyReline_pieceIsFour map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have thirtyThree := toyReline_pieceIsThirtyThree map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have thirtyThreeA := toyReline_pieceIsThirtyThreeA map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have fortyFour := toyReline_pieceIsFortyFour map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have elementary' := M.toyRefinementPiece_nested_elementary path hC
    (B := ∅) (C := A) hAS (Finset.empty_subset A) (by simp)
  have four' := M.toyRefinementPiece_nested_four path hC
    (B := ∅) (C := A) hAS (Finset.empty_subset A) (by simp)
  have thirtyThree' := M.toyRefinementPiece_nested_thirtyThree path hC
    (B := ∅) (C := A) hAS (Finset.empty_subset A) (by simp)
  have thirtyThreeA' := M.toyRefinementPiece_nested_thirtyThreeA path hC
    (B := ∅) (C := A) hAS (Finset.empty_subset A) (by simp)
  have fortyFour' := M.toyRefinementPiece_nested_fortyFour path hC
    (B := ∅) (C := A) hAS (Finset.empty_subset A) (by simp)
  simp only [Finset.map_univ_equiv] at elementary four thirtyThree thirtyThreeA fortyFour
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at elementary' four' thirtyThree' thirtyThreeA' fortyFour'
  exact ⟨elementary.trans elementary', four.trans four', thirtyThree.trans thirtyThree',
    thirtyThreeA.trans thirtyThreeA', fortyFour.trans fortyFour'⟩

/-- Shape equivalence includes the literal B-subtype by its existing
definition as thirty-three but not A. -/
theorem Section15TransOutputShapes.thirtyThreeB {output : MoleculeData} {S A : Finset M.Atom}
    (h : M.Section15TransOutputShapes output S A) :
    output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ↔ M.PieceIsThirtyThreeB S A := by
  exact and_congr h.2.2.1 (not_congr h.2.2.2.1)

private theorem result_cast_outputs {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) : (ht.mpr result).outputs = result.outputs := by
  subst T
  rfl

/-- The selected complete UP execution preserves every relevant shape
position by position, including omitted empty bookkeeping entries. -/
theorem ToyUpRun.section15_actual_output_shapes
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyUpRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (inv : M.UpInvariant st) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry => M.Section15TransOutputShapes output entry.1.remaining entry.2)
      (M.toyCutMainActions hC st.remaining data wf stateMap ops).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert inv
  revert ops
  induction run with
  | nil st =>
    intro ops paired inv data wf stateMap
    have heq := List.forall₂_nil_left_iff.mp paired
    subst ops
    simp only [toyCutMainActions, List.filter_nil]
    exact List.Forall₂.nil
  | @cons st next fin A steps step tail ih =>
    intro ops paired inv data wf stateMap
    obtain ⟨op, ops, hcode, hp, rfl⟩ := List.forall₂_cons_left_iff.mp paired
    have hatoms : op.atoms = A := hcode.1
    have ih' := ih hp (step.upInvariant inv)
    by_cases hempty : A = ∅
    · have hop := hcode.1.trans hempty
      have hremain : next.remaining = st.remaining := by
        simpa only [hempty, Finset.sdiff_empty] using toyUpStep_remaining_eq_sdiff step
      rw [hremain] at ih'
      have hfold : ops.foldl (fun S op => S \ op.atoms) st.remaining =
          (op :: ops).foldl (fun S op => S \ op.atoms) st.remaining := by
        simp only [List.foldl_cons, hop, Finset.sdiff_empty]
      rw [toyCutMainActions, dite_eq_left hop]
      rw [result_cast_outputs (M := M) hfold (congrArg M.ToyCutMainResult hfold.symm)]
      simpa [hempty] using ih' data wf stateMap
    · have hop : op.atoms ≠ ∅ := fun h => hempty (hcode.1.symm.trans h)
      have href : op.refinement = [A] := by simpa only [ite_eq_right hempty] using hcode.2
      have hcut := toyUpStep_cut_subset step inv
      have localShape := M.section15Trans_actual_free_shapes st.remaining stateMap path hC wf A hcut
      rw [toyUpStep_remaining_eq_sdiff step, ← hatoms] at ih'
      let actualA := M.toyCutStateSelection st.remaining stateMap op.atoms
      let inner := op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap)
      have later := ih' (data.toyCutMacroExecution wf actualA inner).2
        (data.toyCutMacroExecution_wellFormed wf actualA inner).2
        (M.toyCutStateTransition st.remaining stateMap hC wf op.atoms)
      have hlocal : List.Forall₂
          (fun output entry => M.Section15TransOutputShapes output entry.1.remaining entry.2)
          (data.toyCutMacroExecution wf actualA inner).1 [(st, A)] := by
        simp only [inner, href, List.dropLast_singleton, List.map_nil,
          MoleculeData.toyCutMacroExecution_nil]
        exact List.Forall₂.cons (by simpa only [actualA, hcode.1] using localShape) List.Forall₂.nil
      rw [toyCutMainActions, dite_eq_right hop]
      simpa [hempty, actualA, inner] using List.rel_append hlocal later

/-- The DOWN control relation is reversed, but actual outputs and every
shape predicate retain the original molecule's incidence and directions. -/
theorem ToyDownRun.section15_actual_output_shapes (M : RawIncidence)
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {st fin : UpState M.toyReverse} {steps : List (UpState M.toyReverse × Finset M.Atom)}
    {ops : List (ToyMainAction M)} (run : M.ToyDownRun st steps fin)
    (paired : List.Forall₂ (fun entry op => op.atoms = entry.2 ∧
      op.refinement = (if entry.2 = ∅ then [] else [entry.2])) steps ops)
    (inv : M.toyReverse.UpInvariant st) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry => M.Section15TransOutputShapes output entry.1.remaining entry.2)
      (M.toyCutMainActions hC st.remaining data wf stateMap ops).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert inv
  revert ops
  induction run with
  | nil st =>
    intro ops paired inv data wf stateMap
    have heq := List.forall₂_nil_left_iff.mp paired
    subst ops
    simp only [toyCutMainActions, List.filter_nil]
    exact List.Forall₂.nil
  | @cons st next fin A steps step tail ih =>
    intro ops paired inv data wf stateMap
    obtain ⟨op, ops, hcode, hp, rfl⟩ := List.forall₂_cons_left_iff.mp paired
    have hatoms : op.atoms = A := hcode.1
    have ih' := ih hp (step.upInvariant inv)
    by_cases hempty : A = ∅
    · have hop := hcode.1.trans hempty
      have hremain : next.remaining = st.remaining := by
        simpa only [hempty, Finset.sdiff_empty] using toyUpStep_remaining_eq_sdiff step
      rw [hremain] at ih'
      have hfold : ops.foldl (fun S op => S \ op.atoms) st.remaining =
          (op :: ops).foldl (fun S op => S \ op.atoms) st.remaining := by
        simp only [List.foldl_cons, hop, Finset.sdiff_empty]
      rw [toyCutMainActions, dite_eq_left hop]
      rw [result_cast_outputs (M := M) hfold (congrArg M.ToyCutMainResult hfold.symm)]
      simpa [hempty] using ih' data wf stateMap
    · have hop : op.atoms ≠ ∅ := fun h => hempty (hcode.1.symm.trans h)
      have href : op.refinement = [A] := by simpa only [ite_eq_right hempty] using hcode.2
      have hcut := toyUpStep_cut_subset step inv
      have localShape := M.section15Trans_actual_free_shapes st.remaining stateMap path hC wf A hcut
      rw [toyUpStep_remaining_eq_sdiff step, ← hatoms] at ih'
      let actualA := M.toyCutStateSelection st.remaining stateMap op.atoms
      let inner := op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap)
      have later := ih' (data.toyCutMacroExecution wf actualA inner).2
        (data.toyCutMacroExecution_wellFormed wf actualA inner).2
        (M.toyCutStateTransition st.remaining stateMap hC wf op.atoms)
      have hlocal : List.Forall₂
          (fun output entry => M.Section15TransOutputShapes output entry.1.remaining entry.2)
          (data.toyCutMacroExecution wf actualA inner).1 [(st, A)] := by
        simp only [inner, href, List.dropLast_singleton, List.map_nil,
          MoleculeData.toyCutMacroExecution_nil]
        exact List.Forall₂.cons (by simpa only [actualA, hcode.1] using localShape) List.Forall₂.nil
      rw [toyCutMainActions, dite_eq_right hop]
      simpa [hempty, actualA, inner] using List.rel_append hlocal later

/-- The existing UP local theorem already distinguishes `{33A}` from
`{33B}`. Its exact alternatives are retained along the recorded run. -/
theorem ToyUpRun.section15_piece_shapes
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    {st fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (run : M.ToyUpRun st steps fin) (inv : M.UpInvariant st) (mono : M.MonoProperty st) :
    ∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsTwo entry.1.remaining entry.2 ∨ M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsFour entry.1.remaining entry.2 ∨ M.PieceIsThirtyThreeA entry.1.remaining entry.2 := by
  induction run with
  | nil => simp
  | cons step tail ih =>
    intro entry he hne
    rcases List.mem_cons.mp he with rfl | he
    · exact M.upStep_pieceShape path acyclic (M.isRegular_of_isCMolecule hC) top bottom
        noTwo step inv mono hne
    · exact ih (step.upInvariant inv)
        (M.monoProperty_step path acyclic (M.isRegular_of_isCMolecule hC) top bottom step inv mono)
        entry he hne

theorem section15_list_related {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (paired : List.Forall₂ R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction paired with
  | nil => simp
  | @cons x y xs ys h tail ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

end
end Boltzmann.Molecule.RawIncidence
