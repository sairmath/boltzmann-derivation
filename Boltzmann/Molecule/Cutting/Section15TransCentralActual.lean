module

public import Boltzmann.Molecule.Cutting.Section15TransFinalShapes
public import Boltzmann.Molecule.Cutting.Section15TransActual
public import Boltzmann.Molecule.Cutting.Section15TransInvariantFour

/-!
# Exact actual central TRANS output correspondence and counts

Locked source: arXiv:2408.07818v3, Definition 15.5 and Proposition 15.6,
printed page 182. The literal actual replay is matched position by position
to the original recorded nonempty pieces. Empty control transitions produce
no output. Thus source piece counts count the constructed complete output
molecules, not merely abstract cuts with an equal final atom cardinality.
The A-type shape is not identified with physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Count a source incidence property on the actual complete outputs. -/
def section15ActualOutputCount (P : RawIncidence → Prop) (outputs : List MoleculeData) : ℕ :=
  (outputs.filter fun output => P output.incidence).length

@[simp] theorem section15ActualOutputCount_append (P : RawIncidence → Prop)
    (left right : List MoleculeData) :
    section15ActualOutputCount P (left ++ right) =
      section15ActualOutputCount P left + section15ActualOutputCount P right := by
  simp only [section15ActualOutputCount, List.filter_append, List.length_append]

private theorem result_cast_outputs {S T : Finset M.Atom}
    (h : S = T) (ht : M.ToyCutMainResult T = M.ToyCutMainResult S)
    (result : M.ToyCutMainResult S) : (ht.mpr result).outputs = result.outputs := by
  subst T
  rfl

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by
  subst T
  rfl

/-- Actual unsplit central actions preserve all relevant source shapes
at every original pre-state, using the proved live-focus invariant. -/
theorem Section15TransDnRun.actual_action_output_shapes
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (ops : List (ToyMainAction M))
    (atoms : ops.map ToyMainAction.atoms = steps.map Prod.snd)
    (unsplit : ∀ op ∈ ops, op = .bookkeeping ∨ op.refinement = [op.atoms])
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1.remaining entry.2)
      (M.toyCutMainActions hC st.remaining data wf stateMap ops).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  revert data
  revert ops
  revert inv
  induction run with
  | nil st =>
      intro inv ops atoms unsplit data wf stateMap
      have empty : ops = [] := by simpa using atoms
      subst ops
      simp only [toyCutMainActions, List.filter_nil]
      exact List.Forall₂.nil
  | @cons st next fin C steps step tail ih =>
      intro inv ops atoms unsplit data wf stateMap
      have nonempty : ops ≠ [] := by
        intro empty
        simp [empty] at atoms
      obtain ⟨op, ops, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have paired := List.cons.inj (by simpa only [List.map_cons] using atoms)
      have hatoms : op.atoms = C := paired.1
      have remaining := paired.2
      have laterUnsplit : ∀ action ∈ ops,
          action = .bookkeeping ∨ action.refinement = [action.atoms] :=
        fun action member => unsplit action (List.mem_cons_of_mem op member)
      have ih' := ih (step.invariant inv) ops remaining laterUnsplit
      by_cases empty : C = ∅
      · have hop := hatoms.trans empty
        have hremain : next.remaining = st.remaining := by
          simpa only [empty, Finset.sdiff_empty] using step.remaining_eq
        rw [hremain] at ih'
        have hfold : ops.foldl (fun S op => S \ op.atoms) st.remaining =
            (op :: ops).foldl (fun S op => S \ op.atoms) st.remaining := by
          simp only [List.foldl_cons, hop, Finset.sdiff_empty]
        rw [toyCutMainActions, dite_eq_left hop]
        rw [result_cast_outputs hfold (congrArg M.ToyCutMainResult hfold.symm)]
        simpa [empty] using ih' data wf stateMap
      · have hop : op.atoms ≠ ∅ := fun h => empty (hatoms.symm.trans h)
        have href : op.refinement = [C] := by
          rcases unsplit op List.mem_cons_self with equal | refined
          · subst op
            exact False.elim (hop rfl)
          · simpa only [hatoms] using refined
        have localShape := M.section15Trans_actual_free_shapes st.remaining stateMap
          path hC wf C (step.cut_subset inv)
        rw [step.remaining_eq, ← hatoms] at ih'
        let actualC := M.toyCutStateSelection st.remaining stateMap op.atoms
        let inner := op.refinement.dropLast.map (M.toyCutStateSelection st.remaining stateMap)
        have later := ih' (data.toyCutMacroExecution wf actualC inner).2
          (data.toyCutMacroExecution_wellFormed wf actualC inner).2
          (M.toyCutStateTransition st.remaining stateMap hC wf op.atoms)
        have hlocal : List.Forall₂
            (fun output entry => M.Section15TransOutputShapes output entry.1.remaining entry.2)
            (data.toyCutMacroExecution wf actualC inner).1 [(st, C)] := by
          simp only [inner, href, List.dropLast_singleton, List.map_nil,
            MoleculeData.toyCutMacroExecution_nil]
          exact List.Forall₂.cons (by simpa only [actualC, hatoms] using localShape) List.Forall₂.nil
        rw [toyCutMainActions, dite_eq_right hop]
        simpa [empty, actualC, inner] using List.rel_append hlocal later

/-- The exact replay selected by the implementation, not an alternative
execution with equal counts, has the source output correspondence. -/
theorem Section15TransDnRun.actual_replay_output_shapes
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A Q : Finset M.Atom} {st fin : M.Section15TransState}
    {steps : List (M.Section15TransState × Finset M.Atom)}
    (run : M.Section15TransDnRun A Q st steps fin)
    (inv : M.Section15TransInvariant A st)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece st.remaining st.remaining).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1.remaining entry.2)
      (M.section15TransDn_actual_replay hC run data wf stateMap).outputs
      (steps.filter fun entry => decide (entry.2 ≠ ∅)) := by
  have specs := Classical.choose_spec run.exists_actual_actions
  have paired := run.actual_action_output_shapes path hC inv
    (Classical.choose run.exists_actual_actions) specs.1 specs.2 data wf stateMap
  unfold section15TransDn_actual_replay
  rw [result_transport_outputs]
  exact paired

/-- Positionwise source equivalence gives equality of literal output
counts. This lemma counts complete output molecules and keeps repetitions. -/
theorem section15ActualOutputCount_eq_of_forall₂
    {α : Type} (P : RawIncidence → Prop) (Q : α → Prop)
    {outputs : List MoleculeData} {entries : List α}
    (paired : List.Forall₂ (fun output entry => P output.incidence ↔ Q entry) outputs entries) :
    section15ActualOutputCount P outputs = (entries.filter fun entry => Q entry).length := by
  induction paired with
  | nil => rfl
  | @cons output entry outputs entries eq _ ih =>
      by_cases yes : Q entry
      · simp only [section15ActualOutputCount, List.filter_cons,
          decide_eq_true (eq.mpr yes), decide_eq_true yes, ite_true, List.length_cons]
        exact congrArg Nat.succ ih
      · have no : ¬ P output.incidence := fun h => yes (eq.mp h)
        simp only [section15ActualOutputCount, List.filter_cons,
          decide_eq_false no, decide_eq_false yes, Bool.false_eq_true, ite_false]
        exact ih

/-- Filtering out control transitions leaves any nonempty source shape
count unchanged. The premise is only the shape's impossibility on an empty cut. -/
theorem section15TransCount_filter_nonempty
    (P : Finset M.Atom → Finset M.Atom → Prop)
    (nonempty : ∀ S, ¬ P S ∅)
    (steps : List (M.Section15TransState × Finset M.Atom)) :
    ((steps.filter fun entry => decide (entry.2 ≠ ∅)).filter
      fun entry => P entry.1.remaining entry.2).length = M.section15TransCount P steps := by
  unfold section15TransCount
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro entry _
  by_cases empty : entry.2 = ∅
  · simp [empty, nonempty]
  · simp [empty]

end
end Boltzmann.Molecule.RawIncidence
