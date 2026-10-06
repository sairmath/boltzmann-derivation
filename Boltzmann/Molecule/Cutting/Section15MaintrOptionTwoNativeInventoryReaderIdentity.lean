module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentReaders

/-!
# Exact saved-reader identities for actual Option 2 tree continuation

Source: Definitions 8.16 and 15.9. Surviving-set transports do not replace
the actual complete molecule or its stored reader. These identities let a
later native cut tree continue at the exact saved leaf, not a same-data
leaf with an unrelated coordinate function.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Section15MaintrWeakReader
variable {M : RawIncidence} {layers : LayerData M} {d : ℕ}

private theorem mpr_mpr {α β γ : Type} (h : α = β) (g : β = γ) (x : γ) :
    h.mpr (g.mpr x) = (h.trans g).mpr x := by
  cases h
  cases g
  rfl

private theorem cast_pair {S T : Finset M.Atom} {data other : MoleculeData}
    {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence}
    {otherMap : (M.toyRefinementPiece T T).ToyCutIncidenceMap other.incidence}
    (sameSet : S = T) (sameData : data = other) (sameMap : HEq stateMap otherMap)
    (typeEqual : M.Section15MaintrWeakReader layers d T other otherMap =
      M.Section15MaintrWeakReader layers d S data stateMap)
    (reader : M.Section15MaintrWeakReader layers d S data stateMap) :
    (⟨other, (typeEqual.mpr reader).read⟩ : ToyCutReadOutput M d) = ⟨data, reader.read⟩ := by
  subst T
  subst other
  cases sameMap
  rfl

private def resultCastReader {S T : Finset M.Atom} (equal : S = T)
    (typeEqual : M.ToyCutMainResult T = M.ToyCutMainResult S) (result : M.ToyCutMainResult S)
    (reader : M.Section15MaintrWeakReader layers d S result.remainder result.stateMap) :
    M.Section15MaintrWeakReader layers d T (typeEqual.mpr result).remainder
      (typeEqual.mpr result).stateMap := by
  subst T
  exact reader

private theorem result_cast_pair {S T : Finset M.Atom} (equal : S = T)
    (typeEqual : M.ToyCutMainResult T = M.ToyCutMainResult S) (result : M.ToyCutMainResult S)
    (reader : M.Section15MaintrWeakReader layers d S result.remainder result.stateMap) :
    (⟨(typeEqual.mpr result).remainder,
      (resultCastReader equal typeEqual result reader).read⟩ : ToyCutReadOutput M d) =
      ⟨result.remainder, reader.read⟩ := by
  subst T
  rfl

private def stateCastReader {S T : Finset M.Atom} {data : MoleculeData}
    {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence}
    (equal : S = T)
    (typeEqual : (M.toyRefinementPiece T T).ToyCutIncidenceMap data.incidence =
      (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (reader : M.Section15MaintrWeakReader layers d S data stateMap) :
    M.Section15MaintrWeakReader layers d T data (typeEqual.mpr stateMap) := by
  subst T
  exact reader

private theorem state_cast_pair {S T : Finset M.Atom} {data : MoleculeData}
    {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence}
    (equal : S = T)
    (typeEqual : (M.toyRefinementPiece T T).ToyCutIncidenceMap data.incidence =
      (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (reader : M.Section15MaintrWeakReader layers d S data stateMap) :
    (⟨data, (stateCastReader equal typeEqual reader).read⟩ : ToyCutReadOutput M d) =
      ⟨data, reader.read⟩ := by
  subst T
  rfl

/-- A surviving-set transport preserves the entire dependent reader pair. -/
theorem transport_pair {S T : Finset M.Atom} (equal : S = T)
    (result : M.ToyCutMainResult S)
    (reader : M.Section15MaintrWeakReader layers d S result.remainder result.stateMap) :
    (⟨(equal ▸ result).remainder, (reader.transport equal result).read⟩ : ToyCutReadOutput M d) =
      ⟨result.remainder, reader.read⟩ := by
  subst T
  rfl

/-- The structured saved reader equals the final dependent reader pair of
the literal main-action executor, including the fixed-branch coordinate map. -/
theorem mainActions_pair {S : Finset M.Atom} {data : MoleculeData}
    {stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence}
    (reader : M.Section15MaintrWeakReader layers d S data stateMap)
    (allC : M.IsCMolecule) (wf : data.WellFormed) (ops : List (ToyMainAction M)) :
    (⟨(M.toyCutMainActions allC S data wf stateMap ops).remainder,
      (reader.mainActions allC wf ops).read⟩ : ToyCutReadOutput M d) =
      (M.toyCutMainActionsReaders allC S data wf stateMap ops M d reader.read).2 := by
  induction ops generalizing S data with
  | nil =>
    rw [toyCutMainActionsReaders]
    unfold mainActions
    dsimp only
    apply cast_pair rfl
    · rw [toyCutMainActions]
    · rw [toyCutMainActions]
  | cons op rest ih =>
    by_cases empty : op.atoms = ∅
    · have fold : rest.foldl (fun T op => T \ op.atoms) S =
          (op :: rest).foldl (fun T op => T \ op.atoms) S := by
        simp only [List.foldl_cons, empty, Finset.sdiff_empty]
      rw [toyCutMainActionsReaders, ite_eq_left empty]
      trans (⟨((congrArg M.ToyCutMainResult fold.symm).mpr
          (M.toyCutMainActions allC S data wf stateMap rest)).remainder,
        (resultCastReader fold (congrArg M.ToyCutMainResult fold.symm) _
          (reader.mainActions allC wf rest)).read⟩ : ToyCutReadOutput M d)
      · unfold mainActions
        dsimp only
        rw [dite_eq_left empty]
        simp only [id_eq, mpr_mpr]
        apply cast_pair rfl
        · rw [toyCutMainActions, dite_eq_left empty]
        · rw [toyCutMainActions, dite_eq_left empty]
      · exact (result_cast_pair fold _ _ _).trans (ih reader wf)
    · rw [toyCutMainActionsReaders, ite_eq_right empty]
      trans (⟨(M.toyCutMainActions allC (S \ op.atoms)
          (data.toyCutOutput wf (M.toyCutStateSelection S stateMap op.atoms) false)
          (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap op.atoms) false)
          (M.toyCutStateTransition S stateMap allC wf op.atoms) rest).remainder,
        ((reader.fixed allC wf op.atoms).mainActions allC
          (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap op.atoms) false)
          rest).read⟩ : ToyCutReadOutput M d)
      · unfold mainActions
        dsimp only
        rw [dite_eq_right empty]
        simp only [id_eq, mpr_mpr]
        apply cast_pair rfl
        · rw [toyCutMainActions, dite_eq_right empty]
        · rw [toyCutMainActions, dite_eq_right empty]
      · exact ih (reader.fixed allC wf op.atoms)
          (data.toyCutOutput_wellFormed wf (M.toyCutStateSelection S stateMap op.atoms) false)

/-- The saved component reader is precisely the fixed leaf of its own
actual cut/sweep operation, in either sweep direction. -/
theorem componentAdvance_pair {state : M.Section15MaintrComponentState}
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (C marks : Finset M.Atom)
    (direction : Section15SweepDirection) :
    (⟨(state.advance path allC C marks).data,
      (reader.componentAdvance path allC C marks).read⟩ : ToyCutReadOutput M d) =
      ((state.selection C marks).readCut path allC direction M d reader.read).remainder := by
  let entry := state.selection C marks
  by_cases empty : entry.selected path allC = ∅
  · have unchanged : state.remaining = entry.before \ entry.selected path allC := by
      rw [empty, Finset.sdiff_empty]
      rfl
    rw [Section15MaintrComponentSelection.readCut, ite_eq_left empty]
    trans (⟨state.data,
      (stateCastReader unchanged
        (congrArg (fun R => (M.toyRefinementPiece R R).ToyCutIncidenceMap state.data.incidence)
          unchanged.symm) reader).read⟩ : ToyCutReadOutput M d)
    · unfold componentAdvance
      dsimp only
      rw [dite_eq_left empty]
      simp only [id_eq]
      apply cast_pair rfl
      · change state.data = (entry.cutDown path allC).remainder
        rw [Section15MaintrComponentSelection.cutDown, dite_eq_left empty]
        rfl
      · change HEq _ (entry.cutDown path allC).stateMap
        rw [Section15MaintrComponentSelection.cutDown, dite_eq_left empty]
        rfl
    · exact state_cast_pair unchanged _ reader
  · rw [Section15MaintrComponentSelection.readCut, ite_eq_right empty]
    unfold componentAdvance
    dsimp only
    rw [dite_eq_right empty]
    simp only [id_eq]
    apply cast_pair rfl
    · change _ = (entry.cutDown path allC).remainder
      rw [Section15MaintrComponentSelection.cutDown, dite_eq_right empty]
    · change HEq _ (entry.cutDown path allC).stateMap
      rw [Section15MaintrComponentSelection.cutDown, dite_eq_right empty]
      rfl

/-- With no remaining components, the exact saved reader pair is unchanged. -/
theorem components_nil_pair {state : M.Section15MaintrComponentState}
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (marks : Finset M.Atom) :
    (⟨(M.section15MaintrComponentExecute path allC marks state []).finalState.data,
      (reader.components path allC marks []).read⟩ : ToyCutReadOutput M d) =
      ⟨state.data, reader.read⟩ := by
  unfold components
  dsimp only
  simp only [id_eq]
  apply cast_pair
  · rw [section15MaintrComponentExecute]
  · rw [section15MaintrComponentExecute]
  · rw [section15MaintrComponentExecute]

/-- Removing the first component recurses on its precise saved reader;
this is an equality of dependent reader pairs, not only molecules. -/
theorem components_cons_pair {state : M.Section15MaintrComponentState}
    (reader : M.Section15MaintrWeakReader layers d state.remaining state.data state.stateMap)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (marks C : Finset M.Atom)
    (rest : List (Finset M.Atom)) :
    (⟨(M.section15MaintrComponentExecute path allC marks state (C :: rest)).finalState.data,
      (reader.components path allC marks (C :: rest)).read⟩ : ToyCutReadOutput M d) =
      ⟨(M.section15MaintrComponentExecute path allC marks
          (state.advance path allC C marks) rest).finalState.data,
        ((reader.componentAdvance path allC C marks).components path allC marks rest).read⟩ := by
  unfold components
  dsimp only
  simp only [id_eq]
  apply cast_pair
  · rw [section15MaintrComponentExecute]
  · rw [section15MaintrComponentExecute]
  · rw [section15MaintrComponentExecute]

end Section15MaintrWeakReader
end
end Boltzmann.Molecule.RawIncidence
