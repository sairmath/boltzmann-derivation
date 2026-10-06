module

public import Boltzmann.Estimates.Prop1217ActualNonprimitiveComponentRefinement
public import Boltzmann.Molecule.Cutting.Lemma126Tree

/-!
# The two actual time subcases on the recorded tally

Reduction 1 uses Lemma 12.6 to replace a nonprimitive 33A component by a
good component, possibly followed by a normal Two. Produce that operation
tree on the actual tally, including legality, the proper cut and its Sound
certificate. The variables and initial link context are the same; only
the support is intersected with the original two time cells.

This does not assert preservation of all later live-port witnesses or a
global factor bound for the refined list.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Actual two-subcase producer for a nonprimitive recorded 33A. It does
not take an operation, legality, local goodness or refinement as input. -/
theorem q1217_actual_nonprimitive_time_refinement
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (ctx : GoodnessContext d M)
    (monotone : TimeMonotone M ctx.restriction)
    (cycleEnds : M.CycleEndsAreCAtoms ctx.layers)
    (T : M.proposition1217Tally) (whole : T.start = Finset.univ)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom}
    (atIndex : T.steps[i]? = some sa)
    (shape : M.PieceIsThirtyThreeA sa.1 sa.2)
    {n n' : M.Atom} (different : n ≠ n') (pair : sa.2 = {n, n'})
    (parent : M.Parent n n') (nonprimitive : ¬ M.PrimitivePair ctx.layers n n') :
    let mol := q1217TallyComponents T
    let X := (CutComponent.remainderOf M sa.1).piece sa.2
    ∃ tree : OperationTree M (Definition94Variables d M),
      tree.subCases = 2 ∧
      ∀ branch : OperationTree.Branch tree,
        branch.Legal ⟨mol, ctx.restriction⟩ ∧
        (branch.run ⟨mol, ctx.restriction⟩).restriction ⊆ ctx.restriction ∧
        (∃ Y, (branch.run ⟨mol, ctx.restriction⟩).molecule[i]? = some Y ∧
          ({ ctx with restriction := (branch.run ⟨mol, ctx.restriction⟩).restriction } :
            GoodnessContext d M).IsGood
              ((branch.run ⟨mol, ctx.restriction⟩).molecule.take i) Y) ∧
        ((branch.run ⟨mol, ctx.restriction⟩).molecule = mol ∨
          ∃ m ∈ ({n, n'} : Finset M.Atom),
            (branch.run ⟨mol, ctx.restriction⟩).molecule = mol.cutAt i {m} ∧
            mol.LegalCut i {m} ∧ X.atoms \ {m} ≠ ∅ ∧
            (mol.cutAt i {m}).Sound ∧
            (branch.run ⟨mol, ctx.restriction⟩).molecule[i + 1]? =
              some (X.remainder {m}) ∧ (X.remainder {m}).IsTwo) := by
  intro mol X
  have atComponent : mol[i]? = some X := by
    simp only [mol, X, q1217TallyComponents, List.getElem?_map, atIndex, Option.map_some]
  let nearCtx : GoodnessContext d M :=
    { ctx with restriction := ctx.restriction ∩ timeCases d M ctx.epsilon n n' ⟨1, by norm_num⟩ }
  have nearMonotone : TimeMonotone M nearCtx.restriction := fun z hz => monotone z hz.1
  have nearTime : nearCtx.TimesNear n n' := fun z hz => le_of_lt hz.2
  have nearResult := (q1217_actual_nonprimitive_component_refinement path acyclic regular top bottom
    full nearCtx nearMonotone cycleEnds T whole atIndex shape different pair parent nonprimitive).2 nearTime
  have farGood : ∀ hj : 0 < 2,
      ({ ctx with restriction := ctx.restriction ∩ timeCases d M ctx.epsilon n n' ⟨0, hj⟩ } :
        GoodnessContext d M).IsGood (mol.take i) X := by
    intro hj
    let farCtx : GoodnessContext d M :=
      { ctx with restriction := ctx.restriction ∩ timeCases d M ctx.epsilon n n' ⟨0, hj⟩ }
    have farMonotone : TimeMonotone M farCtx.restriction := fun z hz => monotone z hz.1
    have farTime : farCtx.TimesFar n n' := fun z hz => hz.2
    exact Or.inr (Or.inl ((q1217_actual_nonprimitive_component_refinement path acyclic regular top
      bottom full farCtx farMonotone cycleEnds T whole atIndex shape different pair parent
      nonprimitive).1 farTime))
  rcases nearResult with good | ⟨m, member, legal, proper, sound, good, normal⟩
  · refine ⟨timeSplitOnly d M ctx.epsilon n n', timeSplitOnly_subCases d M ctx.epsilon n n', ?_⟩
    intro branch
    change OperationTree.Branch (OperationTree.split 2 _ _) at branch
    cases branch with
    | split j tail =>
      obtain ⟨j, hj⟩ := j
      change OperationTree.Branch OperationTree.leaf at tail
      cases tail
      refine ⟨⟨timeCases_wellFormed d M ctx.epsilon n n', trivial⟩,
        fun _ hz => hz.1, ⟨X, atComponent, ?_⟩, Or.inl rfl⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact farGood hj
      · exact Or.inr (Or.inl good)
  · refine ⟨timeSplitCut d M ctx.epsilon n n' i m,
      timeSplitCut_subCases d M ctx.epsilon n n' i m, ?_⟩
    intro branch
    change OperationTree.Branch (OperationTree.split 2 _ _) at branch
    cases branch with
    | split j tail =>
      obtain ⟨j, hj⟩ := j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · change OperationTree.Branch OperationTree.leaf at tail
        cases tail
        exact ⟨⟨timeCases_wellFormed d M ctx.epsilon n n', trivial⟩,
          fun _ hz => hz.1, ⟨X, atComponent, farGood hj⟩, Or.inl rfl⟩
      · change OperationTree.Branch (OperationTree.cut i {m} OperationTree.leaf) at tail
        cases tail with
        | cut tail =>
          cases tail
          have nonempty : ({m} : Finset M.Atom) ≠ ∅ := Finset.singleton_ne_empty m
          have cut := mol.cutAt_eq_append_of_proper atComponent nonempty proper
          have take : (mol.cutAt i {m}).take i = mol.take i := by
            rw [cut, List.append_assoc, List.take_left' (mol.length_take_of_getElem atComponent)]
          refine ⟨⟨timeCases_wellFormed d M ctx.epsilon n n', legal, trivial⟩,
            fun _ hz => hz.1, ⟨X.piece {m}, mol.cutAt_getElem_piece atComponent nonempty proper, ?_⟩,
            Or.inr ⟨m, member, rfl, legal, proper, sound,
              mol.cutAt_getElem_remainder atComponent nonempty proper, normal⟩⟩
          change nearCtx.IsGood ((mol.cutAt i {m}).take i) (X.piece {m})
          rw [take]
          exact Or.inl good

end Boltzmann.HardSphere
