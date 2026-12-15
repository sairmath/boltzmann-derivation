module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnExecution
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsPreprocess

/-!
# Actual MAINTRDN preprocessing output shapes and lower-seed four budget

Source: arXiv:2408.07818v3, dual Definition 15.9 Option 2(1) and
Proposition 15.10, pages 184--185. The source lower-seed and degree-two
cleanup control is executed as real original-data singleton cuts.
Reversal proves only their original elementary shape and same-side
conditions. Actual original cut maps identify every emitted output.
The original XMinusZero cardinality bounds fours; cleanup adds none.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Each cleanup output is elementary and contributes zero fours, using
its original degree-two pre-state and the derived same-side condition. -/
theorem section15MaintrDnDegreeTwoRun_actual_shapes_count
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts)
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.toyReverse.Section15MaintrDegreeTwoRun A S cuts T)
    (noBottom : M.toyReverse.NoCBottomFixedEndIn S (A ∩ S))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    let outputs := (M.toyCutMainActions allC S data wf stateMap (cuts.map ToyMainAction.upperSingle)).outputs
    (∀ output ∈ outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs = 0 := by
  induction run using @Section15MaintrDegreeTwoRun.rec M.toyReverse A generalizing data with
  | nil =>
      dsimp only
      rw [List.map_nil, toyCutMainActions]
      simp [section15ActualOutputCount]
  | @cons S T n cuts member degree tail ih =>
      have reversed := M.toyReverse.section15MaintrPreprocess_two_shape
        (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC noBottom member degree
      have two := (M.toyReverse_pieceIsTwo allC _ _).mp reversed
      have elementary := M.pieceIsElementary_of_pieceIsTwo two
      have head := M.section15Maintr_actual_singleton_shapes path allC
        (Finset.mem_inter.mp member).2 elementary data wf stateMap
      have shapes := M.section15Trans_actual_free_shapes S stateMap path allC wf {n}
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp member).2)
      have notFour := (M.section15MaintrCore_shapes_noFour (Or.inl two)).2
      have headNoFour := fun four => notFour (shapes.2.1.mp four)
      let selected := M.toyCutStateSelection S stateMap {n}
      have later := ih (M.toyReverse.section15MaintrPreprocess_noBottom_step (M.toyReverse_linePath path)
        (M.toyReverse_parentAcyclic acyclic) allC (M.toyReverse_twoBottomPorts top) noBottom member degree)
        (data.toyCutMacroExecution wf selected []).2
        (data.toyCutMacroExecution_wellFormed wf selected []).2
        (M.toyCutStateTransition S stateMap allC wf {n})
      dsimp only
      rw [List.map_cons, toyCutMainActions, dite_eq_right (by simp [ToyMainAction.atoms])]
      simp only [ToyMainAction.refinement, ToyMainAction.atoms, List.dropLast_singleton,
        List.map_nil, MoleculeData.toyCutMacroExecution_nil, List.singleton_append]
      rw [List.dropLast_singleton, List.map_nil]
      refine ⟨?_, ?_⟩
      · intro output member
        rcases List.mem_cons.mp member with rfl | member
        · exact head
        · exact later.1 output member
      · simpa only [selected, section15ActualOutputCount, List.filter_cons,
          decide_eq_false headNoFour, Bool.false_eq_true, ↓reduceIte] using later.2

private theorem seed_then_cleanup
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (full : M.IsFull) (orientation : M.BondOrientationWellFormed) {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    (seeds : List M.Atom) (distinct : seeds.Nodup)
    (original : seeds.toFinset ⊆ M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A)
    (S T : Finset M.Atom) (live : seeds.toFinset ⊆ S)
    (removed : Finset.univ \ S ⊆ A ∪ M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A)
    (cleanup : List M.Atom)
    (run : M.toyReverse.Section15MaintrDegreeTwoRun A (S \ seeds.toFinset) cleanup T)
    (noBottom : M.toyReverse.NoCBottomFixedEndIn (S \ seeds.toFinset) (A ∩ (S \ seeds.toFinset)))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    let outputs := (M.toyCutMainActions allC S data wf stateMap
      ((seeds ++ cleanup).map ToyMainAction.upperSingle)).outputs
    (∀ output ∈ outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs ≤ seeds.length := by
  induction seeds generalizing S data with
  | nil =>
      simp only [List.toFinset_nil, Finset.sdiff_empty] at run noBottom
      simpa only [List.nil_append, List.length_nil, Nat.le_zero] using
        section15MaintrDnDegreeTwoRun_actual_shapes_count path acyclic allC top run noBottom data wf stateMap
  | cons n rest ih =>
      have nseed : n ∈ M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A := original (by simp)
      have nlive : n ∈ S := live (by simp)
      have noTop := M.toyReverse.section15MaintrCore_initial_plus_noTop
        (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC full
        (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
        (M.toyReverse_bondOrientation orientation) w.toyReverse removed
      have reversed := M.toyReverse.toy_singleton_elementary_noTop
        (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
        (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top) noTop
        (Finset.mem_inter.mpr ⟨nlive, M.toyReverse.section15Trans_partner_mem_plus
          (M.toyReverse_bondOrientation orientation) w.toyReverse nseed⟩) nlive
      have elementary := (M.toyReverse_pieceIsElementary allC _ _).mp reversed
      have head := M.section15Maintr_actual_singleton_shapes path allC nlive elementary data wf stateMap
      have sets : (S \ {n}) \ rest.toFinset = S \ (n :: rest).toFinset := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_singleton, List.toFinset_cons, Finset.mem_insert]
        tauto
      have nextLive : rest.toFinset ⊆ S \ {n} := by
        intro a member
        refine Finset.mem_sdiff.mpr ⟨live (by simp [List.mem_toFinset.mp member]), ?_⟩
        intro equal
        have same := Finset.mem_singleton.mp equal
        exact (List.nodup_cons.mp distinct).1 (same ▸ List.mem_toFinset.mp member)
      have nextRemoved : Finset.univ \ (S \ {n}) ⊆ A ∪ M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A := by
        intro a member
        by_cases equal : a = n
        · exact Finset.mem_union_right _ (equal ▸ nseed)
        · apply removed
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro survivor
          exact (Finset.mem_sdiff.mp member).2 (Finset.mem_sdiff.mpr ⟨survivor,
            by simpa only [Finset.mem_singleton] using equal⟩)
      let selected := M.toyCutStateSelection S stateMap {n}
      have later := ih (List.nodup_cons.mp distinct).2
        (fun a member => original (by simp [List.mem_toFinset.mp member]))
        (S \ {n}) nextLive nextRemoved (sets.symm ▸ run) (sets.symm ▸ noBottom)
        (data.toyCutMacroExecution wf selected []).2
        (data.toyCutMacroExecution_wellFormed wf selected []).2
        (M.toyCutStateTransition S stateMap allC wf {n})
      dsimp only
      rw [List.cons_append, List.map_cons, toyCutMainActions, dite_eq_right (by simp [ToyMainAction.atoms])]
      simp only [ToyMainAction.refinement, ToyMainAction.atoms, List.dropLast_singleton,
        List.map_nil, MoleculeData.toyCutMacroExecution_nil, List.singleton_append]
      refine ⟨?_, ?_⟩
      · intro output member
        rcases List.mem_cons.mp member with rfl | member
        · exact head
        · exact later.1 output member
      · change section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
          ([data.toyCutOutput wf selected true] ++
            (M.toyCutMainActions allC (S \ {n}) (data.toyCutMacroExecution wf selected []).2
              (data.toyCutMacroExecution_wellFormed wf selected []).2
              (M.toyCutStateTransition S stateMap allC wf {n})
              ((rest ++ cleanup).map ToyMainAction.upperSingle)).outputs) ≤ rest.length + 1
        rw [section15ActualOutputCount_append]
        have firstBound : section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
            [data.toyCutOutput wf selected true] ≤ 1 :=
          List.length_filter_le _ _
        exact (Nat.add_le_add firstBound later.2).trans_eq (Nat.add_comm 1 rest.length)

private theorem cast_outputs {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

/-- Actual original-data lower-seed preprocessing is elementary and has
no B or 44 output; its four budget is the exact original lower seed. -/
theorem section15MaintrDnPreprocess_actual_shapes_four_le
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull) :
    let outputs := (data.section15MaintrDnPreprocessExecution wf allC orientation A).outputs
    (∀ output ∈ outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs ≤
      (data.incidence.section15XMinusZero orientation A).card := by
  let M := data.incidence
  let reverseOrientation := M.toyReverse_bondOrientation orientation
  have result := seed_then_cleanup wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full orientation w
    (M.toyReverse.section15XPlusZero reverseOrientation A).toList (Finset.nodup_toList _)
    (by simp only [Finset.toList_toFinset]; exact Finset.Subset.refl _)
    Finset.univ (M.toyReverse.section15MaintrPreprocess reverseOrientation A).2
    (Finset.subset_univ _) (by simp)
    (M.toyReverse.section15MaintrPreprocess reverseOrientation A).1
    (by simpa only [Finset.toList_toFinset] using (M.toyReverse.section15MaintrPreprocess_spec reverseOrientation A).1)
    (by
      simpa only [Finset.toList_toFinset] using
        M.toyReverse.section15MaintrPreprocess_initial_noBottom
          (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
          allC full reverseOrientation w.toyReverse)
    data wf M.toyCutInitialStateMap
  dsimp only
  unfold section15MaintrDnPreprocessExecution
  rw [cast_outputs, data.incidence.section15MaintrDnPreprocessCuts_reverse orientation A]
  simpa only [section15MaintrPreprocessCuts, Finset.length_toList,
    M.section15Reverse_XPlusZero orientation A] using result

end
end Boltzmann.Molecule.MoleculeData
