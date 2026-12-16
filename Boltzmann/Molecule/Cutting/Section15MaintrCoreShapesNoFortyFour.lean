module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesActual

/-!
# No degree-four pair in actual MAINTRUP core outputs

Locked source: arXiv:2408.07818v3, Proposition 15.10. Unsplit outputs
use exact shape transport. The actual greedy-triple first refinement has
one atom by its literal two-stage decoders, and the second refinement is
the actual fixed thirty-three output. No atomless data is discarded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The first actual inner free branch has exactly the original selected
atom carrier; both decoders, not a cardinality-chosen bijection, are used. -/
theorem section15MaintrCore_inner_free_atomCount (data : MoleculeData) (wf : data.WellFormed)
    (A B : Finset data.incidence.Atom) (inside : B ⊆ A) :
    ((data.toyCutOutput wf A true).toyCutOutput (data.toyCutOutput_wellFormed wf A true)
      (data.toyCutFreeSelection wf A B) true).incidence.atomCount = B.card := by
  let free := data.toyCutOutput wf A true
  let freeWF := data.toyCutOutput_wellFormed wf A true
  let selected := data.toyCutFreeSelection wf A B
  let output := free.toyCutOutput freeWF selected true
  let first := data.toyCutOutputAtoms wf A true
  let second := free.toyCutOutputAtoms freeWF selected true
  let decode : output.incidence.Atom ≃ {a : data.incidence.Atom // a ∈ B} :=
    { toFun := fun a => ⟨(first (second a).1).1, by
        exact (data.mem_toyCutFreeSelection wf A B _).mp (of_decide_eq_true (second a).2)⟩
      invFun := fun a => second.symm ⟨first.symm ⟨a.1, by simp only [inside a.2, decide_true]⟩, by
        apply decide_eq_true
        apply (data.mem_toyCutFreeSelection wf A B _).mpr
        change (first (first.symm _)).1 ∈ B
        rw [Equiv.apply_symm_apply]
        exact a.2⟩
      left_inv := by
        intro a
        apply second.injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        apply first.injective
        rw [Equiv.apply_symm_apply]
      right_inv := by
        intro a
        apply Subtype.ext
        change (first (second (second.symm _)).1).1 = a.1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have count := Fintype.card_congr decode
  simpa only [Identity.card, Fintype.card_coe] using count

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- The exact original selection map preserves the selected cardinality. -/
theorem section15MaintrCore_selection_card (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (B : Finset M.Atom) (inside : B ⊆ S) :
    (M.toyCutStateSelection S stateMap B).card = B.card := by
  have decode := M.toyCutStateSelection_original S stateMap B inside
  have injective : Function.Injective
      (fun a => (M.toyFreeAtomEquiv S (stateMap.atoms.symm a)).1) := by
    intro a b equal
    exact stateMap.atoms.symm.injective ((M.toyFreeAtomEquiv S).injective (Subtype.ext equal))
  have count := congrArg Finset.card decode
  rw [Finset.card_image_of_injective _ injective] at count
  exact count

/-- The three actual source alternatives exclude forty-four by atom
cardinality or conflicting degrees on the same retained atom. -/
theorem section15MaintrCore_shapes_noFortyFour {S A : Finset M.Atom}
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsThirtyThree S A) :
    ¬ M.PieceIsFortyFour S A := by
  intro four
  have card := M.card_eq_two_of_pieceIsFortyFour four
  rcases shape with two | three | pair
  · rw [M.card_eq_one_of_pieceIsTwo two] at card
    omega
  · rw [M.card_eq_one_of_pieceIsThree three] at card
    omega
  · obtain ⟨m, member⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have degree := M.pieceDegree_eq_three_of_pieceIsThirtyThree pair m member
    have other := M.pieceDegree_eq_four_of_pieceIsFortyFour four m member
    omega

/-- The actual macro-first output of every source core step excludes
forty-four, including the original triple's free-then-fixed refinement. -/
theorem Section15MaintrCoreStep.actual_noFortyFour
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M}
    (step : M.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap))).1,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have shapes := step.refinement_shapes path acyclic allC noTwo top bottom orientation w seedGone noTop
  have inside := step.atoms_subset.trans Finset.inter_subset_left
  have single (C : Finset M.Atom) (equal : op.atoms = C) (refined : op.refinement = [C]) :
      ∀ output ∈ (data.toyCutMacroExecution wf (M.toyCutStateSelection S stateMap op.atoms)
        (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap))).1,
        ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
    have original := shapes (⟨S, ∅, ∅⟩, C) (by
      simp only [ToyMainAction.entries, refined, toyRefinementEntries, List.mem_cons,
        List.not_mem_nil, or_false])
    have transported := M.section15Trans_actual_free_shapes S stateMap path allC wf C (equal ▸ inside)
    simp only [equal, refined, List.dropLast_singleton, List.map_nil,
      MoleculeData.toyCutMacroExecution_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun four => M.section15MaintrCore_shapes_noFortyFour original (transported.2.2.2.2.mp four)
  cases op with
  | bookkeeping => cases step
  | upperSingle n => exact single {n} rfl rfl
  | upperPair n p => exact single {n,p} rfl rfl
  | upperSplitPair n p => cases step
  | lowerSingle n => exact single {n} rfl rfl
  | lowerGreedy greedy =>
      cases greedy with
      | pair r s => exact single {r,s} rfl rfl
      | triple r s t =>
          have paired := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅
            (.lowerGreedy (.triple r s t)) inside step.refinement_pairwise
          let selected := M.toyCutStateSelection S stateMap {r,s,t}
          let first := M.toyCutStateSelection S stateMap {r}
          have smaller : first ⊆ selected := by
            intro a member
            apply (M.mem_toyCutStateSelection S stateMap _ a).mpr
            have original := (M.mem_toyCutStateSelection S stateMap _ a).mp member
            simp only [Finset.mem_singleton] at original
            simp only [original, Finset.mem_insert, Finset.mem_singleton, true_or]
          have rInside : {r} ⊆ S := (by simp : ({r} : Finset M.Atom) ⊆ {r,s,t}).trans inside
          have card := data.section15MaintrCore_inner_free_atomCount wf selected first smaller
          rw [M.section15MaintrCore_selection_card S stateMap {r} rInside, Finset.card_singleton] at card
          have actualPair := paired
          simp only [ToyMainAction.atoms, ToyGreedyAction.atoms, Finset.insert_ne_empty,
            ite_false, ToyMainAction.refinement, ToyGreedyAction.refinement,
            List.dropLast_cons_cons, List.dropLast_singleton, List.map_cons, List.map_nil,
            MoleculeData.toyCutMacroExecution_singleton, ToyMainAction.entries, toyRefinementEntries,
            List.forall₂_cons] at actualPair
          cases step with
          | repair _ legal =>
              have sourcePair := (M.toy_greedyTriple_refinement_shape path acyclic allC noTwo legal).2
              have finalPair := actualPair.2.1.2.2.mpr
                (by simpa only [Finset.sdiff_singleton_eq_erase] using sourcePair)
              simp only [ToyMainAction.atoms, ToyGreedyAction.atoms, ToyMainAction.refinement,
                ToyGreedyAction.refinement, List.dropLast_cons_cons, List.dropLast_singleton,
                List.map_cons, List.map_nil, MoleculeData.toyCutMacroExecution_singleton,
                List.mem_cons, List.not_mem_nil, or_false]
              intro output member
              rcases member with rfl | rfl
              · intro four
                have two := card_eq_two_of_pieceIsFortyFour _ four
                simp only [Finset.card_univ, Identity.card] at two
                exact (by decide : (1 : ℕ) ≠ 2) (card.symm.trans two)
              · exact section15MaintrCore_shapes_noFortyFour (Or.inr (Or.inr finalPair))

end
end Boltzmann.Molecule.RawIncidence
