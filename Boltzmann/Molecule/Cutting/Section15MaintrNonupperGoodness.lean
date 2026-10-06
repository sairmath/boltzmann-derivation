module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessActual
public import Boltzmann.Molecule.Cutting.Section15MaintrDnWeakGoodnessActual

/-!
# Full A-or-B goodness on unchanged nonupper core leaves

Source: arXiv:2408.07818v3, Definition 15.9 and Proposition 15.10(2).
The weak-cell argument already gives both A and B goodness for every
thirty-three refinement of a nonupper core action. This bridge retains
the literal original-coordinate macro readers, including the inner fixed
leaf of a greedy triple. Only the control action is reversed for MAINTRDN.
It does not repair upper pairs or assume a global gain inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem nonupper_entry_base
    {A U S T : Finset M.Atom} {op : ToyMainAction M}
    (step : M.Section15MaintrCoreStep A U S op T)
    (notUpper : ∀ n p, op ≠ .upperPair n p)
    {entry : UpState M × Finset M.Atom}
    (member : entry ∈ op.entries ⟨S, ∅, ∅⟩)
    (shape : M.PieceIsThirtyThree entry.1.remaining entry.2) : entry.2 ⊆ S ∩ A := by
  obtain ⟨B, _, _, cut⟩ := M.toyRefinementEntries_position
    (⟨S, ∅, ∅⟩ : UpState M) op.refinement op.refinement_subset
    step.refinement_pairwise entry member
  have inside : entry.2 ⊆ op.atoms := cut.trans Finset.sdiff_subset
  cases step with
  | @upperSingle n _ _ _ =>
      have small := Finset.card_le_card inside
      have two := M.card_eq_two_of_pieceIsThirtyThree shape
      simp only [ToyMainAction.atoms, Finset.card_singleton] at small
      omega
  | @upperPair n p _ _ _ _ _ => exact False.elim (notUpper n p rfl)
  | repair _ legal => exact inside.trans legal.atoms_subset
  | @finalSingle n _ _ _ _ =>
      have small := Finset.card_le_card inside
      have two := M.card_eq_two_of_pieceIsThirtyThree shape
      simp only [ToyMainAction.atoms, Finset.card_singleton] at small
      omega

private theorem nonupper_dn_entry_base
    {A U S T : Finset M.Atom} {op : ToyMainAction M.toyReverse}
    (step : M.toyReverse.Section15MaintrCoreStep A U S op T)
    (notUpper : ∀ n p, op ≠ .upperPair n p)
    {entry : UpState M × Finset M.Atom}
    (member : entry ∈ (M.section15UnreverseAction op).entries ⟨S, ∅, ∅⟩)
    (shape : M.PieceIsThirtyThree entry.1.remaining entry.2) : entry.2 ⊆ S ∩ A := by
  obtain ⟨B, _, _, cut⟩ := M.toyRefinementEntries_position
    (⟨S, ∅, ∅⟩ : UpState M) (M.section15UnreverseAction op).refinement
    (M.section15UnreverseAction op).refinement_subset
    (by rw [M.section15UnreverseAction_refinement]; exact step.refinement_pairwise) entry member
  have inside : entry.2 ⊆ op.atoms := by
    rw [← M.section15UnreverseAction_atoms op]
    exact cut.trans Finset.sdiff_subset
  cases step with
  | @upperSingle n _ _ _ =>
      have small := Finset.card_le_card inside
      have two := M.card_eq_two_of_pieceIsThirtyThree shape
      simp only [ToyMainAction.atoms, Finset.card_singleton] at small
      omega
  | @upperPair n p _ _ _ _ _ => exact False.elim (notUpper n p rfl)
  | repair _ legal => exact inside.trans legal.atoms_subset
  | @finalSingle n _ _ _ _ =>
      have small := Finset.card_le_card inside
      have two := M.card_eq_two_of_pieceIsThirtyThree shape
      simp only [ToyMainAction.atoms, Finset.card_singleton] at small
      omega

private theorem paired_full_good
    {d : ℕ} {epsilon : ℝ} {layers : LayerData M}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {outputs : List (ToyCutReadOutput M d)} {entries : List (UpState M × Finset M.Atom)}
    (paired : List.Forall₂ (fun output entry =>
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ ↔
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2) outputs entries)
    (shapes : List.Forall₂ (fun (output : ToyCutReadOutput M d) entry =>
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ ↔
        M.PieceIsThirtyThree entry.1.remaining entry.2) outputs entries)
    (original : ∀ entry ∈ entries, M.PieceIsThirtyThree entry.1.remaining entry.2 →
      M.ToyGoodThirtyThree layers d epsilon support entry.1.remaining entry.2) :
    ∀ output ∈ outputs, output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
        (output.2 '' support) Finset.univ Finset.univ := by
  induction paired with
  | nil => simp
  | @cons output entry outputs entries relation tail ih =>
      obtain ⟨shape, laterShapes⟩ := List.forall₂_cons.mp shapes
      intro found member isThirtyThree
      rcases List.mem_cons.mp member with rfl | member
      · exact relation.mpr (original entry List.mem_cons_self (shape.mp isThirtyThree))
      · exact ih laterShapes (fun entry member => original entry (List.mem_cons_of_mem _ member))
          found member isThirtyThree

/-- Every actual thirty-three output of a nonupper original core action
is good A or good B on the same original weak cell, using that output's
literal reader. No goodness assumption is supplied for any emitted leaf. -/
theorem Section15MaintrCoreStep.actual_weak_goodThirtyThree_of_not_upperPair
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A U S T : Finset M.Atom}
    {op : ToyMainAction M} (step : M.Section15MaintrCoreStep A U S op T)
    (notUpper : ∀ n p, op ≠ .upperPair n p)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (layers : LayerData M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool)
    (unmarked : S ∩ A ⊆ A \ M.section15WeakMarks orientation profile) :
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf (M.toyCutStateSelection S stateMap op.atoms)
      (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' M.section15WeakCell orientation d epsilon profile) Finset.univ Finset.univ := by
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap op.atoms)
    (op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  have paired := M.toyCutMainAction_goodThirtyThree S stateMap path allC wf layers d reader
    hReader hLayer epsilon (M.section15WeakCell orientation d epsilon profile) ∅ ∅ op
    (step.atoms_subset.trans Finset.inter_subset_left) step.refinement_pairwise
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ op
    (step.atoms_subset.trans Finset.inter_subset_left) step.refinement_pairwise
  rw [ite_eq_right step.atoms_nonempty.ne_empty] at paired shapes
  rw [← forgotten] at shapes
  have shapePairs := List.forall₂_map_left_iff.mp shapes
  apply paired_full_good paired (shapePairs.imp (fun _ _ h => h.2.2))
  intro entry member shape
  exact section15MaintrWeak_goodThirtyThree path acyclic allC top bottom orientation
    layers d epsilon profile shape
    ((nonupper_entry_base step notUpper member shape).trans unmarked)

/-- The dual control uses the same original molecule, original port/time
reader and original weak profile. All nonupper actual thirty-three outputs
are good A or B without reversing any physical trajectory. -/
theorem section15MaintrDnCoreStep_actual_weak_goodThirtyThree_of_not_upperPair
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A U S T : Finset M.Atom}
    {op : ToyMainAction M.toyReverse} (step : M.toyReverse.Section15MaintrCoreStep A U S op T)
    (notUpper : ∀ n p, op ≠ .upperPair n p)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (layers : LayerData M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool)
    (unmarked : S ∩ A ⊆ A \ M.section15WeakMarks orientation profile) :
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf
      (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap))
      M d reader).1,
      output.1.incidence.PieceIsThirtyThree Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThree output.1.layers d epsilon
          (output.2 '' M.section15WeakCell orientation d epsilon profile) Finset.univ Finset.univ := by
  have inside : (M.section15UnreverseAction op).atoms ⊆ S := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_subset.trans Finset.inter_subset_left
  have disjoint : (M.section15UnreverseAction op).refinement.Pairwise Disjoint := by
    rw [M.section15UnreverseAction_refinement]
    exact step.refinement_pairwise
  have nonempty : (M.section15UnreverseAction op).atoms ≠ ∅ := by
    rw [M.section15UnreverseAction_atoms]
    exact step.atoms_nonempty.ne_empty
  have forgotten := congrArg Prod.fst (data.toyCutMacroExecutionReaders_forget wf
    (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
    ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap))
    M d reader)
  dsimp only at forgotten
  have paired := M.toyCutMainAction_goodThirtyThree S stateMap path allC wf layers d reader
    hReader hLayer epsilon (M.section15WeakCell orientation d epsilon profile) ∅ ∅
    (M.section15UnreverseAction op) inside disjoint
  have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅
    (M.section15UnreverseAction op) inside disjoint
  rw [ite_eq_right nonempty] at paired shapes
  rw [← forgotten] at shapes
  have shapePairs := List.forall₂_map_left_iff.mp shapes
  apply paired_full_good paired (shapePairs.imp (fun _ _ h => h.2.2))
  intro entry member shape
  exact section15MaintrWeak_goodThirtyThree path acyclic allC top bottom orientation
    layers d epsilon profile shape
    ((nonupper_dn_entry_base step notUpper member shape).trans unmarked)

end
end Boltzmann.Molecule.RawIncidence
