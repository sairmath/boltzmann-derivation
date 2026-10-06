module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodness
public import Boltzmann.Molecule.Cutting.Section15MaintrDnStepShapes
public import Boltzmann.Molecule.Cutting.ToyCutMainActionGoodness
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders
public import Boltzmann.Molecule.Cutting.ToyCutStateLayers
public import Boltzmann.Molecule.Cutting.ToyCutStateReaders

/-!
# Actual original-coordinate MAINTRDN local B-output goodness

Source: arXiv:2408.07818v3, dual Proposition 15.10(2), pages 184--185.
Only the core control is reversed. Original-data macros, original layer
and port identities, the original weak profile and its single common
support are used throughout. Cross pairs are excluded as actual A outputs;
all remaining thirty-three refinements lie in the unmarked original base.
Initial reader identities remain explicit here; the later source wrapper
constructs them from the actual original preprocessing/componentwise prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem nonupper_pair_base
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

private theorem paired_good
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
    ∀ output ∈ outputs, output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
      output.1.incidence.ToyGoodThirtyThreeB d epsilon (output.2 '' support)
        Finset.univ Finset.univ := by
  induction paired with
  | nil => simp
  | @cons output entry outputs entries relation tail ih =>
      obtain ⟨shape, laterShapes⟩ := List.forall₂_cons.mp shapes
      intro found member isB
      rcases List.mem_cons.mp member with rfl | member
      · have good := relation.mpr (original entry List.mem_cons_self (shape.mp isB.1))
        rcases good with goodA | goodB
        · exact False.elim (isB.2 goodA.1)
        · exact goodB
      · exact ih laterShapes (fun entry member => original entry (List.mem_cons_of_mem _ member))
          found member isB

/-- A local core action's actual B outputs satisfy Definition 9.4 on
the literal composed-reader image of the original weak cell. Upper pairs
are excluded by their proved actual A shape, not by assumed goodness. -/
theorem section15MaintrDnCoreStep_actual_weak_goodThirtyThreeB
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M.toyReverse}
    (step : M.toyReverse.Section15MaintrUpCoreStep (M.toyReverse_bondOrientation orientation) A S op T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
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
    ∀ output ∈ (data.toyCutMacroExecutionReaders wf (M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms)
      ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader).1,
      output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThreeB d epsilon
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
    ((M.section15UnreverseAction op).refinement.dropLast.map (M.toyCutStateSelection S stateMap)) M d reader)
  dsimp only at forgotten
  by_cases upper : ∃ n p, op = .upperPair n p
  · obtain ⟨n, p, rfl⟩ := upper
    intro output member shape
    have actual := List.mem_map_of_mem (f := Sigma.fst) member
    rw [forgotten] at actual
    simp only [section15UnreverseAction, ToyMainAction.atoms, ToyMainAction.refinement, List.dropLast_singleton,
      List.map_nil, MoleculeData.toyCutMacroExecution_nil, List.mem_cons,
      List.not_mem_nil, or_false] at actual
    have isA := section15MaintrDnCoreStep_upperPair_actual_thirtyThreeA path acyclic allC noTwo top bottom
      orientation w step seedGone noTop data wf stateMap
    exact False.elim (shape.2 (actual.symm ▸ isA))
  · have paired := M.toyCutMainAction_goodThirtyThree S stateMap path allC wf layers d reader
      hReader hLayer epsilon (M.section15WeakCell orientation d epsilon profile) ∅ ∅ (M.section15UnreverseAction op)
      inside disjoint
    have shapes := M.toyCutMainAction_shapes S stateMap path allC wf ∅ ∅ (M.section15UnreverseAction op)
      inside disjoint
    rw [ite_eq_right nonempty] at paired shapes
    rw [← forgotten] at shapes
    have shapePairs := List.forall₂_map_left_iff.mp shapes
    apply paired_good paired (shapePairs.imp (fun _ _ h => h.2.2))
    intro entry member shape
    exact section15MaintrWeak_goodThirtyThree path acyclic allC top bottom orientation
      layers d epsilon profile shape
      ((nonupper_pair_base step (fun n p equal => upper ⟨n,p,equal⟩) member shape).trans unmarked)

end
end Boltzmann.Molecule.RawIncidence

