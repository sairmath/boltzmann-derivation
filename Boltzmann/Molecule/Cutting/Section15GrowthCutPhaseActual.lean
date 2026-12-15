module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutPhase

/-!
# Actual complete outputs of the ordered Section 15 growth phase

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
The positionwise correspondence below uses the actual complete output list
of the existing macro executor. Consequently the no-{4} theorem counts
real emitted molecules, not source pieces or a same-cardinality surrogate.
The distinguished atom's forced {33A} pair is not yet proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by
  subst T
  rfl

/-- Exact output-by-output source shape equivalence for the deterministic
unsplit growth replay. The sole trace premise is that each cut is live. -/
theorem section15GrowthCutPhase_output_shapes
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (live : ∀ entry ∈ (M.section15GrowthCutPhase m S added).1,
      entry.2.atoms ⊆ entry.1)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1 entry.2.atoms)
      (M.toyCutMainActions allC S data wf stateMap
        ((M.section15GrowthCutPhase m S added).1.map Prod.snd)).outputs
      (M.section15GrowthCutPhase m S added).1 := by
  induction added generalizing S data with
  | nil =>
      simp only [section15GrowthCutPhase]
      rw [List.map_nil, toyCutMainActions]
      exact List.Forall₂.nil
  | cons n rest ih =>
      let op := M.section15GrowthCutAction m n S
      have nonempty : op.atoms ≠ ∅ := by
        dsimp [op, section15GrowthCutAction]
        split <;> simp [ToyMainAction.atoms]
      have unsplit : op.refinement = [op.atoms] := by
        dsimp [op, section15GrowthCutAction]
        split <;> rfl
      have localShape := M.section15Trans_actual_free_shapes S stateMap path allC wf
        op.atoms (live _ List.mem_cons_self)
      have laterLive : ∀ entry ∈ (M.section15GrowthCutPhase m (S \ op.atoms) rest).1,
          entry.2.atoms ⊆ entry.1 := by
        intro entry member
        exact live entry (List.mem_cons_of_mem _ member)
      let actual := M.toyCutStateSelection S stateMap op.atoms
      let inner := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have later := ih (S \ op.atoms) laterLive
        (data.toyCutMacroExecution wf actual inner).2
        (data.toyCutMacroExecution_wellFormed wf actual inner).2
        (M.toyCutStateTransition S stateMap allC wf op.atoms)
      have head : List.Forall₂
          (fun output entry => M.Section15TransOutputShapes output entry.1 entry.2.atoms)
          (data.toyCutMacroExecution wf actual inner).1 [(S, op)] := by
        simp only [inner, unsplit, List.dropLast_singleton, List.map_nil,
          MoleculeData.toyCutMacroExecution_nil]
        exact List.Forall₂.cons localShape List.Forall₂.nil
      change List.Forall₂ (fun output entry =>
        M.Section15TransOutputShapes output entry.1 entry.2.atoms)
        (M.toyCutMainActions allC S data wf stateMap
          (op :: (M.section15GrowthCutPhase m (S \ op.atoms) rest).1.map Prod.snd)).outputs
        ((S, op) :: (M.section15GrowthCutPhase m (S \ op.atoms) rest).1)
      rw [toyCutMainActions, dite_eq_right nonempty]
      exact List.rel_append head later

/-- The named actual replay, with its exact final-state transport, has the
same positionwise correspondence. No output list is replaced. -/
theorem section15GrowthCutPhase_actual_output_shapes
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (live : ∀ entry ∈ (M.section15GrowthCutPhase m S added).1,
      entry.2.atoms ⊆ entry.1)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      M.Section15TransOutputShapes output entry.1 entry.2.atoms)
      (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).outputs
      (M.section15GrowthCutPhase m S added).1 := by
  unfold section15GrowthCutPhase_actual
  rw [result_transport_outputs]
  exact M.section15GrowthCutPhase_output_shapes path allC m S added live data wf stateMap

/-- A recorded later growth phase creates exactly one actual output per
listed new atom, and zero actual {4} outputs. Both properties are proved
for the same literal replay and its genuine current-state correspondence. -/
theorem Section15OneBondGrowth.cutPhase_actual_no_four
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {C B S : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    {m : M.Atom} (outside : m ∉ B) (removed : Disjoint S C)
    (live : B \ C ⊆ S)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).outputs.length =
        added.length ∧
      section15ActualOutputCount
        (fun N => N.PieceIsFour Finset.univ Finset.univ)
        (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).outputs = 0 := by
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside removed live
  have paired := M.section15GrowthCutPhase_actual_output_shapes path allC m S added
    (fun entry member => (valid entry member).2.1) data wf stateMap
  refine ⟨paired.length_eq.trans (M.section15GrowthCutPhase_length m S added), ?_⟩
  have count := section15ActualOutputCount_eq_of_forall₂
    (fun N => N.PieceIsFour Finset.univ Finset.univ)
    (fun entry : Finset M.Atom × ToyMainAction M => M.PieceIsFour entry.1 entry.2.atoms)
    (paired.imp (fun _ _ h => h.2.1))
  rw [count]
  have empty : ((M.section15GrowthCutPhase m S added).1.filter
      (fun entry => M.PieceIsFour entry.1 entry.2.atoms)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro entry member
    simpa only [decide_eq_true_eq] using (valid entry member).2.2.2
  rw [empty]
  rfl

end
end Boltzmann.Molecule.RawIncidence
