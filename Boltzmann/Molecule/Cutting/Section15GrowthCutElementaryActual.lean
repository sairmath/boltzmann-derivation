module

public import Boltzmann.Molecule.Cutting.Section15GrowthCutElementary

/-!
# Complete output types for the Section 15 growth and initial phases

Locked source: arXiv:2408.07818v3, Proposition 15.1 case (1), page 186.
These statements concern the same actual replay as the exact survivor and
count theorems. Singleton three-types are transported through its actual
incidence maps, including all cuts after the activation partner was removed.
Fullness remains an explicit working-carrier hypothesis. Elementary shape
is not identified with physical goodness.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- The actual free output has the original current singleton three-type. -/
theorem section15GrowthCut_actual_free_three (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
    (A : Finset M.Atom) (inside : A ⊆ S) :
    (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.PieceIsThree
      Finset.univ Finset.univ ↔ M.PieceIsThree S A := by
  let map := M.toyCutStateFreeMap S stateMap path allC wf A inside
  have hR := M.toyRefinementPiece_isCMolecule allC S A
  have hN := map.isCMolecule hR
  have three := toyReline_pieceIsThree map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have three' := M.toyRefinementPiece_nested_three path allC
    (B := ∅) (C := A) inside (Finset.empty_subset A) (by simp)
  simp only [Finset.map_univ_equiv] at three
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at three'
  exact three.trans three'

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by subst T; rfl

/-- Positionwise three-type correspondence for the exact original replay. -/
theorem section15GrowthCut_output_three
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (live : ∀ entry ∈ (M.section15GrowthCutPhase m S added).1, entry.2.atoms ⊆ entry.1)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry =>
      output.incidence.PieceIsThree Finset.univ Finset.univ ↔
        M.PieceIsThree entry.1 entry.2.atoms)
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
      have localShape := M.section15GrowthCut_actual_free_three S stateMap path allC wf
        op.atoms (live _ List.mem_cons_self)
      have laterLive : ∀ entry ∈ (M.section15GrowthCutPhase m (S \ op.atoms) rest).1,
          entry.2.atoms ⊆ entry.1 :=
        fun entry member => live entry (List.mem_cons_of_mem _ member)
      let actual := M.toyCutStateSelection S stateMap op.atoms
      let inner := op.refinement.dropLast.map (M.toyCutStateSelection S stateMap)
      have later := ih (S \ op.atoms) laterLive
        (data.toyCutMacroExecution wf actual inner).2
        (data.toyCutMacroExecution_wellFormed wf actual inner).2
        (M.toyCutStateTransition S stateMap allC wf op.atoms)
      have head : List.Forall₂
          (fun output entry => output.incidence.PieceIsThree Finset.univ Finset.univ ↔
            M.PieceIsThree entry.1 entry.2.atoms)
          (data.toyCutMacroExecution wf actual inner).1 [(S, op)] := by
        simp only [inner, unsplit, List.dropLast_singleton, List.map_nil,
          MoleculeData.toyCutMacroExecution_nil]
        exact List.Forall₂.cons localShape List.Forall₂.nil
      change List.Forall₂ _
        (M.toyCutMainActions allC S data wf stateMap
          (op :: (M.section15GrowthCutPhase m (S \ op.atoms) rest).1.map Prod.snd)).outputs
        ((S, op) :: (M.section15GrowthCutPhase m (S \ op.atoms) rest).1)
      rw [toyCutMainActions, dite_eq_right nonempty]
      exact List.rel_append head later

/-- The named actual executor retains the same positionwise three-types. -/
theorem section15GrowthCut_actual_output_three
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (m : M.Atom) (S : Finset M.Atom) (added : List M.Atom)
    (live : ∀ entry ∈ (M.section15GrowthCutPhase m S added).1, entry.2.atoms ⊆ entry.1)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    List.Forall₂ (fun output entry => output.incidence.PieceIsThree Finset.univ Finset.univ ↔
      M.PieceIsThree entry.1 entry.2.atoms)
      (M.section15GrowthCutPhase_actual allC m S added data wf stateMap).outputs
      (M.section15GrowthCutPhase m S added).1 := by
  unfold section15GrowthCutPhase_actual
  rw [result_transport_outputs]
  exact M.section15GrowthCut_output_three path allC m S added live data wf stateMap

private theorem transfer_all {α β : Type*} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop} {outputs : List α} {entries : List β}
    (paired : List.Forall₂ R outputs entries) (transfer : ∀ a b, R a b → Q b → P a)
    (source : ∀ b ∈ entries, Q b) : ∀ a ∈ outputs, P a := by
  induction paired with
  | nil => simp
  | @cons a b as bs related tail ih =>
      intro output member
      rcases List.mem_cons.mp member with rfl | later
      · exact transfer _ b related (source b List.mem_cons_self)
      · exact ih (fun entry hentry => source entry (List.mem_cons_of_mem _ hentry)) output later

/-- All complete outputs of a later growth phase are actually {3} or
{33A}, with no excluded suffix after the activation pair. -/
theorem Section15OneBondGrowth.cutPhase_actual_three_or_thirtyThreeA
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {C B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation C added B)
    (w : M.Section15TransversalWitness B) {m : M.Atom} (outside : m ∉ B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    ∀ output ∈ (M.section15GrowthCutPhase_actual allC m (Finset.univ \ C) added
      data wf stateMap).outputs,
      output.incidence.PieceIsThree Finset.univ Finset.univ ∨
        output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ := by
  have valid := growth.cutPhase_valid_no_four path acyclic allC top bottom outside
    (Finset.disjoint_left.mpr (fun _ member old => (Finset.mem_sdiff.mp member).2 old))
    (Finset.sdiff_subset_sdiff_left _ (Finset.subset_univ _))
  have paired := M.section15GrowthCutPhase_actual_output_shapes path allC m (Finset.univ \ C) added
    (fun entry member => (valid entry member).2.1) data wf stateMap
  have triples := M.section15GrowthCut_actual_output_three path allC m (Finset.univ \ C) added
    (fun entry member => (valid entry member).2.1) data wf stateMap
  have source := growth.cutPhase_piece_shapes path acyclic allC full top bottom noTwo w outside
  have together := List.Forall₂.mp (fun _ _ h₁ h₂ => And.intro h₁ h₂) paired triples
  exact transfer_all together (fun _ _ related shape =>
    shape.imp related.2.mpr related.1.2.2.2.1.mpr) source

/-- The initial phase, including its first {4}, has only elementary
complete outputs. The same executor already has exact {4}/{33A} counts. -/
theorem Section15OneBondGrowth.initialCut_actual_elementary
    {orientation : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (noTwo : M.NoTwoOvSegments) {n m : M.Atom} {B : Finset M.Atom} {added : List M.Atom}
    (growth : M.Section15OneBondGrowth orientation {n} added B)
    (w : M.Section15TransversalWitness B) (active : m ∈ M.section15XZero orientation B)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap data.incidence) :
    ∀ output ∈ (M.section15GrowthCutPhase_actual allC m Finset.univ (n :: added)
      data wf stateMap).outputs, output.incidence.PieceIsElementary Finset.univ Finset.univ := by
  have paired := growth.initialCut_actual_output_shapes path acyclic allC full top bottom
    active data wf stateMap
  have outside := ((M.mem_section15XZero orientation B m).mp active).1
  have tailShapes := growth.cutPhase_piece_shapes path acyclic allC full top bottom noTwo w outside
  have source : ∀ entry ∈ (M.section15GrowthCutPhase m Finset.univ (n :: added)).1,
      M.PieceIsElementary entry.1 entry.2.atoms := by
    intro entry member
    rw [M.section15InitialCut_trace_eq path acyclic full top bottom] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact M.pieceIsElementary_of_pieceIsFour
        (M.section15InitialCut_first_four path acyclic allC full top bottom n)
    · exact (tailShapes entry later).elim M.pieceIsElementary_of_pieceIsThree
        M.pieceIsElementary_of_pieceIsThirtyThreeA
  exact transfer_all paired (fun _ _ related shape => related.1.mpr shape) source

end
end Boltzmann.Molecule.RawIncidence
