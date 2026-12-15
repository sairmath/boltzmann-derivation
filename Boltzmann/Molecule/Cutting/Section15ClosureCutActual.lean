module

public import Boltzmann.Molecule.Cutting.Section15ClosureCutRun

/-!
# Actual complete outputs of qualified closure cleanup

Locked source context: arXiv:2408.07818v3, Proposition 15.1 case (1),
page 186. The qualified two-sided order is replayed by the existing
original-state complete-molecule executor. Every literal output is a
two-molecule, and the exact final original carrier is preserved. The
global-lowest source-order identification and physical goodness are not
asserted by these statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
open Classical
variable {M : RawIncidence}

/-- Exact two-type transport for the actual selected free output. -/
theorem section15ClosureCut_actual_free_two (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
    (A : Finset M.Atom) (inside : A ⊆ S) :
    (data.toyCutOutput wf (M.toyCutStateSelection S stateMap A) true).incidence.PieceIsTwo
      Finset.univ Finset.univ ↔ M.PieceIsTwo S A := by
  let map := M.toyCutStateFreeMap S stateMap path allC wf A inside
  have hR := M.toyRefinementPiece_isCMolecule allC S A
  have hN := map.isCMolecule hR
  have two := toyReline_pieceIsTwo map.atoms map.ports map.edges hR hN
    map.portAtom map.portSide map.portEdge map.edgeForm Finset.univ Finset.univ
  have two' := M.toyRefinementPiece_nested_two path allC
    (B := ∅) (C := A) inside (Finset.empty_subset A) (by simp)
  simp only [Finset.map_univ_equiv] at two
  simp only [Finset.sdiff_empty, M.toyRefinementAtoms_eq_univ (Finset.Subset.refl A)] at two'
  exact two.trans two'

/-- Actual singleton replay of the qualified original-carrier run. -/
def Section15ClosureCutRun.actual {h : M.BondOrientationWellFormed}
    (allC : M.IsCMolecule) {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) : M.ToyCutMainResult (Finset.univ \ D) :=
  run.remaining_fold ▸ M.toyCutMainActions allC (Finset.univ \ C) data wf stateMap
    (order.map (ToyMainAction.upperSingle (M := M)))

private theorem result_transport_outputs {S T : Finset M.Atom}
    (h : S = T) (result : M.ToyCutMainResult S) :
    (h ▸ result).outputs = result.outputs := by subst T; rfl

/-- Every actual output is a two-molecule, and one is emitted for each
fresh original singleton. No shape or output count is a run premise. -/
theorem Section15ClosureCutRun.output_twos {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D)
    (base : A ⊆ C) (w : M.Section15TransversalWitness C)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    let outputs := (M.toyCutMainActions allC (Finset.univ \ C) data wf stateMap
      (order.map (ToyMainAction.upperSingle (M := M)))).outputs
    outputs.length = order.length ∧ ∀ output ∈ outputs,
      output.incidence.PieceIsTwo Finset.univ Finset.univ := by
  revert data
  induction run with
  | nil =>
      intro data wf stateMap
      dsimp only
      rw [List.map_nil, toyCutMainActions]
      simp
  | @cons C D n rest choice tail ih =>
      intro data wf stateMap
      have active := choice.active base
      have outside := ((M.mem_section15XZero h C n).mp active).1
      have inS : n ∈ Finset.univ \ C := by simp [outside]
      have source := M.section15ClosureCut_pieceIsTwo h path acyclic allC full top bottom w active
      have head := (M.section15ClosureCut_actual_free_two (Finset.univ \ C) stateMap path allC wf
        {n} (Finset.singleton_subset_iff.mpr inS)).mpr source.2
      have nextCarrier : (Finset.univ \ C) \ ({n} : Finset M.Atom) = Finset.univ \ insert n C := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.mem_insert]
        tauto
      have next := ih (base.trans (Finset.subset_insert n C))
        (w.insertActivated h top bottom active)
      rw [← nextCarrier] at next
      let selected := M.toyCutStateSelection (Finset.univ \ C) stateMap {n}
      have later := next (data.toyCutMacroExecution wf selected []).2
        (data.toyCutMacroExecution_wellFormed wf selected []).2
        (M.toyCutStateTransition (Finset.univ \ C) stateMap allC wf {n})
      dsimp only
      rw [List.map_cons, toyCutMainActions, dite_eq_right (by simp [ToyMainAction.atoms])]
      simp only [ToyMainAction.refinement, ToyMainAction.atoms, List.dropLast_singleton,
        List.map_nil, MoleculeData.toyCutMacroExecution_nil, List.singleton_append,
        List.length_cons]
      refine ⟨congrArg Nat.succ later.1, ?_⟩
      intro output member
      rcases List.mem_cons.mp member with rfl | member
      · exact head
      · exact later.2 output member

/-- The named exact-survivor replay has the same complete two-outputs. -/
theorem Section15ClosureCutRun.actual_twos {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D)
    (base : A ⊆ C) (w : M.Section15TransversalWitness C)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    (run.actual allC data wf stateMap).outputs.length = order.length ∧
      ∀ output ∈ (run.actual allC data wf stateMap).outputs,
        output.incidence.PieceIsTwo Finset.univ Finset.univ := by
  unfold actual
  rw [result_transport_outputs]
  exact run.output_twos path acyclic allC full top bottom base w data wf stateMap

/-- The actual two-count equals the exact number of newly removed atoms. -/
theorem Section15ClosureCutRun.actual_two_count {h : M.BondOrientationWellFormed}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A C D : Finset M.Atom} {order : List M.Atom}
    (run : M.Section15ClosureCutRun h A C order D)
    (base : A ⊆ C) (w : M.Section15TransversalWitness C)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece (Finset.univ \ C) (Finset.univ \ C)).ToyCutIncidenceMap
      data.incidence) :
    section15ActualOutputCount (fun N => N.PieceIsTwo Finset.univ Finset.univ)
      (run.actual allC data wf stateMap).outputs = D.card - C.card := by
  obtain ⟨length, shapes⟩ := run.actual_twos path acyclic allC full top bottom base w data wf stateMap
  have filterEq : ((run.actual allC data wf stateMap).outputs.filter
      (fun output => decide (output.incidence.PieceIsTwo Finset.univ Finset.univ))) =
      (run.actual allC data wf stateMap).outputs := by
    apply List.filter_eq_self.mpr
    intro output member
    simpa only [decide_eq_true_eq] using shapes output member
  change ((run.actual allC data wf stateMap).outputs.filter
    (fun output => decide (output.incidence.PieceIsTwo Finset.univ Finset.univ))).length = _
  rw [filterEq, length, run.card_eq base]
  omega

end
end Boltzmann.Molecule.RawIncidence
