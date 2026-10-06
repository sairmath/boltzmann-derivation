module

public import Boltzmann.Molecule.Cutting.Section15ActualSweep
public import Boltzmann.Molecule.Section15Transversal

/-!
# Original-carrier macro sweeps and MAINTR Option 1

Locked source: arXiv:2408.07818v3, Definition 15.9, Option 1, page 184.
Each nonempty original selection is cut as free on the actual current remainder;
the free branch is swept by the existing UP or DOWN algorithm. Execution
then resumes on the saved outer fixed branch with its proved original-state
map. Empty selections do nothing. The final side is swept directly on the
saved outer remainder, without an extra free cut. Atomless inner
remainders are retained separately, not erased.

Both MAINTRUP and MAINTRDN Option 1 have actual constructed executions
and exact empty final atom carriers. This is not Proposition 15.10: no
elementary-shape, good-output or quantitative conclusion is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual swept outputs, retained atomless inner residuals, and the saved
outer state. The final state map uses the literal original surviving set. -/
structure Section15MacroSweepResult (M : RawIncidence) (S : Finset M.Atom) where
  outputs : List MoleculeData
  sweepRemainders : List MoleculeData
  remainder : MoleculeData
  outputsWellFormed : ∀ output ∈ outputs, output.WellFormed
  sweepRemaindersWellFormed : ∀ output ∈ sweepRemainders, output.WellFormed
  sweepRemaindersAtomless : ∀ output ∈ sweepRemainders, output.incidence.atomCount = 0
  remainderWellFormed : remainder.WellFormed
  stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap remainder.incidence

/-- The skip test is exactly emptiness of the actual current selection,
not just emptiness of the requested original set. -/
theorem section15MacroSelection_empty_iff (M : RawIncidence) (S A : Finset M.Atom)
    {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.toyCutStateSelection S stateMap A = ∅ ↔ S ∩ A = ∅ := by
  constructor
  · intro empty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨inS, inA⟩ := Finset.mem_inter.mp member
    let b := stateMap.atoms ((M.toyFreeAtomEquiv S).symm ⟨a, inS⟩)
    have selected : b ∈ M.toyCutStateSelection S stateMap A := by
      apply (M.mem_toyCutStateSelection S stateMap A b).mpr
      simpa [b] using inA
    rw [empty] at selected
    exact Finset.notMem_empty _ selected
  · intro empty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b selected
    have inA := (M.mem_toyCutStateSelection S stateMap A b).mp selected
    have inS := (M.toyFreeAtomEquiv S (stateMap.atoms.symm b)).2
    have bad := Finset.mem_inter.mpr ⟨inS, inA⟩
    rw [empty] at bad
    exact Finset.notMem_empty _ bad

/-- Execute the displayed ordered original macro sets, using the existing
complete-molecule cut and sweep constructions at every branch. -/
def section15MacroSweeps (M : RawIncidence) (allC : M.IsCMolecule)
    (S : Finset M.Atom) (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (macros : List (Finset M.Atom × Section15SweepDirection)) :
    M.Section15MacroSweepResult (macros.foldl (fun T op => T \ op.1) S) :=
  match macros with
  | [] => ⟨[], [], data, by simp, by simp, by simp, wf, stateMap⟩
  | (A, direction) :: rest =>
    if empty : S ∩ A = ∅ then by
      have unchanged : S \ A = S := by
        ext a
        simp only [Finset.mem_sdiff]
        constructor
        · exact And.left
        · intro member
          refine ⟨member, fun selected => ?_⟩
          have bad := Finset.mem_inter.mpr ⟨member, selected⟩
          rw [empty] at bad
          exact Finset.notMem_empty _ bad
      simpa only [List.foldl_cons, unchanged] using
        M.section15MacroSweeps allC S data wf stateMap rest
    else
      let selection := M.toyCutStateSelection S stateMap A
      let dataC := stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
      let free := data.toyCutOutput wf selection true
      let freeWF := data.toyCutOutput_wellFormed wf selection true
      let freeC := data.toyCutOutput_isCMolecule wf selection true dataC
      let sweep := free.section15ActualSweep freeWF freeC direction
      let outer := data.toyCutOutput wf selection false
      let outerWF := data.toyCutOutput_wellFormed wf selection false
      let nextMap := M.toyCutStateTransition S stateMap allC wf A
      let later := M.section15MacroSweeps allC (S \ A) outer outerWF nextMap rest
      { outputs := sweep.outputs ++ later.outputs
        sweepRemainders := sweep.remainder :: later.sweepRemainders
        remainder := later.remainder
        outputsWellFormed := by
          intro output member
          rcases List.mem_append.mp member with member | member
          · exact sweep.outputsWellFormed output member
          · exact later.outputsWellFormed output member
        sweepRemaindersWellFormed := by
          intro output member
          rcases List.mem_cons.mp member with rfl | member
          · exact sweep.remainderWellFormed
          · exact later.sweepRemaindersWellFormed output member
        sweepRemaindersAtomless := by
          intro output member
          rcases List.mem_cons.mp member with rfl | member
          · exact free.section15ActualSweep_atomCount freeWF freeC direction
          · exact later.sweepRemaindersAtomless output member
        remainderWellFormed := later.remainderWellFormed
        stateMap := later.stateMap }
termination_by macros.length

/-- The empty local incidence prototypes have no atoms, ports or incident
edges. This is not an isomorphism of complete atomless molecules: their
empty edges, lines and links are neither compared nor discarded. -/
def section15EmptyPrototypeMap (M N : RawIncidence) :
    (M.toyRefinementPiece ∅ ∅).ToyCutIncidenceMap (N.toyRefinementPiece ∅ ∅) := by
  have atomEmpty (R : RawIncidence) (a : (R.toyRefinementPiece ∅ ∅).Atom) : False :=
    Finset.notMem_empty _ (R.toyFreeAtomEquiv ∅ a).2
  have portEmpty (R : RawIncidence) (p : (R.toyRefinementPiece ∅ ∅).Port) : False := by
    have bad := (R.mem_toyFreePiecePorts ∅ _).mp (R.toyFreePortEquiv ∅ p).2
    exact Finset.notMem_empty _ bad
  have edgeEmpty (R : RawIncidence) (e : (R.toyRefinementPiece ∅ ∅).Edge) : False := by
    obtain ⟨p, bad, _⟩ := (R.mem_toyFreePieceEdges ∅ _).mp (R.toyFreeEdgeEquiv ∅ e).2
    exact Finset.notMem_empty _ bad
  exact
    { atoms :=
        { toFun := fun a => (atomEmpty M a).elim
          invFun := fun a => (atomEmpty N a).elim
          left_inv := fun a => (atomEmpty M a).elim
          right_inv := fun a => (atomEmpty N a).elim }
      ports :=
        { toFun := fun p => (portEmpty M p).elim
          invFun := fun p => (portEmpty N p).elim
          left_inv := fun p => (portEmpty M p).elim
          right_inv := fun p => (portEmpty N p).elim }
      edges := ⟨fun e => (edgeEmpty M e).elim, fun e _ _ => (edgeEmpty M e).elim⟩
      atomKind := fun a => (atomEmpty M a).elim
      portAtom := fun p => (portEmpty M p).elim
      portSide := fun p => (portEmpty M p).elim
      portEdge := fun p => (portEmpty M p).elim
      edgeForm := fun e => (edgeEmpty M e).elim }

/-- Apply the final UP or DOWN directly to the actual saved remainder.
Every previous inner residual is retained; the final sweep's actual
residual becomes the final remainder, including all its atomless data. -/
def Section15MacroSweepResult.finish {M : RawIncidence} {S : Finset M.Atom}
    (result : M.Section15MacroSweepResult S) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) : M.Section15MacroSweepResult ∅ :=
  let dataC := result.stateMap.isCMolecule (M.toyRefinementPiece_isCMolecule allC S S)
  let sweep := result.remainder.section15ActualSweep result.remainderWellFormed dataC direction
  { outputs := result.outputs ++ sweep.outputs
    sweepRemainders := result.sweepRemainders
    remainder := sweep.remainder
    outputsWellFormed := by
      intro output member
      rcases List.mem_append.mp member with member | member
      · exact result.outputsWellFormed output member
      · exact sweep.outputsWellFormed output member
    sweepRemaindersWellFormed := result.sweepRemaindersWellFormed
    sweepRemaindersAtomless := result.sweepRemaindersAtomless
    remainderWellFormed := sweep.remainderWellFormed
    stateMap := (M.section15EmptyPrototypeMap result.remainder.incidence).trans sweep.stateMap }

theorem Section15MacroSweepResult.remainder_atomCount {M : RawIncidence}
    {S : Finset M.Atom} (result : M.Section15MacroSweepResult S) :
    result.remainder.incidence.atomCount = S.card := by
  have count := Fintype.card_congr result.stateMap.atoms
  simpa only [Identity.card, toyFreePiece] using count.symm

/-- The two free-cut macros of Definition 15.9, Option 1. The opposite
side is not a third macro: it is swept directly on the saved remainder. -/
def section15MaintrOptionOneMacros {M : RawIncidence} {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (direction : Section15SweepDirection) :
    List (Finset M.Atom × Section15SweepDirection) :=
  match direction with
  | .up => [(A, .up), (w.plus, .up)]
  | .down => [(A, .down), (w.minus, .down)]

/-- The actual two-macro prefix leaves exactly the opposite original
side, which is the carrier of the subsequent direct sweep. -/
theorem section15MaintrOptionOneMacros_remaining {M : RawIncidence} {A : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (direction : Section15SweepDirection) :
    (section15MaintrOptionOneMacros w direction).foldl
      (fun T op => T \ op.1) Finset.univ =
        (match direction with | .up => w.minus | .down => w.plus) := by
  ext a
  have cover := Finset.ext_iff.mp w.cover a
  have disjoint : ¬(a ∈ w.plus ∧ a ∈ w.minus) := fun h =>
    (Finset.disjoint_left.mp w.disjoint) h.1 h.2
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at cover
  cases direction <;>
    simp only [section15MaintrOptionOneMacros, List.foldl_cons, List.foldl_nil,
      Finset.mem_sdiff, Finset.mem_univ, true_and] <;> tauto

/-- After the single final free upper macro, precisely the surviving
original lower atoms remain for the direct DOWN sweep. -/
theorem section15TransDnFinalMacro_remaining {M : RawIncidence} {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A) (centralEmpty : A ∩ S = ∅) :
    S \ w.plus = S ∩ w.minus := by
  ext a
  have cover := Finset.ext_iff.mp w.cover a
  have disjoint : ¬(a ∈ w.plus ∧ a ∈ w.minus) := fun h =>
    (Finset.disjoint_left.mp w.disjoint) h.1 h.2
  have central := Finset.ext_iff.mp centralEmpty a
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at cover
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false] at central
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- The actual constructed Option 1 operation sequence, not an assumed
output collection or same-cardinality surrogate for its atoms. -/
noncomputable def section15MaintrOptionOneExecution (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A)
    (direction : RawIncidence.Section15SweepDirection) :
    data.incidence.Section15MacroSweepResult ∅ := by
  let first :=
    data.incidence.section15MacroSweeps allC Finset.univ data wf
      data.incidence.toyCutInitialStateMap
      (RawIncidence.section15MaintrOptionOneMacros w direction)
  let opposite : data.incidence.Section15MacroSweepResult
      (match direction with | .up => w.minus | .down => w.plus) :=
    RawIncidence.section15MaintrOptionOneMacros_remaining w direction ▸ first
  exact opposite.finish allC (match direction with | .up => .down | .down => .up)

theorem section15MaintrOptionOneExecution_atomCount (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A)
    (direction : RawIncidence.Section15SweepDirection) :
    (data.section15MaintrOptionOneExecution wf allC w direction).remainder.incidence.atomCount = 0 :=
  (data.section15MaintrOptionOneExecution wf allC w direction).remainder_atomCount

end Boltzmann.Molecule.MoleculeData
