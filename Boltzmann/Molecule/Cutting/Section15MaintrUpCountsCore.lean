module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesActual
public import Boltzmann.Molecule.Cutting.Section15TransProposition156

/-!
# Actual MAINTRUP core counts from the literal source prefix

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(4)
and Proposition 15.10. No top-fixed or degree conclusion is supplied as an
input: the original componentwise selected union and preprocessing prove
the initial upper invariant and removal of the original upper seed.
The count concerns the actual source executor and original NoTwo is
transported to its outputs. Physical Y1 and physical goodness remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- Every atom removed before the core is an actual base or upper-seed
atom, proved from the executed componentwise choices and original cleanup. -/
theorem section15MaintrCore_initial_removed :
    Finset.univ \
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ⊆
      A ∪ data.incidence.section15XPlusZero orientation A := by
  let M := data.incidence
  have selected := (data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks).selectedUnion_subset
    (base := A) (fun C member =>
      (M.section15MaintrComponent_subset member).trans Finset.inter_subset_left)
  intro n removed
  have absent := (Finset.mem_sdiff.mp removed).2
  rw [data.section15MaintrComponentStage_remaining, M.section15MaintrPreprocess_remaining] at absent
  by_cases base : n ∈ A
  · exact Finset.mem_union_left _ base
  · apply Finset.mem_union_right
    by_contra seed
    apply absent
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro member
      rcases Finset.mem_union.mp member with member | member
      · exact seed member
      · exact base (M.section15MaintrPreprocessZ0_subset orientation A member)
    · exact fun member => base (selected member)

/-- Preprocessing really removed the original upper seed, and later
componentwise choices do not restore atoms. -/
theorem section15MaintrCore_initial_seedGone :
    Disjoint
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining
      (data.incidence.section15XPlusZero orientation A) := by
  apply Finset.disjoint_left.mpr
  intro n survivor seed
  have before := (data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks).remaining_subset survivor
  change n ∈ (data.incidence.section15MaintrPreprocess orientation A).2 at before
  rw [data.incidence.section15MaintrPreprocess_remaining] at before
  exact (Finset.mem_sdiff.mp before).2 (Finset.mem_union_left _ seed)

include w full in
/-- The initial core upper no-top condition is a consequence of the
original full source and its actual prefix, not an endpoint-shaped premise. -/
theorem section15MaintrCore_initial_upper_noTop :
    data.incidence.NoCTopFixedEndIn
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining
      ((data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩
        data.incidence.section15XPlus orientation A) :=
  data.incidence.section15MaintrCore_initial_noTop wf.linePathWellFormed wf.parentAcyclic allC
    full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (data.section15MaintrCore_initial_removed wf allC orientation noTwo extraMarks)

private theorem source_cast {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs ∧ (equal ▸ result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- Every actual core output is elementary in the original incidence
sense, and the core contributes exactly zero four-shaped outputs. -/
theorem section15MaintrUpCore_actual_elementary_four_count
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (∀ output ∈ (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs = 0 := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  let run := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1
  have source := run.actual_elementary_noFour wf.linePathWellFormed wf.parentAcyclic allC noTwo
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (data.section15MaintrCore_initial_seedGone wf allC orientation noTwo extraMarks)
    (data.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo extraMarks)
    state.data state.wellFormed state.stateMap
  unfold section15MaintrUpCoreActual
  rw [(source_cast _ _).1]
  exact ⟨fun output member => (source output member).1,
    section15ActualOutputCount_zero _ _ (fun output member => (source output member).2)⟩

/-- Actual NoTwo transport for the whole core starts from the constructed
componentwise saved source, not a newly assumed output certificate. -/
theorem section15MaintrUpCore_actual_noTwo
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    (∀ output ∈ (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).outputs,
      output.incidence.NoTwoOvSegments) ∧
    (data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks).remainder.incidence.NoTwoOvSegments := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  have source := (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1.actual_noTwo
    allC state.data state.wellFormed state.stateMap state.noTwo
  unfold section15MaintrUpCoreActual
  rw [(source_cast _ _).1, (source_cast _ _).2]
  exact source

end
end Boltzmann.Molecule.MoleculeData
