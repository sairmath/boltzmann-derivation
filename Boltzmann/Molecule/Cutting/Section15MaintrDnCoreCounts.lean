module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreShapes

/-!
# Actual MAINTRDN core elementary outputs and zero-four count

Source: arXiv:2408.07818v3, dual Definition 15.9 Option 2(3)--(4) and
Proposition 15.10, pages 184--185. All initial invariants and readers come
from the actual original prefix. The same selected central replay emits
the actual original complete molecules tested below. These statements
concern atom shapes, not native empty-edge components or physical goodness.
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
  (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (lower : (data.incidence.section15XMinus orientation A).Nonempty)
  (extraMarks : Finset data.incidence.Atom)

private theorem cast_fields {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs ∧ (equal ▸ result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- Every real original core output is elementary; the core adds no
four-shaped output. Initial seed and boundary conditions are derived. -/
theorem section15MaintrDnCore_actual_elementary_four_count :
    (∀ output ∈ (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ) ∧
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs = 0 := by
  let M := data.incidence
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  let steps := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).1
  let fin := (M.toyReverse.section15MaintrCoreExecution A (M.section15XMinus orientation A) state.remaining).2
  have run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation)
      A state.remaining steps fin := by
    change M.toyReverse.Section15MaintrCoreRun A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) _ _ _
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse.section15MaintrCoreExecution_spec A (M.section15XMinus orientation A) state.remaining).1
  have seed : Disjoint state.remaining
      (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15Reverse_XPlusZero orientation A]
    exact data.section15MaintrDnCore_initial_seedGone wf allC orientation noTwo extraMarks
  have noTop : M.toyReverse.NoCTopFixedEndIn state.remaining
      (state.remaining ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) := by
    rw [M.section15MaintrDn_reverse_XPlus orientation A]
    exact (M.toyReverse_noCTopFixedEndIn allC _ _).mpr
      (data.section15MaintrDnCore_initial_lower_noBottom wf allC orientation noTwo extraMarks w full)
  have source := section15MaintrDnCoreRun_actual_elementary_noFour wf.linePathWellFormed
    wf.parentAcyclic allC noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    orientation w run seed noTop state.data state.wellFormed state.stateMap
  unfold section15MaintrDnCoreActualReplay at source
  rw [(cast_fields _ _).1] at source
  unfold section15MaintrDnCoreActual
  rw [(cast_fields _ _).1]
  unfold section15MaintrDnCoreActualReplay
  rw [(cast_fields _ _).1]
  refine ⟨fun output member => (source output member).1, ?_⟩
  unfold section15ActualOutputCount
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro output member
  simpa only [decide_eq_true_eq] using (source output member).2

/-- NoTwo is inherited by every literal core output and its saved outer
remainder from the actual componentwise source, not assumed on the outputs. -/
theorem section15MaintrDnCore_actual_noTwo :
    (∀ output ∈ (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs,
      output.incidence.NoTwoOvSegments) ∧
    (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).remainder.incidence.NoTwoOvSegments := by
  let state := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState
  have source := data.incidence.section15MaintrDnCoreActualReplay_noTwo allC
    (data.incidence.toyReverse.section15MaintrCoreExecution_spec A
      (data.incidence.section15XMinus orientation A) state.remaining).1
    state.data state.wellFormed state.stateMap state.noTwo
  unfold section15MaintrDnCoreActual
  rw [(cast_fields _ _).1, (cast_fields _ _).2]
  exact source

end
end Boltzmann.Molecule.MoleculeData
