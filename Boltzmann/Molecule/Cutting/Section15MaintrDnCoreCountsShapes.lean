module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreNoFortyFour
public import Boltzmann.Molecule.Cutting.Section15MaintrDnCoreCounts
public import Boltzmann.Molecule.Cutting.Section15TransProposition156

/-!
# Source-derived actual MAINTRDN core shape alternatives

Source: arXiv:2408.07818v3, dual Proposition 15.10, pages 184--185.
The source prefix derives seed and port invariants for the actual chosen
core. Its original complete outputs are two, three, thirty-three A or
thirty-three B, and its actual forty-four count is zero. These original
atom-shape alternatives do not by themselves assert physical goodness
or identify native atomless components.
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

private theorem cast_outputs {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by subst T; rfl

/-- Original-source hypotheses derive forty-four exclusion for every
literal complete output of the same actual MAINTRDN core. -/
theorem section15MaintrDnCore_actual_noFortyFour :
    ∀ output ∈ (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs,
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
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
  have source := section15MaintrDnCoreRun_actual_actions_noFortyFour wf.linePathWellFormed
    wf.parentAcyclic allC noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
    orientation w run seed noTop state.data state.wellFormed state.stateMap
  unfold section15MaintrDnCoreActual
  rw [cast_outputs]
  unfold section15MaintrDnCoreActualReplay
  rw [cast_outputs]
  exact source

/-- The same literal original output list contributes exactly zero 44s. -/
theorem section15MaintrDnCore_actual_fortyFour_count :
    section15ActualOutputCount (fun R => R.PieceIsFortyFour Finset.univ Finset.univ)
      (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs = 0 :=
  section15ActualOutputCount_zero _ _
    (data.section15MaintrDnCore_actual_noFortyFour wf allC orientation w full noTwo connected lower extraMarks)

/-- Exact shape alternatives on original complete outputs. In particular
the B alternative here is a shape, not a premise or conclusion of physical goodness. -/
theorem section15MaintrDnCore_actual_piece_shapes :
    ∀ output ∈ (data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs,
      output.incidence.PieceIsTwo Finset.univ Finset.univ ∨
      output.incidence.PieceIsThree Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ ∨
      output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  intro output member
  have source := data.section15MaintrDnCore_actual_elementary_four_count
    wf allC orientation w full noTwo connected lower extraMarks
  have noFour : ¬ output.incidence.PieceIsFour Finset.univ Finset.univ := by
    intro four
    have listed : output ∈
        ((data.section15MaintrDnCoreActual wf allC orientation w full noTwo connected lower extraMarks).outputs.filter
          (fun output => decide (output.incidence.PieceIsFour Finset.univ Finset.univ))) :=
      List.mem_filter.mpr ⟨member, decide_eq_true four⟩
    have empty := List.length_eq_zero_iff.mp source.2
    rw [empty] at listed
    exact List.not_mem_nil listed
  have noPairFour := data.section15MaintrDnCore_actual_noFortyFour
    wf allC orientation w full noTwo connected lower extraMarks output member
  rcases source.1 output member with two | three | four | pair | pairFour
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact False.elim (noFour four)
  · by_cases kindA : output.incidence.PieceIsThirtyThreeA Finset.univ Finset.univ
    · exact Or.inr (Or.inr (Or.inl kindA))
    · exact Or.inr (Or.inr (Or.inr ⟨pair, kindA⟩))
  · exact False.elim (noPairFour pairFour)

end
end Boltzmann.Molecule.MoleculeData
