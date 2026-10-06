module

public import Boltzmann.Molecule.Cutting.Section15MaintrOptionOneSweep

/-!
# The genuine one-sided non-full sweep branch

Locked source: arXiv:2408.07818v3, Definition 12.1 and Proposition 12.2(1)--(2),
printed pages 127--128. The complete actual UP/DOWN executor has no four
output on a connected non-full input satisfying its original one-sided
fixed-end condition. Its outputs remain elementary, with no 33B or 44.

This is not the unrestricted non-full case of Proposition 15.1. In
particular absence of fours does not assert existence of a good output;
Proposition 12.2(4) has further hypotheses and a physical splitting proof.
The result does not discard the retained final remainder or identify
atom shapes with native component counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exact zero multiplicity of fours in the existing actual one-sided
sweep. Non-fullness is the original no-fixed-end predicate's negation. -/
theorem section15NonfullSweep_four_count (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty)
    (nonfull : ¬ data.incidence.IsFull)
    (direction : RawIncidence.Section15SweepDirection)
    (oneSided : match direction with
      | .up => data.incidence.NoCTopFixedEnd
      | .down => data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ) :
    RawIncidence.section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15ActualSweep wf allC direction).outputs = 0 := by
  cases direction with
  | up =>
      obtain ⟨steps, fin, run, done, paired⟩ := (data.section15SweepActions_spec wf .up).1
      have actual := data.toyCutUp_actual_outputs wf allC wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts noTwo oneSided run paired
      unfold RawIncidence.section15ActualOutputCount
      rw [data.section15ActualSweep_outputs wf allC .up, actual.2.1]
      obtain ⟨leOne, iffFull⟩ := data.incidence.toyUp_four_count wf.linePathWellFormed
        wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        connected nonempty oneSided run done
      have notOne := mt iffFull.mp nonfull
      omega
  | down =>
      obtain ⟨steps, fin, run, done, paired⟩ := (data.section15SweepActions_spec wf .down).1
      have actual := data.toyCutDown_actual_outputs wf allC wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts noTwo oneSided run paired
      unfold RawIncidence.section15ActualOutputCount
      rw [data.section15ActualSweep_outputs wf allC .down, actual.2.1]
      obtain ⟨leOne, iffFull⟩ := data.incidence.toyDown_four_count wf.linePathWellFormed
        wf.parentAcyclic allC wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
        connected nonempty oneSided run done
      have notOne := mt iffFull.mp nonfull
      omega

/-- Every actual emitted molecule has an allowed non-four elementary
shape. Both directions use their literal original-coordinate outputs. -/
theorem section15NonfullSweep_shapes (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty)
    (nonfull : ¬ data.incidence.IsFull)
    (direction : RawIncidence.Section15SweepDirection)
    (oneSided : match direction with
      | .up => data.incidence.NoCTopFixedEnd
      | .down => data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ) :
    ∀ output ∈ (data.section15ActualSweep wf allC direction).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have shapes : ∀ output ∈ (data.section15ActualSweep wf allC direction).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
    cases direction with
    | up => exact (data.section15ActualSweep_up_spec wf allC noTwo oneSided).1
    | down => exact (data.section15ActualSweep_down_spec wf allC noTwo oneSided).1
  have zero := data.section15NonfullSweep_four_count wf allC noTwo connected nonempty
    nonfull direction oneSided
  have empty := List.length_eq_zero_iff.mp zero
  intro output member
  obtain ⟨elementary, noB, no44⟩ := shapes output member
  refine ⟨elementary, ?_, noB, no44⟩
  intro four
  have bad : output ∈ (data.section15ActualSweep wf allC direction).outputs.filter
      (fun output => decide (output.incidence.PieceIsFour Finset.univ Finset.univ)) :=
    List.mem_filter.mpr ⟨member, decide_eq_true four⟩
  rw [empty] at bad
  exact List.not_mem_nil bad

end
end Boltzmann.Molecule.MoleculeData
