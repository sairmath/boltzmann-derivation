module

public import Boltzmann.Molecule.Cutting.Section15FinalGrowthCasesSource
public import Boltzmann.Molecule.Cutting.Section15GrowthExecutionComplete
public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmetic

/-!
# The long-chain branch produces a genuine complete growth execution

Source: arXiv:2408.07818v3, page186, Proposition15.1 case(1).
An actual nonempty chain derives initial activation, constructs the chosen
plan and replays it on the original complete molecule. The output list is
the existing actual executor, not a supplied list with chosen counts.

The full ORIGINAL working carrier and NoTwo remain explicit. Cleanup uses
the proved upper-lowest/lower-highest existential order. The final scalar
margin counts actual {33A} and {4} SHAPES; it is not a good/bad or native
classification theorem, and does not prove physical goodness or subcase bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Exact shapes, exhaustion and the original scalar margin for the same
actual complete growth output. This is an output proposition, never an
assumption replacing the execution or its profile proof. -/
def Section15FinalGrowthLongOutput (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom}
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A) (d length : ℕ) : Prop :=
  ∃ (m : data.incidence.Atom) (active : m ∈ data.incidence.section15XZero h A)
    (plan : data.incidence.Section15GrowthExecutionPlan h A),
    let actual := data.section15GrowthExecution wf allC full noTwo plan growth w active
    Section15GrowthOutputProfile actual.outputs
      ((data.incidence.section15X h A).card - 1 + plan.twoCount)
      (added.length - 1 + plan.threeCount) 1 length ∧
    actual.remainder.incidence.atomCount = 0 ∧
    section15FinalD d ≤ section15ActualOutputCount
      (fun M => M.PieceIsThirtyThreeA Finset.univ Finset.univ) actual.outputs ∧
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (section15ActualOutputCount
        (fun M => M.PieceIsThirtyThreeA Finset.univ Finset.univ) actual.outputs : ℝ) -
      (d : ℝ) * (section15ActualOutputCount
        (fun M => M.PieceIsFour Finset.univ Finset.univ) actual.outputs : ℝ)

/-- The initial activation and every output count are proved from the
actual recorded chain; no supplied phase sequence or count certificate. -/
theorem section15FinalGrowth_long_actual (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    {h : data.incidence.BondOrientationWellFormed}
    {n : data.incidence.Atom} {A : Finset data.incidence.Atom}
    {added : List data.incidence.Atom}
    {steps : List (Finset data.incidence.Atom × Finset data.incidence.Atom × List data.incidence.Atom)}
    (growth : data.incidence.Section15OneBondGrowth h {n} added A)
    (w : data.incidence.Section15TransversalWitness A)
    (chain : data.incidence.Section15ClosureGrowth h A steps Finset.univ)
    (d : ℕ) (dimension : 2 ≤ d) (long : section15FinalD d ≤ steps.length) :
    data.Section15FinalGrowthLongOutput wf allC full noTwo growth w d steps.length := by
  have positive : 0 < steps.length := by
    have base := section15FinalD_base_le d dimension
    omega
  have activeSet : data.incidence.section15XZero h A ≠ ∅ := by
    cases chain with
    | nil => simp at positive
    | cons activation _ _ => exact activation
  obtain ⟨m, active, plan, profile, empty⟩ :=
    data.section15GrowthExecution_exists_from_chain wf allC full noTwo growth w activeSet chain
  refine ⟨m, active, plan, profile, empty, ?_, ?_⟩
  · rw [profile.2.2.2.1]
    exact long
  · rw [profile.2.2.2.1, profile.2.2.1]
    simp only [Nat.cast_one, mul_one]
    have threshold := section15Final_growth d dimension
    have length : (section15FinalD d : ℝ) ≤ steps.length := by exact_mod_cast long
    exact threshold.trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_left length (by positivity [initialLinkUpsilon_pos d])) _)

end
end Boltzmann.Molecule.MoleculeData
