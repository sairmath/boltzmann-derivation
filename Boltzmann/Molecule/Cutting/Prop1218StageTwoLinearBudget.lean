module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoContactBudget
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoEndpointBudget

/-!
# The linear pair budget on the original region cycle

The contact weights of the existing region prefix are bounded by its
actual pair count and its two regional correction counts. The proved
endpoint census says that those correction counts sum to one. Together
with the at most two good components meeting the region's old marks, this
gives the stronger bound lambda <= 2 * N33A + 4 on that same prefix.

The independent positive-pair theorem supplies the other branch of
equation (13.9), printed page 158. Its literal real-valued form is
max(1, (lambda - 2) / 2 - 2) <= N33A. Here lambda counts all old good
marked components, not only the remote components or their contact weights.
The integer formulation avoids division and truncated natural subtraction.

The original single-component suffix is kept. Its pair count is
nonnegative, so the paper bound also holds on the original full cycle's
literal step list, and on any existing Run with that list. No Run,
contact assignment, region choice, or trace is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Aggregate contact capacity and the proved regional endpoint budget
bound all old good components by the actual pair count of the same J.
Neither a capacity certificate nor a numerical budget is a caller input. -/
theorem p1218_cycleRemoteCharge_linear_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    (M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card ≤
      2 * data.preSingle.thirtyThreeACount + 4 := by
  have weights := p1218_cycleRemoteCharge_weights_le
    hpath hreg hbottom hnoTwo hbond forest hno data ready
  have regional := p1218_cycleRemoteCharge_twoPair_budget
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno data ready
  have good := data.goodBound
  omega

/-- The two branches of the literal paper bound (13.9), measured on the
unchanged actual prefix J. Division takes place in the reals. -/
theorem p1218_cycleRemoteCharge_paper_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    max (1 : ℝ)
      ((((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ)
        - 2) / 2 - 2) ≤ (data.preSingle.thirtyThreeACount : ℝ) := by
  have linear := p1218_cycleRemoteCharge_linear_bound
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno data ready
  have positive := p1218_cycleRemoteCharge_positivePair
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest data ready
  have linearReal :
      ((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ) ≤
        2 * (data.preSingle.thirtyThreeACount : ℝ) + 4 := by
    exact_mod_cast linear
  have positiveReal : (1 : ℝ) ≤ (data.preSingle.thirtyThreeACount : ℝ) := by
    exact_mod_cast positive
  exact max_le positiveReal (by linarith)

/-- An equivalent division-free integer form of the paper max bound.
The signed subtraction is performed after casting the good count. -/
theorem p1218_cycleRemoteCharge_integer_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    max (2 : ℤ)
      (((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℤ)
        - 6) ≤ 2 * (data.preSingle.thirtyThreeACount : ℤ) := by
  have linear := p1218_cycleRemoteCharge_linear_bound
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno data ready
  have positive := p1218_cycleRemoteCharge_positivePair
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest data ready
  have linearInt :
      ((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℤ) ≤
        2 * (data.preSingle.thirtyThreeACount : ℤ) + 4 := by
    exact_mod_cast linear
  have positiveInt : (1 : ℤ) ≤ (data.preSingle.thirtyThreeACount : ℤ) := by
    exact_mod_cast positive
  exact max_le (by omega) (by omega)

/-- The original cycle list is literally J followed by its unchanged D.
Its nonnegative suffix count preserves both branches of the paper bound. -/
theorem p1218_cycleRemoteCharge_steps_paper_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    max (1 : ℝ)
      ((((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ)
        - 2) / 2 - 2) ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
  have prefixBound := p1218_cycleRemoteCharge_paper_bound
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno data ready
  have counts :
      (steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) =
        data.preSingle.thirtyThreeACount + data.singles.thirtyThreeACount := by
    simpa only [List.countP_append, proposition1217Run.thirtyThreeACount] using congrArg
      (List.countP fun sa : Finset M.Atom × Finset M.Atom =>
        decide (M.PieceIsThirtyThreeA sa.1 sa.2)) data.pieces
  have larger : data.preSingle.thirtyThreeACount ≤
      steps.countP (fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) := by
    omega
  have largerReal : (data.preSingle.thirtyThreeACount : ℝ) ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
    exact_mod_cast larger
  exact prefixBound.trans largerReal

/-- The same complete-cycle statement for an already supplied original
Run. Only its existing step list is used; no execution is reconstructed. -/
theorem p1218_cycleRemoteCharge_fullCycle_paper_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} (R : M.proposition1217Run)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S R.steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    max (1 : ℝ)
      ((((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ)
        - 2) / 2 - 2) ≤ (R.thirtyThreeACount : ℝ) := by
  exact p1218_cycleRemoteCharge_steps_paper_bound
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno data ready

end Boltzmann.Molecule.RawIncidence
