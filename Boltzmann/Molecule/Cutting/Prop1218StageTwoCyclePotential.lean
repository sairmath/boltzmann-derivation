module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoMarkedBudget

/-!
# The actual cycle potential comparison

The potential uses actual ordinary lower components and the current
restricted degree-three ov-component quotient. Equations (13.10) and
(13.11) cancel the surviving-boundary count and give the first inequality
of (13.12). The frozen pair estimate on the same original J supplies the
last inequality. The literal original J++D list gives the full-cycle
bound without constructing another Run or identifying unrelated endpoints.

The restricted carrier convention and its unresolved correspondence with
Definition 8.4 remain unchanged. This is a local original-cycle estimate,
not a completed quantitative Stage 2 or final obligation theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual current-state component potential in (13.12). Both counts
use the specified lower carrier and the whole surviving state. -/
noncomputable def proposition1218StageTwoPotential (M : RawIncidence)
    (S L : Finset M.Atom) : ℝ :=
  ((M.proposition1218StageTwoLowerComponents S L).card : ℝ) / 5 +
    (M.proposition1218OvComponentNumber S
      (M.proposition1218StageTwoDegreeThree S L) : ℝ) / 10

/-- The middle numerical comparison of the paper chain, with no
truncated natural subtraction or additional count certificate. -/
theorem p1218_potential_paper_middle (x : ℝ) :
    1 / 5 + x / 10 ≤ max (1 : ℝ) ((x - 2) / 2 - 2) := by
  by_cases small : x ≤ 8
  · exact (show 1 / 5 + x / 10 ≤ 1 by linarith).trans (le_max_left _ _)
  · exact (show 1 / 5 + x / 10 ≤ (x - 2) / 2 - 2 by linarith).trans
      (le_max_right _ _)

/-- The complete (13.12) chain uses source-produced ordinary and marked
component bounds, followed by the already proved same-J pair count. -/
theorem p1218_cycleRemoteCharge_potential_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoPotential S (U.lower ∩ S) -
        M.proposition1218StageTwoPotential T (U.lower ∩ T) ≤
      1 / 5 + ((M.proposition1218StageTwoGoodComponents S
        (U.lower ∩ S) data.region).card : ℝ) / 10 ∧
    1 / 5 + ((M.proposition1218StageTwoGoodComponents S
        (U.lower ∩ S) data.region).card : ℝ) / 10 ≤
      max (1 : ℝ) ((((M.proposition1218StageTwoGoodComponents S
        (U.lower ∩ S) data.region).card : ℝ) - 2) / 2 - 2) ∧
    max (1 : ℝ) ((((M.proposition1218StageTwoGoodComponents S
        (U.lower ∩ S) data.region).card : ℝ) - 2) / 2 - 2) ≤
      (data.preSingle.thirtyThreeACount : ℝ) := by
  have components := p1218_cycleRemoteCharge_component_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have marked := p1218_cycleRemoteCharge_marked_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have balance := components.naturalBalance
  have combined :
      2 * (M.proposition1218StageTwoLowerComponents S (U.lower ∩ S)).card +
        M.proposition1218OvComponentNumber S
          (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)) ≤
      2 * (M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card +
        M.proposition1218OvComponentNumber T
          (M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)) +
        (M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card + 2 := by
    omega
  have combinedReal :
      2 * ((M.proposition1218StageTwoLowerComponents S (U.lower ∩ S)).card : ℝ) +
        (M.proposition1218OvComponentNumber S
          (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)) : ℝ) ≤
      2 * ((M.proposition1218StageTwoLowerComponents T (U.lower ∩ T)).card : ℝ) +
        (M.proposition1218OvComponentNumber T
          (M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)) : ℝ) +
        ((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℝ) + 2 := by
    exact_mod_cast combined
  refine ⟨?_, p1218_potential_paper_middle _,
    p1218_cycleRemoteCharge_paper_bound hpath hacyclic hreg htop hbottom hnoTwo
      hbond forest hno data ready⟩
  unfold proposition1218StageTwoPotential
  linarith

/-- The same potential drop is bounded by actual pair pieces in the
literal original complete cycle, whose suffix count is nonnegative. -/
theorem p1218_cycleRemoteCharge_potential_steps_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218StageTwoPotential S (U.lower ∩ S) -
        M.proposition1218StageTwoPotential T (U.lower ∩ T) ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
  have bound := p1218_cycleRemoteCharge_potential_bound hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have counts :
      (steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) =
        data.preSingle.thirtyThreeACount + data.singles.thirtyThreeACount := by
    simpa only [List.countP_append, proposition1217Run.thirtyThreeACount] using congrArg
      (List.countP fun sa : Finset M.Atom × Finset M.Atom =>
        decide (M.PieceIsThirtyThreeA sa.1 sa.2)) data.pieces
  have larger : data.preSingle.thirtyThreeACount ≤
      steps.countP (fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) := by omega
  have largerReal : (data.preSingle.thirtyThreeACount : ℝ) ≤
      ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ) := by
    exact_mod_cast larger
  exact (bound.1.trans (bound.2.1.trans bound.2.2)).trans largerReal

/-- Source-produced marked-component and potential estimates for one
located original cycle. The ordinary component budget remains separate. -/
structure proposition1218StageTwoCyclePotentialBudget (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) : Prop where
  markedNatural : M.proposition1218OvComponentNumber S
      (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)) ≤
    M.proposition1218OvComponentNumber T
      (M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)) +
    (M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card +
      2 * M.proposition1218StageTwoCycleMu data
  markedInteger : (M.proposition1218OvComponentNumber S
      (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)) : ℤ) -
    (M.proposition1218OvComponentNumber T
      (M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)) : ℤ) ≤
    ((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℤ) +
      2 * (M.proposition1218StageTwoCycleMu data : ℤ)
  potentialEstimate : M.proposition1218StageTwoPotential S (U.lower ∩ S) -
      M.proposition1218StageTwoPotential T (U.lower ∩ T) ≤
    1 / 5 + ((M.proposition1218StageTwoGoodComponents S
      (U.lower ∩ S) data.region).card : ℝ) / 10
  potentialPrefix : M.proposition1218StageTwoPotential S (U.lower ∩ S) -
      M.proposition1218StageTwoPotential T (U.lower ∩ T) ≤
    (data.preSingle.thirtyThreeACount : ℝ)
  potentialCycle : M.proposition1218StageTwoPotential S (U.lower ∩ S) -
      M.proposition1218StageTwoPotential T (U.lower ∩ T) ≤
    ((steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) : ℝ)

end Boltzmann.Molecule.RawIncidence
