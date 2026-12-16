module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRemoteCapacity
public import Boltzmann.Molecule.Cutting.Prop1218StageFiveRegionCensus
public import Boltzmann.Molecule.Cutting.Prop1218StageFivePositivePair
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoContactBudget

/-!
# Aggregate actual pair bound for the original upper region

Real first contacts, top-port capacity and the exact regional census bound
the original good-component count by twice the actual 33A count plus four.
The positive branch and the linear branch both refer to the same given
upper Run. Contacts, capacity and numerical budgets are derived internally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The same contacts are bounded by the three actual counters on the Run. -/
theorem p1218_stageFive_region_weights_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (contacts : ∀ c : ↥(M.proposition1218StageTwoRemoteComponents S S A),
      M.proposition1218StageTwoRemoteContact S S A R c) :
    M.proposition1218StageTwoPairContactWeight R (fun c => (contacts c).cut) +
      M.proposition1218StageTwoExceptionContactWeight S A R (fun c => (contacts c).cut) ≤
      2 * (R.thirtyThreeACount + M.proposition1218StageTwoInternalPairCount A R +
        M.proposition1218StageTwoRegionTwoCount A R) := by
  have capacity := p1218_stageFive_region_contactWeight_le path acyclic regular top bottom
    noTwo hbond forest inside connected closed noTop terminal R start trace contacts
  have actions := (p1218_stageFive_regionTrace_actions path acyclic regular top bottom
    noTwo trace noTop).1
  have pairs := p1218_pairContactWeight_le_of_capacity A R (fun c => (contacts c).cut)
    (fun sa _ => capacity sa)
  have exceptions := p1218_exceptionContactWeight_le_of_capacity path regular S S A R
    (fun c => (contacts c).cut) actions (fun sa _ => capacity sa)
  omega

/-- The original good count is at most twice this same upper Run's actual
33A count plus four. No count or capacity certificate is an input. -/
theorem p1218_stageFive_region_linear_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    (M.proposition1218StageTwoGoodComponents S S A).card ≤ 2 * R.thirtyThreeACount + 4 := by
  obtain ⟨contacts, _, good⟩ := p1218_stageFive_region_remote_weights path acyclic regular
    top bottom noTwo hbond forest inside connected marks noTop terminal R start trace exhausted
  have weights := p1218_stageFive_region_weights_le path acyclic regular top bottom noTwo
    hbond forest inside connected closed noTop terminal R start trace contacts
  have regional := p1218_stageFive_region_twoPair_budget path acyclic regular top bottom noTwo
    hbond forest inside connected marks noTop terminal R start trace exhausted
  omega

/-- Both branches of the original paper pair bound hold on the same upper prefix. -/
theorem p1218_stageFive_region_paper_bound
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    max (1 : ℝ) ((((M.proposition1218StageTwoGoodComponents S S A).card : ℝ) - 2) / 2 - 2) ≤
      (R.thirtyThreeACount : ℝ) := by
  have linear := p1218_stageFive_region_linear_bound path acyclic regular top bottom noTwo
    hbond forest inside connected closed marks noTop terminal R start trace exhausted
  have positive := p1218_stageFive_region_positivePair path acyclic regular top bottom noTwo
    hbond (M.opt1_isForestIn_of_subset hbond inside forest) inside noTop terminal
    connected marks R start trace exhausted
  have linearReal : ((M.proposition1218StageTwoGoodComponents S S A).card : ℝ) ≤
      2 * (R.thirtyThreeACount : ℝ) + 4 := by exact_mod_cast linear
  have positiveReal : (1 : ℝ) ≤ (R.thirtyThreeACount : ℝ) := by exact_mod_cast positive
  exact max_le positiveReal (by linarith)

/-- The original good-component term in the potential estimate is paid
by the actual pair count of this same upper prefix. -/
theorem p1218_stageFive_region_goodCount_paid
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {S A : Finset M.Atom}
    (forest : M.IsForestIn hbond S) (inside : A ⊆ S)
    (connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y)
    (closed : ∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A)
    (marks : (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2)
    (noTop : M.NoCTopFixedEndIn S S) (terminal : ∀ a ∈ S, M.degreeIn S a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = S)
    (trace : M.proposition1218StageFiveRegionTrace S A S R.steps R.remaining)
    (exhausted : A ∩ R.remaining = ∅) :
    1 / 5 + ((M.proposition1218StageTwoGoodComponents S S A).card : ℝ) / 10 ≤
      (R.thirtyThreeACount : ℝ) := by
  have linear := p1218_stageFive_region_linear_bound path acyclic regular top bottom noTwo
    hbond forest inside connected closed marks noTop terminal R start trace exhausted
  have positive := p1218_stageFive_region_positivePair path acyclic regular top bottom noTwo
    hbond (M.opt1_isForestIn_of_subset hbond inside forest) inside noTop terminal
    connected marks R start trace exhausted
  have linearReal : ((M.proposition1218StageTwoGoodComponents S S A).card : ℝ) ≤
      2 * (R.thirtyThreeACount : ℝ) + 4 := by exact_mod_cast linear
  have positiveReal : (1 : ℝ) ≤ (R.thirtyThreeACount : ℝ) := by exact_mod_cast positive
  linarith

end Boltzmann.Molecule.RawIncidence
