module

public import Boltzmann.Molecule.Cutting.Prop1218LowerNativeGeometry
public import Boltzmann.Molecule.Cutting.Prop1218LowerFinishGood
public import Boltzmann.Molecule.Cutting.Prop1218StageFourPhysicalWeakDegeneracy
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputNoTwo
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# Execute the lower algorithm on the actual physical free MD

The original UD direction derives convexity; properness and zero weak
degeneracies pass to the actual standalone free lower molecule. Its
prescribed physical output reader supplies D, and the lower producer is
called once on this exact native carrier. No native geometry or output
count is supplied as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The prescribed physical free MD has no weak degeneracies when the
original lower carrier has none. Its D is the actual output reader. -/
theorem p1218_lower_actual_free_noWeak
    (data : MoleculeData) (wf : data.WellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0) :
    let free := generalCutOutputData data wf U.lower true
    let freeD := p1218_actual_output_splittingData data wf U.lower true D
    free.incidence.definition1216WeakDegeneracyCount freeD Finset.univ = 0 := by
  classical
  intro free freeD
  let atoms := generalCutOutputAtomEquiv data wf U.lower true
  have bound := p1218_actual_free_convex_weak_count_le data wf U.lower
    (p1218_lower_parent_convex U whole noReverse) D U.lower
  change free.incidence.definition1216WeakDegeneracyCount freeD
    (Finset.univ.filter (fun a => (atoms a).val ∈ U.lower)) ≤ _ at bound
  have all : (Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ U.lower)) =
      Finset.univ := by
    ext a
    have selected : (atoms a).val ∈ U.lower := of_decide_eq_true (atoms a).property
    simp only [Finset.mem_filter, Finset.mem_univ, selected, and_self]
  rw [all, noWeak] at bound
  omega

/-- Stage 5's actual free lower output is completely cut by the original
algorithm with its actual physical D, trace, Four budget and good 33B.
The source UD properness and weak count generate all native prerequisites. -/
theorem p1218_lower_actual_free_finish
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ data.incidence.Parent a b)
    (proper : data.incidence.proposition1218StageThreeOvProper hbond U.state U.lower)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (noWeak : data.incidence.definition1216WeakDegeneracyCount D U.lower = 0) :
    let free := generalCutOutputData data wf U.lower true
    let native := (generalCutOutputData_wellFormed data wf U.lower true).linePathWellFormed.bondOrientation
    let freeD := p1218_actual_output_splittingData data wf U.lower true D
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      free.incidence.proposition1218LowerFinishTrace native Finset.univ T.steps ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThree sa.1 sa.2) ∧
      T.fourCount ≤ (free.incidence.p1218_fullLowerComponents Finset.univ Finset.univ).card ∧
      T.fourCount ≤ Nat.card {c : free.incidence.BondComponent Finset.univ //
        free.incidence.r106IsFullIn Finset.univ (free.incidence.componentOfClass Finset.univ c)} ∧
      (∀ sa ∈ T.steps, ∀ q ∈ sa.1, free.incidence.degreeIn sa.1 q = 3 ∨ free.incidence.degreeIn sa.1 q = 4) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → free.incidence.IsGoodPiece sa.1 sa.2 freeD) ∧
      T.thirtyThreeBCount ≤ T.goodCount freeD ∧ T.fortyFourCount = 0 := by
  intro free native freeD
  have wfFree := generalCutOutputData_wellFormed data wf U.lower true
  exact p1218_lower_finish_sameD wfFree.linePathWellFormed wfFree.parentAcyclic
    (generalCutOutputData_isRegular data wf U.lower regular true)
    (p1218_actual_output_noTwoOvSegments data wf noTwo U.lower true)
    wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts native
    (p1218_lower_actual_free_proper data wf hbond U whole noReverse proper) freeD
    (p1218_lower_actual_free_noWeak data wf U whole noReverse D noWeak)

end Boltzmann.Molecule.RawIncidence
