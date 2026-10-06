module

public import Boltzmann.Molecule.Cutting.Prop133NativeMarkedDown
public import Boltzmann.Molecule.Cutting.Prop133NativeFixedGeometry
public import Boltzmann.Molecule.Cutting.Prop133NativeFixedPairReplay
public import Boltzmann.Molecule.Cutting.Prop133LowerConnected

/-!
# Actual original DOWN on a connection-free post-upper-cut component

The original source condition rules out a full current component. Local
connection-free degrees therefore supply a source mark. Materialize this
same component as an actual retained output, run original DOWN, and decode
the same tally once. Four is zero and two current marks force a 33A output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- Every actual component inside an original connection-free component
has a three-degree atom, as derived from Reduction 2's actual full-component
boundary and the local post-upper-cut degree classification. -/
theorem p133_connection_free_actual_component_mark
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (condition : M.proposition1217LowerComponentsCondition U)
    (c : M.BondComponent U.lower) (absent : c ∉ M.proposition133ConnectionComponents U)
    {a : M.Atom} (member : a ∈ M.componentOfClass U.lower c) :
    (M.proposition1218StageTwoLowerComponent U.lower U.lower a ∩
      M.proposition1218StageTwoDegreeThree U.lower U.lower).Nonempty := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.lower U.lower a
  have lower := M.componentOfClass_subset U.lower c member
  have connected := p133_lower_condition_full_connected path top bottom (hbond := hbond) condition
  have noFull := p1218_mainud_lower_fullComponents_empty path regular top bottom connected
    (Finset.Subset.refl U.lower)
  by_contra noMark
  have full : M.r106IsFullIn U.lower C := by
    intro b current
    have inOriginal := p133_actual_lower_component_subset_original c member U.lower current
    rcases p133_connection_free_lower_degrees path acyclic regular noTwo top bottom
      canonical c absent inOriginal with three | four
    · exact False.elim (noMark ⟨b, Finset.mem_inter.mpr ⟨current,
        (p1218_mem_stageTwoDegreeThree U.lower U.lower b).mpr
          ⟨p1218_lowerComponent_subset U.lower U.lower a current, three⟩⟩⟩)
    · exact four
  have impossible : C ∈ M.p1218_fullLowerComponents U.lower U.lower :=
    Finset.mem_filter.mpr ⟨(p1218_mem_lowerComponents U.lower U.lower C).mpr ⟨a, lower, rfl⟩, full⟩
  rw [noFull] at impossible
  exact Finset.notMem_empty _ impossible

/-- Construct native original DOWN on this actual component and decode
its same chronological tally with exact zero Four and exact 33A count.
Two source marks in the actual component force positive 33A output. -/
theorem p133_connection_free_actual_component_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    (condition : data.incidence.proposition1217LowerComponentsCondition U)
    (c : data.incidence.BondComponent U.lower)
    (absent : c ∉ data.incidence.proposition133ConnectionComponents U)
    {a : data.incidence.Atom} (member : a ∈ data.incidence.componentOfClass U.lower c) :
    let C := data.incidence.proposition1218StageTwoLowerComponent U.lower U.lower a
    let F := generalCutOutputData data wf Cᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Cᶜ false
    let decode := fun n : F.incidence.Atom => (atoms n).val
    ∃ (fin : DownState F.incidence) (t p : ℕ)
        (R : F.incidence.proposition1217Tally) (T : data.incidence.proposition1217Tally),
      F.incidence.DownCountedRun F.incidence.initialDownState fin t 0 p ∧ fin.remaining = ∅ ∧
      R.start = Finset.univ ∧ F.incidence.proposition133DownRecordedRun F.incidence.initialDownState R.steps fin ∧
      T.start = C ∧ T.steps = R.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      T.fourCount = 0 ∧ (T.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) = p ∧
      (2 ≤ (C ∩ data.incidence.proposition1218StageTwoDegreeThree U.lower U.lower).card → 1 ≤ p) ∧
      T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 := by
  classical
  intro C F atoms decode
  let M := data.incidence
  let wfF := generalCutOutputData_wellFormed data wf Cᶜ false
  have lower := M.componentOfClass_subset U.lower c member
  have degrees (b : M.Atom) (current : b ∈ C) : M.degreeIn C b = 3 ∨ M.degreeIn C b = 4 := by
    rw [p133_actual_component_degree wf.linePathWellFormed current]
    exact p133_connection_free_lower_degrees wf.linePathWellFormed wf.parentAcyclic regular noTwo
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts canonical c absent
      (p133_actual_lower_component_subset_original c member U.lower current)
  have marks : M.degreeThreeAtoms C = C ∩ M.proposition1218StageTwoDegreeThree U.lower U.lower := by
    ext b
    constructor
    · intro marked
      obtain ⟨current, three⟩ := Finset.mem_filter.mp marked
      rw [p133_actual_component_degree wf.linePathWellFormed current] at three
      exact Finset.mem_inter.mpr ⟨current,
        (p1218_mem_stageTwoDegreeThree U.lower U.lower b).mpr
          ⟨p1218_lowerComponent_subset U.lower U.lower a current, three⟩⟩
    · intro marked
      obtain ⟨current, three⟩ := Finset.mem_inter.mp marked
      refine Finset.mem_filter.mpr ⟨current, ?_⟩
      rw [p133_actual_component_degree wf.linePathWellFormed current]
      exact ((p1218_mem_stageTwoDegreeThree U.lower U.lower b).mp three).2
  have marked := p133_connection_free_actual_component_mark wf.linePathWellFormed wf.parentAcyclic
    regular noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts canonical condition c absent member
  have nativeCard : (F.incidence.degreeThreeAtoms Finset.univ).card =
      (C ∩ M.proposition1218StageTwoDegreeThree U.lower U.lower).card :=
    (p133_actual_fixed_degreeThree_card data wf regular C).trans (congrArg Finset.card marks)
  have nativeMarked : (F.incidence.degreeThreeAtoms Finset.univ).Nonempty :=
    Finset.card_pos.mp (nativeCard.symm ▸ Finset.card_pos.mpr marked)
  have nativeDegree (b : F.incidence.Atom) :
      F.incidence.degreeIn Finset.univ b = 3 ∨ F.incidence.degreeIn Finset.univ b = 4 := by
    have law := p1218_actual_fixed_degree_sdiff data wf regular C ∅ b (Finset.notMem_empty _)
    have same : F.incidence.degreeIn Finset.univ b = M.degreeIn C (atoms b).val := by
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
    rw [same]
    exact degrees _ (by simpa using (atoms b).property)
  have nativeConnected := p133_actual_fixed_ovConnected data wf regular C
    (p133_actual_component_postCut_connected wf.linePathWellFormed lower)
  have nativeNoBottom := p133_actual_fixed_noBottom data wf C
    (p133_actual_component_noBottom wf.linePathWellFormed
      (p133_noBottom_lower_after_upper_cut wf.linePathWellFormed canonical.1.2.2.2.2 canonical.2.2) a)
  obtain ⟨fin, t, p, R, run, empty, start, recorded, four, pairs, positive, noB, no44⟩ :=
    p133_native_marked_down_tally wfF.linePathWellFormed wfF.parentAcyclic
      (generalCutOutputData_isRegular data wf Cᶜ regular false)
      (p1218_actual_output_noTwoOvSegments data wf noTwo Cᶜ false)
      wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts nativeConnected nativeNoBottom nativeDegree nativeMarked
  obtain ⟨T, tStart, tSteps, tFour, tPairs, tNoB, tNo44⟩ :=
    p133_actual_fixed_tally_exact_pair_replay data wf regular C R start noB no44
  exact ⟨fin, t, p, R, T, run, empty, start, recorded, tStart, tSteps, tFour.trans four, tPairs.trans pairs,
    fun two => positive (nativeCard.symm ▸ two), tNoB, tNo44⟩

end Boltzmann.Molecule.RawIncidence
