module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourSecondFreeConnected
public import Boltzmann.Molecule.Cutting.Prop1218SelectPartStandaloneTally

/-!
# Four bounds on the same actual standalone SELECT execution

The source SELECT family supplies restricted connectivity. Its actual
standalone output is therefore ov-connected, so the existing native DOWN
theorem bounds the supplied execution's Four counter by one. A positive
counter forces this actual output to be full and hence forces degree four
at every original atom of the selected part. The tally producer retains
the same execution and its exact counter throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Bound the Four counter of any supplied actual standalone SELECT
execution. Positive count forces original degree four throughout its part. -/
theorem p1218_selectPart_standalone_four_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n)
    {A : Finset data.incidence.Atom} (part : A ∈ family) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let st0 : DownState G.incidence := ⟨Finset.univ, ∅, ∅⟩
    ∀ {fin : DownState G.incidence} {t f p : ℕ},
      G.incidence.DownCountedRun st0 fin t f p →
        f ≤ 1 ∧ (0 < f → ∀ a ∈ A, data.incidence.degreeIn U.state a = 4) := by
  classical
  intro F wfF atomsF T G st0 fin t f p run
  let M := data.incidence
  let wfG := generalCutOutputData_wellFormed F wfF T true
  let atomsG := generalCutOutputAtomEquiv F wfF T true
  have partState : A ⊆ U.state := by
    obtain ⟨_, _, _, _, _, _, _, _, contained, _⟩ := output
    have unionLower : family.biUnion id ⊆ U.lower :=
      contained.trans (p1218_componentHull_subset U.state U.lower
        (M.proposition1218StageTwoZ U.state U.lower Y ∪ Y))
    intro a member
    exact proposition1217_lower_subset_state U
      (unionLower (Finset.mem_biUnion.mpr ⟨A, part, member⟩))
  have connected : G.incidence.IsOvConnected Finset.univ := by
    obtain ⟨_, _, _, _, _, parts, _⟩ := output
    exact p1218_stageFour_second_free_ovConnected
      data wf regular U.state A partState (parts.1 A part).2.2
  have regularF : F.incidence.IsRegular :=
    generalCutOutputData_isRegular data wf U.stateᶜ regular false
  have regularG : G.incidence.IsRegular := generalCutOutputData_isRegular F wfF T regularF true
  obtain ⟨_, _, _, _, _, _, _, _, allStates, _⟩ :=
    p1218_selectPart_standalone_countedRun data wf regular noTwo canonical output part
  obtain ⟨inv, mono⟩ := allStates st0 Relation.ReflTransGen.refl
  refine ⟨G.incidence.downCountFour_le_one wfG.linePathWellFormed wfG.parentAcyclic
    regularG wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts connected run inv mono, ?_⟩
  intro positive a member
  have full : G.incidence.IsFull := G.incidence.downIsFull_of_countFour_pos
    wfG.linePathWellFormed wfG.parentAcyclic regularG wfG.atomsHaveTwoTopPorts
    wfG.atomsHaveTwoBottomPorts connected run inv mono positive
  obtain ⟨atoms, _, decode, _, _, _, _, _, _⟩ :=
    p1218_stageFour_second_free_port_correspondence data wf regular U.state A partState
  let b := atoms.symm ⟨a, member⟩
  have decoded : (atomsF (atomsG b).val).val = a :=
    (decode b).symm.trans (congrArg Subtype.val (atoms.apply_symm_apply ⟨a, member⟩))
  have degree : G.incidence.degreeIn Finset.univ b = M.degreeIn U.state a :=
    (p1218_stageFour_second_free_degree data wf regular U.state A partState b).trans
      (congrArg (M.degreeIn U.state) decoded)
  have nativeFour : G.incidence.degreeIn Finset.univ b = 4 := by
    rw [G.incidence.degreeIn_univ_eq_degree wfG.linePathWellFormed wfG.parentAcyclic]
    exact (G.incidence.forall_degree_eq_four_iff_isFull wfG.linePathWellFormed
      wfG.parentAcyclic wfG.atomsHaveTwoTopPorts wfG.atomsHaveTwoBottomPorts).mpr full b
  exact degree.symm.trans nativeFour

/-- Produce the actual complete standalone tally and retain its native
execution, exact Four counter, sharp unit bound, and original full-part
consequence. No execution or tally is an input. -/
theorem p1218_selectPart_standalone_tally_four_bound
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n)
    {A : Finset data.incidence.Atom} (part : A ∈ family) :
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let T := Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := generalCutOutputData F wfF T true
    let st0 : DownState G.incidence := ⟨Finset.univ, ∅, ∅⟩
    ∃ (fin : DownState G.incidence) (t f p : ℕ) (tally : G.incidence.proposition1217Tally),
      G.incidence.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      tally.start = Finset.univ ∧ tally.fourCount = f ∧
      tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
      f ≤ 1 ∧ (0 < f → ∀ a ∈ A, data.incidence.degreeIn U.state a = 4) := by
  classical
  intro F wfF atomsF T G st0
  obtain ⟨fin, t, f, p, tally, run, finished, start, four, no33B, no44⟩ :=
    p1218_selectPart_standalone_tally data wf regular noTwo canonical output part
  have bound := p1218_selectPart_standalone_four_bound
    data wf regular noTwo canonical output part run
  exact ⟨fin, t, f, p, tally, run, finished, start, four, no33B, no44, bound⟩

end Boltzmann.Molecule.RawIncidence
