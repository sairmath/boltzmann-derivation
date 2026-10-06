module

public import Boltzmann.Molecule.Cutting.Prop1218SelectFamilyStandaloneOriginalRun
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectCleanupRun
public import Boltzmann.Molecule.Cutting.Prop1218StageThreeSelectLoss

/-!
# Cleanup and loss for the same actual SELECT-family replay

Pass the once-produced original replay of the actual standalone family
to the existing retaining upper cleanup. Its concatenated Run keeps the
same native Four counters. The original good-connection loss estimate
applies to its exact SELECT remainder, and cleanup preserves those good
connections through the final UD partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open MoleculeData.GeneralCutComponents

/-- The actual SELECT-family executions, their original replay, retaining
upper cleanup and final connection-loss bound are produced together. -/
theorem p1218_selectFamily_standalone_cleanup_loss
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed}
    {U : data.incidence.proposition1217UD}
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    {Y : Finset data.incidence.Atom} {family : Finset (Finset data.incidence.Atom)} {n : ℕ}
    (output : data.incidence.proposition1218StageThreeSelectOutput U Y family n) :
    let M := data.incidence
    let F := generalCutOutputData data wf U.stateᶜ false
    let wfF := generalCutOutputData_wellFormed data wf U.stateᶜ false
    let atomsF := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let selected := fun A : Finset M.Atom =>
      Finset.univ.filter (fun a : F.incidence.Atom => (atomsF a).val ∈ A)
    let G := fun A => generalCutOutputData F wfF (selected A) true
    let decode := fun (A : Finset M.Atom) (a : (G A).incidence.Atom) =>
      (atomsF ((generalCutOutputAtomEquiv F wfF (selected A) true) a).val).val
    ∃ (cuts : List M.Atom) (Q K R : M.proposition1217Run)
      (f : Finset M.Atom → ℕ) (parts : Finset M.Atom → M.proposition1217Run),
      let V := U.afterFreeCut (family.biUnion id)
      let W := V.afterFreeCut cuts.toFinset
      ((M.Section15MaintrDegreeTwoRun V.upper V.state cuts W.state ∧ cuts.Nodup ∧
        W.lower = V.lower ∧ W.upper = V.upper \ cuts.toFinset ∧
        M.NoCTopFixedEndIn W.state W.upper ∧
        (∀ a ∈ W.lower, ∀ b ∈ W.upper, ¬ M.Parent a b) ∧
        (∀ a ∈ W.upper, M.degreeIn W.state a ≠ 2) ∧
        K.start = V.state ∧ K.remaining = W.state ∧
        K.steps = M.proposition1218DegreeTwoSteps V.state cuts ∧
        (∀ sa ∈ K.steps, M.PieceIsTwo sa.1 sa.2) ∧ K.fourCount = 0 ∧
        (∀ (e : M.Edge) (q : M.Atom), q ∈ V.lower → q ∈ M.segmentAtoms e →
          (M.SegmentIntact W.state e ↔ M.SegmentIntact V.state e))) ∧
      Q.start = U.state ∧ Q.remaining = V.state ∧
      R.start = U.state ∧ R.remaining = W.state ∧ R.steps = Q.steps ++ K.steps ∧
      R.fourCount = Q.fourCount ∧ R.fourCount ≤ Y.card ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      M.proposition1217IsUDMolecule hbond W ∧
      M.proposition1218StageThreeOvProper hbond W.state W.lower ∧
      M.proposition1218GoodUDConnections V ⊆ M.proposition1218GoodUDConnections W ∧
      (∀ e ∈ M.proposition1218GoodUDConnections V, M.proposition1218PostCutGoodUDConnection W e) ∧
      (M.proposition1218GoodUDConnections V).card ≤ (M.proposition1218GoodUDConnections W).card) ∧
      Q.fourCount = family.sum f ∧
      ((M.proposition1218GoodUDConnections U).card : ℝ) -
        10 * ((M.proposition1218OvComponentNumber U.state
          (M.proposition1218StageTwoZ U.state U.lower Y) : ℝ) + (Y.card : ℝ)) ≤
          ((M.proposition1218GoodUDConnections W).card : ℝ) ∧
      ∀ A ∈ family,
        (parts A).start = U.state ∧ (parts A).remaining = U.state \ A ∧
        (parts A).fourCount = f A ∧
        (∀ sa ∈ (parts A).steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        f A ≤ 1 ∧ (0 < f A → ∀ a ∈ A, M.degreeIn U.state a = 4) ∧
        ∃ (fin : DownState (G A).incidence) (t p : ℕ)
          (tally : (G A).incidence.proposition1217Tally),
          (G A).incidence.DownCountedRun ⟨Finset.univ, ∅, ∅⟩ fin t (f A) p ∧ fin.remaining = ∅ ∧
          tally.start = Finset.univ ∧ tally.fourCount = f A ∧
          tally.thirtyThreeBCount = 0 ∧ tally.fortyFourCount = 0 ∧
          (parts A).steps = tally.steps.map
            (fun sa => (U.state \ (A \ sa.1.image (decode A)), sa.2.image (decode A))) := by
  classical
  intro M F wfF atomsF selected G decode
  obtain ⟨Q, f, parts, qStart, qRemaining, qFour, qBound, qShapes, natives⟩ :=
    p1218_selectFamily_standalone_original_run data wf regular noTwo canonical output
  obtain ⟨cuts, K, R, cleanup⟩ := p1218_selectFamily_cleanup_from_run
    wf.linePathWellFormed wf.parentAcyclic regular wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts noTwo canonical output Q qStart qRemaining qBound qShapes
  let V := U.afterFreeCut (family.biUnion id)
  let W := V.afterFreeCut cuts.toFinset
  have immediate : ((M.proposition1218GoodUDConnections U).card : ℝ) -
      10 * ((M.proposition1218OvComponentNumber U.state
        (M.proposition1218StageTwoZ U.state U.lower Y) : ℝ) + (Y.card : ℝ)) ≤
      ((M.proposition1218GoodUDConnections V).card : ℝ) :=
    p1218_selectOutput_goodUDConnections_card_lower wf.linePathWellFormed wf.parentAcyclic
      regular wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts noTwo canonical output
      (fun _ member => (Finset.mem_filter.mp member).2)
  have monotone : (M.proposition1218GoodUDConnections V).card ≤
      (M.proposition1218GoodUDConnections W).card := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, count⟩ := cleanup
    exact count
  have afterCleanup : ((M.proposition1218GoodUDConnections V).card : ℝ) ≤
      ((M.proposition1218GoodUDConnections W).card : ℝ) := by exact_mod_cast monotone
  exact ⟨cuts, Q, K, R, f, parts, cleanup, qFour, immediate.trans afterCleanup, natives⟩

end Boltzmann.Molecule.RawIncidence
