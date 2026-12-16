module

public import Boltzmann.Molecule.Cutting.Section15TransActual
public import Boltzmann.Molecule.Cutting.Section15TransPrefix

/-!
# Section 15: the recorded MAINTRUP degree-two preprocessing

Locked source: arXiv:2408.07818v3, Definition 15.9, Option 2(1), page 184.
First cut each atom of the original fixed set `X₀⁺(A)` as free. Then cut
actual degree-two atoms of the surviving original base until none remains.
This file constructs a finite recorded run and replays its exact singleton
cuts on complete molecules. Elementary output counts are not assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A degree-two cleanup trace, with degrees evaluated before each literal
singleton cut in the full current original carrier. -/
inductive Section15MaintrDegreeTwoRun (M : RawIncidence) (A : Finset M.Atom) :
    Finset M.Atom → List M.Atom → Finset M.Atom → Prop
  | nil (S : Finset M.Atom) : Section15MaintrDegreeTwoRun M A S [] S
  | cons {S T : Finset M.Atom} {n : M.Atom} {rest : List M.Atom} :
      n ∈ A ∩ S → M.degreeIn S n = 2 →
      Section15MaintrDegreeTwoRun M A (S \ {n}) rest T →
      Section15MaintrDegreeTwoRun M A S (n :: rest) T

/-- Every recorded cleanup atom belongs to the original base and to the
initial carrier of that cleanup. -/
theorem Section15MaintrDegreeTwoRun.cut_subset {M : RawIncidence}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) :
    cuts.toFinset ⊆ A ∩ S := by
  induction run with
  | nil => simp
  | @cons S T n rest member _ _ ih =>
      intro a ha
      rw [List.toFinset_cons] at ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact member
      · obtain ⟨inA, inS⟩ := Finset.mem_inter.mp (ih ha)
        exact Finset.mem_inter.mpr ⟨inA, (Finset.mem_sdiff.mp inS).1⟩

/-- A cleanup atom is never cut twice. -/
theorem Section15MaintrDegreeTwoRun.nodup {M : RawIncidence}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) : cuts.Nodup := by
  induction run with
  | nil => exact List.nodup_nil
  | @cons S T n rest _ _ tail ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro member
      have inS := (Finset.mem_inter.mp (tail.cut_subset (List.mem_toFinset.mpr member))).2
      exact (Finset.mem_sdiff.mp inS).2 (Finset.mem_singleton_self _)

/-- The exact surviving original atom set, not just its cardinality. -/
theorem Section15MaintrDegreeTwoRun.remaining_eq {M : RawIncidence}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) :
    T = S \ cuts.toFinset := by
  induction run with
  | nil => simp
  | @cons S T n rest _ _ _ ih =>
      rw [ih]
      ext a
      simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_insert]
      tauto

theorem Section15MaintrDegreeTwoRun.remaining_subset {M : RawIncidence}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) : T ⊆ S := by
  rw [run.remaining_eq]
  exact Finset.sdiff_subset

/-- The termination count is proved from the no-repeat original trace. -/
theorem Section15MaintrDegreeTwoRun.length_le {M : RawIncidence}
    {A S T : Finset M.Atom} {cuts : List M.Atom}
    (run : M.Section15MaintrDegreeTwoRun A S cuts T) : cuts.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup run.nodup]
  exact Finset.card_le_card (fun _ ha => (Finset.mem_inter.mp (run.cut_subset ha)).2)

/-- Cardinal descent constructs a terminal cleanup; no progress, final
degree, or finite-run certificate is required as an input. -/
theorem section15MaintrDegreeTwo_exists_terminal (M : RawIncidence)
    (A S : Finset M.Atom) :
    ∃ cuts T, M.Section15MaintrDegreeTwoRun A S cuts T ∧
      ∀ n ∈ A ∩ T, M.degreeIn T n ≠ 2 := by
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases candidate : ∃ n ∈ A ∩ S, M.degreeIn S n = 2
      · obtain ⟨n, member, degree⟩ := candidate
        have smaller : (S \ {n}).card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨n, (Finset.mem_inter.mp member).2,
            fun notin => (Finset.mem_sdiff.mp notin).2 (Finset.mem_singleton_self _)⟩
        obtain ⟨cuts, T, run, terminal⟩ := ih (S \ {n}).card
          (by omega) (S \ {n}) rfl
        exact ⟨n :: cuts, T, .cons member degree run, terminal⟩
      · exact ⟨[], S, .nil S, fun n member degree => candidate ⟨n, member, degree⟩⟩

/-- Chosen finite cleanup after the original `X₀⁺(A)` has been removed. -/
def section15MaintrPreprocess (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    List M.Atom × Finset M.Atom :=
  let existsRun := M.section15MaintrDegreeTwo_exists_terminal A
    (Finset.univ \ M.section15XPlusZero orientation A)
  ⟨Classical.choose existsRun, Classical.choose (Classical.choose_spec existsRun)⟩

theorem section15MaintrPreprocess_spec (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.Section15MaintrDegreeTwoRun A (Finset.univ \ M.section15XPlusZero orientation A)
      (M.section15MaintrPreprocess orientation A).1
      (M.section15MaintrPreprocess orientation A).2 ∧
    ∀ n ∈ A ∩ (M.section15MaintrPreprocess orientation A).2,
      M.degreeIn (M.section15MaintrPreprocess orientation A).2 n ≠ 2 :=
  Classical.choose_spec (Classical.choose_spec
    (M.section15MaintrDegreeTwo_exists_terminal A
      (Finset.univ \ M.section15XPlusZero orientation A)))

/-- The source set `Z₀` of base atoms actually cut in Option 2(1). -/
def section15MaintrPreprocessZ0 (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Finset M.Atom :=
  (M.section15MaintrPreprocess orientation A).1.toFinset

theorem section15MaintrPreprocessZ0_subset (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.section15MaintrPreprocessZ0 orientation A ⊆ A :=
  fun _ ha => (Finset.mem_inter.mp
    ((M.section15MaintrPreprocess_spec orientation A).1.cut_subset ha)).1

theorem section15MaintrPreprocess_remaining (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    (M.section15MaintrPreprocess orientation A).2 = Finset.univ \
      (M.section15XPlusZero orientation A ∪ M.section15MaintrPreprocessZ0 orientation A) := by
  rw [(M.section15MaintrPreprocess_spec orientation A).1.remaining_eq]
  ext n
  simp only [section15MaintrPreprocessZ0, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- The exact chronological singleton cut list: original upper seed first,
then only genuine current degree-two atoms. -/
def section15MaintrPreprocessCuts (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) : List M.Atom :=
  (M.section15XPlusZero orientation A).toList ++
    (M.section15MaintrPreprocess orientation A).1

private theorem section15SingletonCuts_fold (M : RawIncidence)
    (cuts : List M.Atom) (S : Finset M.Atom) :
    (cuts.map (ToyMainAction.upperSingle (M := M))).foldl
      (fun T op => T \ op.atoms) S = S \ cuts.toFinset := by
  induction cuts generalizing S with
  | nil => simp
  | cons n rest ih =>
      rw [List.map_cons, List.foldl_cons]
      change (rest.map (ToyMainAction.upperSingle (M := M))).foldl
        (fun T op => T \ op.atoms) (S \ {n}) = _
      rw [ih]
      ext a
      simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_insert]
      tauto

theorem section15MaintrPreprocessCuts_remaining (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    ((M.section15MaintrPreprocessCuts orientation A).map
      (ToyMainAction.upperSingle (M := M))).foldl
        (fun T op => T \ op.atoms) Finset.univ =
      (M.section15MaintrPreprocess orientation A).2 := by
  rw [section15SingletonCuts_fold, M.section15MaintrPreprocess_remaining]
  simp only [section15MaintrPreprocessCuts, List.toFinset_append,
    Finset.toList_toFinset, section15MaintrPreprocessZ0]

/-- Actual complete-molecule free cuts with a final incidence map onto the
proved exact surviving original atom set. -/
def section15MaintrPreprocess_actual_replay (M : RawIncidence) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (data : MoleculeData) (wf : data.WellFormed)
    (initialMap : (M.toyRefinementPiece Finset.univ Finset.univ).ToyCutIncidenceMap
      data.incidence) : M.ToyCutMainResult (M.section15MaintrPreprocess orientation A).2 :=
  M.section15MaintrPreprocessCuts_remaining orientation A ▸
    M.toyCutMainActions allC Finset.univ data wf initialMap
      ((M.section15MaintrPreprocessCuts orientation A).map ToyMainAction.upperSingle)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

/-- Definition 15.9 Option 2(1), starting from the actual original molecule. -/
noncomputable def section15MaintrPreprocessExecution (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) : data.incidence.ToyCutMainResult
      (data.incidence.section15MaintrPreprocess orientation A).2 :=
  data.incidence.section15MaintrPreprocess_actual_replay allC orientation A data wf
    data.incidence.toyCutInitialStateMap

end Boltzmann.Molecule.MoleculeData
