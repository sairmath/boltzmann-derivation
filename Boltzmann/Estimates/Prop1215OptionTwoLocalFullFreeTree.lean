module

public import Boltzmann.Estimates.Prop1215OptionTwoForestDown
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeOutputDeletion
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexForest
public import Boltzmann.Molecule.Cutting.Prop1215ActualOutputThinView

/-!
# The free tree branch only needs its own carrier to be full

After earlier Option 2 component cuts, other parts of the current molecule
may have fixed ends. Exact free-output degree decoding shows that fullness
of the selected carrier alone suffices for the original free-tree DOWN:
zero Two/pair counters, exactly one Four, and only singleton pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Fullness of the selected source carrier makes its actual free output
full, even when other atoms of the input molecule have fixed ends. -/
theorem q1215_actual_free_full_of_carrier_full
    (data : MoleculeData) (wf : data.WellFormed) (A : Finset data.incidence.Atom)
    (full : data.incidence.r106IsFullIn Finset.univ A) :
    (generalCutOutputData data wf A true).incidence.IsFull := by
  classical
  let F := (generalCutOutputData data wf A true).incidence
  let wfF := generalCutOutputData_wellFormed data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  apply (F.forall_degree_eq_four_iff_isFull wfF.linePathWellFormed wfF.parentAcyclic
    wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts).mp
  intro a
  rw [← F.degreeIn_univ_eq_degree wfF.linePathWellFormed wfF.parentAcyclic]
  have law := p1218_actual_free_output_degree_sdiff data wf A ∅ (Finset.empty_subset _) a
  have same : F.degreeIn Finset.univ a = data.incidence.degreeIn Finset.univ (atoms a).val := by
    simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] using law
  exact same.trans (full _ (of_decide_eq_true (atoms a).property))

/-- The actual free output of a nonempty parent-convex source tree is
cut by the original DOWN algorithm, with exactly one Four. -/
theorem q1215_option2_actual_free_tree_down_of_carrier_full
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (A : Finset data.incidence.Atom) (full : data.incidence.r106IsFullIn Finset.univ A)
    (nonempty : A.Nonempty)
    (connected : ∀ a b : data.incidence.AtomIn A,
      data.incidence.SameBondComponentWithin A a b)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c → Relation.TransGen data.incidence.Parent c b → c ∈ A)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation A) :
    let free := generalCutOutputData data wf A true
    ∃ (fin : DownState free.incidence) (T : free.incidence.proposition1217Tally),
      free.incidence.DownCountedRun free.incidence.initialDownState fin 0 1 0 ∧
      fin.remaining = ∅ ∧ T.start = Finset.univ ∧
      free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin ∧
      T.fourCount = 1 ∧
      ∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 := by
  classical
  intro free
  let F := free.incidence
  let wfF := generalCutOutputData_wellFormed data wf A true
  let atoms := generalCutOutputAtomEquiv data wf A true
  let B := Finset.univ.filter (fun a : F.Atom => (atoms a).val ∈ A)
  let equiv := q1215_actual_free_region_atom_equiv data wf A A (Finset.Subset.refl A)
  have all (a : F.Atom) : a ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (atoms a).property⟩
  have whole : B = Finset.univ := Finset.eq_univ_of_forall all
  have nativeConnected : F.IsOvConnected Finset.univ := by
    have lift (a b : F.AtomIn B) (same : F.SameBondComponentWithin B a b) :
        F.OvConnected a.val b.val := by
      induction same with
      | rel a b edge => exact F.ovConnected_of_ovAdjacent (F.ovAdjacent_of_bondAdjacent edge)
      | refl a => exact F.ovConnected_refl a.val
      | symm _ _ _ ih => exact F.ovConnected_symm ih
      | trans _ _ _ _ _ first last => exact F.ovConnected_trans first last
    intro a _ b _
    apply lift ⟨a, all a⟩ ⟨b, all b⟩
    have lifted := q1215_actual_free_region_paths data wf A A (Finset.Subset.refl A)
      (equiv ⟨a, all a⟩) (equiv ⟨b, all b⟩)
      (connected (equiv ⟨a, all a⟩) (equiv ⟨b, all b⟩))
    change F.SameBondComponentWithin B (equiv.symm (equiv ⟨a, all a⟩))
      (equiv.symm (equiv ⟨b, all b⟩)) at lifted
    simpa only [Equiv.symm_apply_apply] using lifted
  have nativeForest : F.IsForestIn wfF.linePathWellFormed.bondOrientation Finset.univ := by
    have result := q1215_actual_free_convex_region_forest data wf wf.linePathWellFormed.bondOrientation
      A A (Finset.Subset.refl A) convex forest
    change F.IsForestIn wfF.linePathWellFormed.bondOrientation B at result
    rwa [whole] at result
  have nativeNonempty : (Finset.univ : Finset F.Atom).Nonempty := by
    obtain ⟨a, member⟩ := nonempty
    exact ⟨atoms.symm ⟨a, decide_eq_true member⟩, Finset.mem_univ _⟩
  have nativeFull : F.IsFull := q1215_actual_free_full_of_carrier_full data wf A full
  have four (a : F.Atom) : F.degreeIn Finset.univ a = 4 := by
    rw [F.degreeIn_univ_eq_degree wfF.linePathWellFormed wfF.parentAcyclic]
    exact (F.forall_degree_eq_four_iff_isFull wfF.linePathWellFormed wfF.parentAcyclic
      wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts).mpr nativeFull a
  have noBottom : F.NoCBottomFixedEnd := by
    intro p _ _ fixed
    exact F.isFull_iff_no_fixedEnd.mp nativeFull _ fixed
  have marks : F.degreeThreeAtoms Finset.univ = ∅ := by
    ext a
    simp only [degreeThreeAtoms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
    rw [four a]
    decide
  obtain ⟨fin, f, T, run, empty, start, recorded, count, _bound, iffFull, shapes⟩ :=
    q1215_option2_forest_down_tally wfF.linePathWellFormed wfF.parentAcyclic
      (generalCutOutputData_isRegular data wf A regular true)
      (p1218_actual_output_noTwoOvSegments data wf noTwo A true)
      wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts nativeConnected nativeNonempty
      noBottom nativeForest (fun a => Or.inr (four a)) (by rw [marks]; simp)
  have one : f = 1 := iffFull.mpr nativeFull
  exact ⟨fin, T, one ▸ run, empty, start, recorded, count.trans one, shapes⟩

end Boltzmann.HardSphere
