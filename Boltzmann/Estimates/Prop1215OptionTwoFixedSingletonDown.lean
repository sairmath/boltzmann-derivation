module

public import Boltzmann.Estimates.Prop1215OptionTwoFixedMarks
public import Boltzmann.Estimates.Prop1215OptionTwoForestDown

/-!
# The actual Option 2 fixed forest is cut into Three singletons

The marked atoms inject into the actual components. The original DOWN
identity and the native forest identity then force both Two and pair
counters to vanish when Four is zero. Apply this to the same actual fixed
DOWN already constructed from the unique incoming original boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

variable {M : RawIncidence}

/-- On a forest with at most one Three mark per actual component, the
original DOWN identity forces zero Two/pair counts for any complete
zero-Four execution. No connectedness of the whole forest is needed. -/
theorem q1215_marked_forest_zero_four_down_counts
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (forest : M.IsForestIn path.bondOrientation Finset.univ)
    (degrees : ∀ a, M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4)
    (separated : ∀ a b : M.AtomIn Finset.univ, M.SameBondComponentWithin Finset.univ a b →
      M.degreeIn Finset.univ a.val = 3 → M.degreeIn Finset.univ b.val = 3 → a = b)
    {fin : DownState M} {t p : ℕ}
    (run : M.DownCountedRun M.initialDownState fin t 0 p) (finish : fin.remaining = ∅) :
    t = 0 ∧ p = 0 := by
  classical
  let component : M.AtomIn (M.degreeThreeAtoms Finset.univ) → M.BondComponent Finset.univ :=
    fun a => M.atomBondComponent Finset.univ ⟨a.val, Finset.mem_univ _⟩
  have injective : Function.Injective component := by
    intro a b same
    have connected := (M.bondComponentMk_eq_iff Finset.univ
      ⟨a.val, Finset.mem_univ _⟩ ⟨b.val, Finset.mem_univ _⟩).mp same
    have equal := separated _ _ connected (Finset.mem_filter.mp a.property).2
      (Finset.mem_filter.mp b.property).2
    exact Subtype.ext (congrArg (fun x : M.AtomIn Finset.univ => x.val) equal)
  have bound : (M.degreeThreeAtoms Finset.univ).card ≤ M.bondComponentNumber Finset.univ := by
    have count := Fintype.card_le_of_injective component injective
    simpa only [Fintype.card_coe, M.def128_card_bondComponent] using count
  have balance := M.downIdentity_twelve_one_initial path acyclic regular noTwo run finish degrees
  have bonds : M.stateBondCount Finset.univ = M.bondCount := by
    rw [M.bondCount_univ_eq_card_bondEdges]
    rfl
  rw [bonds] at balance
  unfold IsForestIn recollisionNumber at forest
  rw [M.bondNumberWithin_univ] at forest
  constructor <;> omega

/-- The actual fixed branch of a full connected source forest with one
incoming boundary has a complete original DOWN consisting only of Three
singletons. Its native output is allowed to have several components. -/
theorem q1215_option2_actual_fixed_forest_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
    (connected : ∀ a b : data.incidence.AtomIn A, data.incidence.SameBondComponentWithin A a b)
    (full : data.incidence.r106IsFullIn Finset.univ A)
    (forest : data.incidence.IsForestIn hbond A) (e : data.incidence.BondEdge)
    (boundary : data.incidence.udIntactBondsBetween hbond Finset.univ A (Finset.univ \ A) = {e})
    (incoming : hbond.childAtom e ∈ A) :
    let fixed := generalCutOutputData data wf Aᶜ false
    ∃ (fin : DownState fixed.incidence) (T : fixed.incidence.proposition1217Tally),
      fixed.incidence.DownCountedRun fixed.incidence.initialDownState fin 0 0 0 ∧
      fin.remaining = ∅ ∧ T.start = Finset.univ ∧
      fixed.incidence.proposition133DownRecordedRun fixed.incidence.initialDownState T.steps fin ∧
      T.fourCount = 0 ∧ ∀ sa ∈ T.steps, fixed.incidence.PieceIsThree sa.1 sa.2 := by
  classical
  intro fixed
  let F := fixed.incidence
  let wfF := generalCutOutputData_wellFormed data wf Aᶜ false
  have regularF := generalCutOutputData_isRegular data wf Aᶜ regular false
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo Aᶜ false
  obtain ⟨fin, t, p, _oldT, run, finish, _oldStart, _oldRecorded, _oldFour, _oldNoB, _oldNo44⟩ :=
    q1215_option2_actual_fixed_component_zero_four data wf regular noTwo hbond A connected full e boundary incoming
  obtain ⟨nativeForest, degrees, separated⟩ :=
    q1215_option2_actual_fixed_forest_marks data wf regular noTwo hbond A full forest e boundary incoming
  obtain ⟨zeroT, zeroP⟩ := q1215_marked_forest_zero_four_down_counts wfF.linePathWellFormed
    wfF.parentAcyclic regularF noTwoF nativeForest degrees separated run finish
  have invariant : F.DownInvariant F.initialDownState :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  obtain ⟨R, start, remaining, recorded, four, shapes⟩ :=
    q1215_down_singleton_replay wfF.linePathWellFormed regularF run zeroT zeroP invariant
  let T : F.proposition1217Tally := { toproposition1217Run := R, complete := remaining.trans finish }
  have runZero : F.DownCountedRun F.initialDownState fin 0 0 0 := by
    simpa only [zeroT, zeroP] using run
  refine ⟨fin, T, runZero, finish, start, recorded, four, ?_⟩
  have notFour : ∀ sa ∈ R.steps, ¬ F.PieceIsFour sa.1 sa.2 := by
    change R.steps.countP (fun sa => decide (F.PieceIsFour sa.1 sa.2)) = 0 at four
    have none := List.countP_eq_zero.mp four
    intro sa member isFour
    exact none sa member (by simpa only [decide_eq_true_eq] using isFour)
  intro sa member
  exact (shapes sa member).elim id (fun impossible => False.elim (notFour sa member impossible))

end Boltzmann.HardSphere
