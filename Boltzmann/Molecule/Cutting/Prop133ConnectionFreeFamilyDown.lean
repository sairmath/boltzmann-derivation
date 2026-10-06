module

public import Boltzmann.Molecule.Cutting.Prop133ConnectionFreeComponentDown
public import Boltzmann.Molecule.Cutting.Prop133ComponentContextRun
public import Boltzmann.Molecule.Cutting.Prop133ComponentDeletionMono

/-!
# One chronological DOWN prefix for a family of connection-free components

Choose one actual two-mark component in each original native component.
Run its original component DOWN, retain the untouched current context,
and append the recursively constructed remainder of the family. Original
component disjointness keeps every later source available. Thus the same
prefix has zero Four and at least one 33A per original source component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Assemble the original component executions on one evolving lower
state. All future component carriers are kept intact by original component
disjointness; no final count or disjoint-selection witness is supplied. -/
theorem p133_connection_free_native_family_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    {hbond : data.incidence.BondOrientationWellFormed} {U : data.incidence.proposition1217UD}
    (whole : U.state = Finset.univ)
    (canonical : data.incidence.proposition1217IsCanonicalUD hbond U)
    (condition : data.incidence.proposition1217LowerComponentsCondition U)
    (family : Finset (data.incidence.BondComponent U.lower)) :
    (∀ c ∈ family, c ∉ data.incidence.proposition133ConnectionComponents U) →
    ∀ V : Finset data.incidence.Atom, V ⊆ U.lower →
      (∀ c ∈ family, data.incidence.componentOfClass U.lower c ⊆ V) →
      data.incidence.NoCBottomFixedEndIn V V →
      ∃ R : data.incidence.proposition1217Run,
        R.start = V ∧ R.remaining ⊆ V ∧
        data.incidence.NoCBottomFixedEndIn R.remaining R.remaining ∧ R.fourCount = 0 ∧
        family.card ≤ (R.steps.countP fun sa => decide (data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ∧
        ∀ sa ∈ R.steps, ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2 ∧
          ¬ data.incidence.PieceIsFortyFour sa.1 sa.2 := by
  classical
  let M := data.incidence
  induction family using Finset.induction_on with
  | empty =>
      intro _ V _ _ noBottom
      exact ⟨M.p1218_emptyRun V, rfl, Finset.Subset.refl V, noBottom, rfl, Nat.zero_le _,
        fun _ member => False.elim (List.not_mem_nil member)⟩
  | @insert c family notIn ih =>
      intro free V subset cover noBottom
      have absent := free c (Finset.mem_insert_self c family)
      obtain ⟨a, marked⟩ := p133_connection_free_native_actual_two_marks wf.linePathWellFormed wf.parentAcyclic
        regular noTwo wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts whole canonical condition c absent
      obtain ⟨inOriginal, mark⟩ := Finset.mem_inter.mp marked
      let C := M.proposition1218StageTwoLowerComponent U.lower U.lower a
      have cOriginal : C ⊆ M.componentOfClass U.lower c :=
        p133_actual_lower_component_subset_original c inOriginal U.lower
      have inV : C ⊆ V := cOriginal.trans (cover c (Finset.mem_insert_self c family))
      have two := ((p1218_mem_stageTwoZ0 U.lower U.lower a).mp mark).2
      obtain ⟨_fin, _t, p, _native, T, _run, _empty, _start, _recorded,
        tStart, _tSteps, tFour, tPairs, positive, tNoB, tNo44⟩ :=
        p133_connection_free_actual_component_down data wf regular noTwo canonical condition c absent inOriginal
      let X := V \ C
      have context : X ⊆ U.lower \ M.proposition1218StageTwoLowerComponent U.lower U.lower a := by
        intro b member
        obtain ⟨alive, outside⟩ := Finset.mem_sdiff.mp member
        exact Finset.mem_sdiff.mpr ⟨subset alive, outside⟩
      obtain ⟨P, pStart, _pSteps, pRemaining, pFour, pPairs, pNoB, pNo44⟩ :=
        p133_component_run_in_context wf.linePathWellFormed wf.parentAcyclic regular context
          T.toproposition1217Run (fun b member => tStart ▸ member)
      have union : C ∪ X = V := by
        ext b
        have retained : b ∈ C → b ∈ V := fun member => inV member
        simp only [X, Finset.mem_union, Finset.mem_sdiff]
        tauto
      have start : P.start = V := by rw [pStart, tStart, union]
      have tEnd : T.toproposition1217Run.remaining = ∅ := T.complete
      have finish : P.remaining = X := by rw [pRemaining, tEnd, Finset.empty_union]
      have zeroFour : P.fourCount = 0 := pFour.trans tFour
      have onePair : 1 ≤ (P.steps.countP fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) := by
        rw [pPairs, tPairs]
        exact positive two
      have excluded : ∀ sa ∈ P.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
        have zeroB : (P.steps.countP fun sa => decide (M.PieceIsThirtyThreeB sa.1 sa.2)) = 0 := pNoB.trans tNoB
        have zero44 : (P.steps.countP fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0 := pNo44.trans tNo44
        intro sa member
        constructor
        · simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zeroB) sa member
        · simpa only [decide_eq_true_eq] using (List.countP_eq_zero.mp zero44) sa member
      have coverRest : ∀ d ∈ family, M.componentOfClass U.lower d ⊆ X := by
        intro d present b member
        refine Finset.mem_sdiff.mpr ⟨cover d (Finset.mem_insert_of_mem present) member, ?_⟩
        intro inside
        obtain ⟨_, first⟩ := (M.mem_componentOfClass U.lower d b).mp member
        obtain ⟨_, last⟩ := (M.mem_componentOfClass U.lower c b).mp (cOriginal inside)
        have equal : d = c := first.symm.trans last
        exact notIn (equal ▸ present)
      have remainingMono := p133_actual_component_delete_noBottom wf.linePathWellFormed subset noBottom a
      obtain ⟨Q, qStart, qSubset, qMono, qFour, qPairs, qExcluded⟩ :=
        ih (fun d present => free d (Finset.mem_insert_of_mem present)) X
          (Finset.sdiff_subset.trans subset) coverRest remainingMono
      have middle : Q.start = P.remaining := qStart.trans finish.symm
      let R := P.appendRun Q middle
      refine ⟨R, start, ?_, ?_, ?_, ?_, ?_⟩
      · rw [proposition1217Run.appendRun_remaining]
        exact qSubset.trans Finset.sdiff_subset
      · rw [proposition1217Run.appendRun_remaining]
        exact qMono
      · rw [proposition1217Run.appendRun_fourCount, zeroFour, qFour, Nat.zero_add]
      · change (insert c family).card ≤ List.countP _ (P.steps ++ Q.steps)
        rw [Finset.card_insert_of_notMem notIn, List.countP_append]
        omega
      · intro sa member
        change sa ∈ P.steps ++ Q.steps at member
        rcases List.mem_append.mp member with inP | inQ
        · exact excluded sa inP
        · exact qExcluded sa inQ

end Boltzmann.Molecule.RawIncidence
