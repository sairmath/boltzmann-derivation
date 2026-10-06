module

public import Boltzmann.Molecule.Cutting.Prop1218ActualCutTallyComposition
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification

/-!
# Compose the same actual cut tallies without exceptional pieces

The existing literal free-first composition has exact additive Four cost.
The reflection of original 33B pieces to native 33B pieces proves that
this same composition retains their absence on both actual branches.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The same complete tallies on both actual outputs produce one complete
original tally with their literal lists, additive cost, and no 33B or 44. -/
theorem q1215_actual_cut_tallies_compose_no_exceptional
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let free := generalCutOutputData data wf Sᶜ true
    let fixed := generalCutOutputData data wf Sᶜ false
    let freeAtoms := generalCutOutputAtomEquiv data wf Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    ∀ (freeT : free.incidence.proposition1217Tally) (fixedT : fixed.incidence.proposition1217Tally),
      freeT.start = Finset.univ → freeT.thirtyThreeBCount = 0 → freeT.fortyFourCount = 0 →
      fixedT.start = Finset.univ → fixedT.thirtyThreeBCount = 0 → fixedT.fortyFourCount = 0 →
      ∃ (P : data.incidence.proposition1217Run) (Q T : data.incidence.proposition1217Tally),
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = freeT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
        Q.start = S ∧ Q.steps = fixedT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
        T.fourCount = freeT.fourCount + fixedT.fourCount ∧
        T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
          data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  classical
  intro free fixed freeAtoms fixedAtoms freeDecode fixedDecode freeT fixedT
    freeStart freeNoB freeNo44 fixedStart fixedNoB fixedNo44
  obtain ⟨P, Q, T, pStart, pEnd, pSteps, qStart, qSteps, _qNoB, _qNo44,
      tStart, tSteps, _prefix, no44, cost, _pairs, shapes, location⟩ :=
    p1218_actual_cut_tallies_compose data wf regular S freeT fixedT
      freeStart freeNo44 fixedStart fixedNoB fixedNo44
  have nativeState (V : Finset free.incidence.Atom) :
      Finset.univ.filter (fun a => freeDecode a ∉ Sᶜ \ V.image freeDecode) = V := by
    ext a
    have selected : freeDecode a ∈ Sᶜ := of_decide_eq_true (freeAtoms a).property
    have imageMember : freeDecode a ∈ V.image freeDecode ↔ a ∈ V := by
      constructor
      · rintro member
        obtain ⟨b, inV, equal⟩ := Finset.mem_image.mp member
        exact (freeAtoms.injective (Subtype.ext equal)) ▸ inV
      · exact fun member => Finset.mem_image.mpr ⟨a, member, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, imageMember, not_not]
  have excludes (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ T.steps) : ¬ data.incidence.PieceIsThirtyThreeB sa.1 sa.2 := by
    intro bad
    have early := (location sa member bad).1
    rw [pSteps] at early
    obtain ⟨old, oldMember, equal⟩ := List.mem_map.mp early
    subst sa
    have nativeNo44 : ¬ free.incidence.PieceIsFortyFour old.1 old.2 := by
      exact fun h => (List.countP_eq_zero.mp freeNo44 old oldMember) (decide_eq_true h)
    have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular Sᶜ
      (Sᶜ \ old.1.image freeDecode) Finset.sdiff_subset old.2
    rw [nativeState] at reflected
    have nativeBad := reflected (freeT.piece_subset old oldMember)
      (freeT.elementary old oldMember) nativeNo44 bad
    exact (List.countP_eq_zero.mp freeNoB old oldMember) (decide_eq_true nativeBad)
  have noB : T.thirtyThreeBCount = 0 := by
    apply List.countP_eq_zero.mpr
    intro sa member
    simpa only [decide_eq_true_eq] using excludes sa member
  refine ⟨P, Q, T, pStart, pEnd, pSteps, qStart, qSteps, tStart, tSteps, cost, noB, no44, ?_⟩
  intro sa member
  rcases shapes sa member with two | three | four | pair
  · exact Or.inl two
  · exact Or.inr (Or.inl three)
  · exact Or.inr (Or.inr (Or.inl four))
  · exact Or.inr (Or.inr (Or.inr (by
      by_contra notA
      exact excludes sa member ⟨pair, notA⟩)))

end Boltzmann.HardSphere
