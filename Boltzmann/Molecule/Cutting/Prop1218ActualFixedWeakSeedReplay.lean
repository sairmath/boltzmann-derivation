module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedGeneralReplay
public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedPartition
public import Boltzmann.Molecule.Cutting.Prop1218WeakSeedGoodness

/-!
# Same-original-D goodness after literal retained-output replay

Replay the supplied actual native tally at the retained original state.
Every original 33B has a native 33B witness on the same list, so native lower
location decodes literally. The earlier current weak-seed exclusion then
proves original-D goodness. Reduction 1 covers the original 33A pieces.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A given actual retained tally replays under the same original D, with
all 33 gain preserved, using the actual source weak-seed exclusion. -/
theorem p1218_actual_fixed_tally_good_after_weakSeeds
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (U : data.incidence.proposition1217UD)
    {d : ℕ} (D : data.incidence.SplittingData d)
    (seedState L : Finset data.incidence.Atom) (later : U.state ⊆ seedState)
    (outside : U.lower ⊆ L \ data.incidence.proposition1218StageThreeWeakSeeds seedState D L)
    (reductionOne : ∀ S : Finset data.incidence.Atom, S ⊆ U.state →
      ∀ B : Finset data.incidence.Atom, B ⊆ S → data.incidence.PieceIsThirtyThreeA S B →
        data.incidence.IsGoodPiece S B D) :
    let fixed := generalCutOutputData data wf U.stateᶜ false
    let atoms := generalCutOutputAtomEquiv data wf U.stateᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    let W := p1218_actual_fixed_partition data wf U
    ∀ tally : fixed.incidence.proposition1217Tally,
      tally.start = Finset.univ → tally.fortyFourCount = 0 →
      (∀ sa ∈ tally.steps, fixed.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower) →
      ∃ T : data.incidence.proposition1217Tally,
        T.start = U.state ∧ T.steps = tally.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
        T.fourCount = tally.fourCount ∧ T.fortyFourCount = 0 ∧
        tally.steps.countP (fun sa => decide (fixed.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
          sa.2 ⊆ U.lower ∧ data.incidence.IsGoodPiece sa.1 sa.2 D) ∧
        (∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
          data.incidence.IsGoodPiece sa.1 sa.2 D) := by
  intro fixed atoms decode W tally start no44 lower
  obtain ⟨T, tStart, steps, four, tNo44, gain, _shapes, reflected⟩ :=
    p1218_actual_fixed_tally_original_general data wf regular U.state tally start no44
  have current (sa : Finset data.incidence.Atom × Finset data.incidence.Atom)
      (member : sa ∈ T.steps) : sa.1 ⊆ U.state := tStart ▸
    proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member
  have located : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower := by
    intro sa member shape
    obtain ⟨sb, entry, equal, nativeB⟩ := reflected sa member shape
    intro a cut
    have image : a ∈ sb.2.image decode := by simpa only [equal] using cut
    obtain ⟨b, bCut, rfl⟩ := Finset.mem_image.mp image
    exact (Finset.mem_filter.mp (lower sb entry nativeB bCut)).2
  have goodB : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThreeB sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    exact p1218_after_weakSeeds_thirtyThreeB_good wf.linePathWellFormed wf.parentAcyclic
      regular noTwo wf.atomsHaveTwoTopPorts D seedState L ((current sa member).trans later)
      ((located sa member shape).trans outside) shape
  have allGood : ∀ sa ∈ T.steps, data.incidence.PieceIsThirtyThree sa.1 sa.2 →
      data.incidence.IsGoodPiece sa.1 sa.2 D := by
    intro sa member shape
    by_cases typeA : data.incidence.PieceIsThirtyThreeA sa.1 sa.2
    · exact reductionOne sa.1 (current sa member) sa.2 (T.piece_subset sa member) typeA
    · exact goodB sa member ⟨shape, typeA⟩
  have count : T.steps.countP (fun sa => decide (data.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤ T.goodCount D := by
    apply List.countP_mono_left
    intro sa member shape
    exact decide_eq_true (allGood sa member (of_decide_eq_true shape))
  exact ⟨T, tStart, steps, four, tNo44, gain ▸ count,
    fun sa member shape => ⟨located sa member shape, goodB sa member shape⟩, allGood⟩

end Boltzmann.Molecule.RawIncidence
