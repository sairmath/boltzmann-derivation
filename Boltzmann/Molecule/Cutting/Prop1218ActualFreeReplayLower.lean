module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification
public import Boltzmann.Molecule.Cutting.Prop1218StageFourFreePartition

/-!
# Original lower location of 33B pieces in a given free-branch replay

Use the same native tally and the literal step list of its given original
replay. Reflection of 33B identifies the native source piece, whose lower
membership is read through the actual UD partition's literal atom map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- Every 33B in the given literal replay of a Stage 4 free tally lies in
the original lower layer if its native 33B pieces lie in the actual lower
layer. No new tally or splitting data is chosen. -/
theorem p1218_stageFour_free_replay_thirtyThreeB_lower
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (U : data.incidence.proposition1217UD) (whole : U.state = Finset.univ)
    (A : Finset data.incidence.Atom) :
    let M := data.incidence
    let free := generalCutOutputData data wf Aᶜ true
    let atoms := generalCutOutputAtomEquiv data wf Aᶜ true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let W := p1218_stageFour_free_partition data wf U whole A
    ∀ (native : free.incidence.proposition1217Tally) (P : M.proposition1217Run),
      native.fortyFourCount = 0 →
      P.steps = native.steps.map (fun sa => (Finset.univ \ (Aᶜ \ sa.1.image decode), sa.2.image decode)) →
      (∀ sa ∈ native.steps, free.incidence.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ W.lower) →
      ∀ sa ∈ P.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa.2 ⊆ U.lower := by
  intro M free atoms decode W native P no44 steps classified sa member original
  rw [steps] at member
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
  have imageMember (b : free.incidence.Atom) : decode b ∈ old.1.image decode ↔ b ∈ old.1 := by
    constructor
    · intro member
      obtain ⟨c, inOld, equal⟩ := Finset.mem_image.mp member
      exact injective equal ▸ inOld
    · intro member
      exact Finset.mem_image.mpr ⟨b, member, rfl⟩
  have nativeState : (Finset.univ.filter (fun b : free.incidence.Atom =>
      decode b ∉ Aᶜ \ old.1.image decode)) = old.1 := by
    ext b
    have selected : decode b ∈ Aᶜ := of_decide_eq_true (atoms b).property
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected, true_and, imageMember, not_not]
  have contains : old.2 ⊆ Finset.univ.filter (fun b => decode b ∉ Aᶜ \ old.1.image decode) := by
    rw [nativeState]
    exact native.piece_subset old oldMember
  have no44Here : ¬ free.incidence.PieceIsFortyFour old.1 old.2 := by
    simpa only [decide_eq_true_eq] using List.countP_eq_zero.mp no44 old oldMember
  have actualB : free.incidence.PieceIsThirtyThreeB old.1 old.2 := by
    have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular Aᶜ
      (Aᶜ \ old.1.image decode) Finset.sdiff_subset old.2 contains
    rw [nativeState] at reflected
    exact reflected (native.elementary old oldMember) no44Here original
  intro a inPiece
  obtain ⟨b, inOld, rfl⟩ := Finset.mem_image.mp inPiece
  exact (Finset.mem_filter.mp (classified old oldMember actualB inOld)).2

end Boltzmann.Molecule.RawIncidence
