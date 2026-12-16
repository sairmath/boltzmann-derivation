module

public import Boltzmann.Molecule.Cutting.Prop1215ActualOption1StrongCleanup
public import Boltzmann.Molecule.Cutting.Prop1215CleanupSeedTransport
public import Boltzmann.Molecule.Cutting.Prop1215ThreeB

/-!
# Original G bounds both component counts on the same actual cleanup

Definition 12.14 and Proposition 12.15(3b), printed pp.145--149. Each counted
original thin-D component supplies a surviving lower seed on the SAME cleanup
run. Distinct original components give distinct current lower components:
current paths are original paths inside the lower carrier, hence inside
thin-D. A separate injection gives the printed ambient component count.

The actual endpoint chooses the strong cleanup once and retains its entire
conclusion before adding both bounds. Neither component count, a surviving
seed, a blanket affected/stays claim, nor current/ambient equality is assumed.
The selected-line rhoThird/4 bound and complete prefix alignment are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem c2586_originalClasses_eq_of_lower_path
    {A B : Finset M.Atom} (subset : B ⊆ A)
    {c₁ c₂ : M.BondComponent A} {a₁ a₂ : M.Atom}
    {h₁ : a₁ ∈ B} {h₂ : a₂ ∈ B}
    (member₁ : a₁ ∈ M.componentOfClass A c₁)
    (member₂ : a₂ ∈ M.componentOfClass A c₂)
    (path : M.SameBondComponentWithin B ⟨a₁, h₁⟩ ⟨a₂, h₂⟩) : c₁ = c₂ := by
  have original := M.forestUnion_sameBondComponentWithin_mono subset path
  obtain ⟨ha₁, class₁⟩ := (M.mem_componentOfClass A c₁ a₁).mp member₁
  obtain ⟨ha₂, class₂⟩ := (M.mem_componentOfClass A c₂ a₂).mp member₂
  rw [← class₁, ← class₂]
  exact (M.bondComponentMk_eq_iff A ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩).mpr original

private theorem c2586_countedClasses_le_componentCounts
    {A B T : Finset M.Atom} (subset : B ⊆ A)
    (F : Finset (M.BondComponent A))
    (meet : ∀ c ∈ F, ∃ a ∈ B, a ∈ M.componentOfClass A c) :
    F.card ≤ (M.proposition1218StageTwoLowerComponents T B).card ∧
      F.card ≤ M.bondComponentNumber B := by
  classical
  constructor
  · have anchors : ∀ c : {x : M.BondComponent A // x ∈ F},
        ∃ a ∈ B, a ∈ M.componentOfClass A c.1 := fun c => meet c.1 c.2
    let anchor (c : {x : M.BondComponent A // x ∈ F}) : M.Atom :=
      (anchors c).choose
    have lower (c : {x : M.BondComponent A // x ∈ F}) : anchor c ∈ B :=
      (anchors c).choose_spec.1
    have original (c : {x : M.BondComponent A // x ∈ F}) :
        anchor c ∈ M.componentOfClass A c.1 := (anchors c).choose_spec.2
    let f : {x : M.BondComponent A // x ∈ F} →
        {K // K ∈ M.proposition1218StageTwoLowerComponents T B} := fun c =>
      ⟨M.proposition1218StageTwoLowerComponent T B (anchor c),
        (p1218_mem_lowerComponents T B _).mpr ⟨anchor c, lower c, rfl⟩⟩
    have injective : Function.Injective f := by
      intro c₁ c₂ equal
      have components := congrArg Subtype.val equal
      change M.proposition1218StageTwoLowerComponent T B (anchor c₁) =
        M.proposition1218StageTwoLowerComponent T B (anchor c₂) at components
      have member : anchor c₁ ∈ M.proposition1218StageTwoLowerComponent T B
          (anchor c₂) := by
        rw [← components]
        exact p1218_lowerComponent_self (lower c₁)
      have current := (p1218_mem_lowerComponent_iff (lower c₂) (lower c₁)).mp member
      exact Subtype.ext (c2586_originalClasses_eq_of_lower_path subset
        (original c₁) (original c₂)
        (M.sameBondComponentWithin_of_postCutSameComponentWithin current))
    have count := Fintype.card_le_of_injective f injective
    simpa only [Fintype.card_coe] using count
  · refine M.tb15Card_le_bondComponentNumber F meet ?_
    intro c₁ _ c₂ _ a₁ a₂ h₁ h₂ member₁ member₂ path
    exact c2586_originalClasses_eq_of_lower_path subset member₁ member₂ path

/-- Original Definition 12.14 G bounds both current and ambient lower
component counts on the SAME given cleanup, via two separate injections. -/
theorem q1215_cleanup_originalComponentCounts
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) (R : M.proposition1217Run)
    (keep : C.upSet st.remaining ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining →
      M.portForm R.remaining p = M.portForm st.remaining p) :
    M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
        (M.proposition1218StageTwoLowerComponents R.remaining
          (C.downSet st.remaining ∩ R.remaining)).card ∧
      M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
        M.bondComponentNumber (C.downSet st.remaining ∩ R.remaining) := by
  classical
  let A := C.refinement.atomsAtThin C.zetaD
  let B := C.downSet st.remaining ∩ R.remaining
  let F : Finset (M.BondComponent A) := Finset.univ.filter fun c =>
    (M.udBondsBetween C.hbond (M.componentOfClass A c) C.upTarget).Nonempty ∧
      2 ≤ (M.udBondsBetween C.hbond (M.componentOfClass A c)
        (C.refinement.atomsAtThin C.zetaU ∪
          C.refinement.atomsThinIoo C.zetaD C.zetaU)).card
  have hinv := opt1_invariant_of_reaches reaches (opt1_invariant_start C)
  have band := opt1_remaining_subset_band C hinv
    (Or.inr (Or.inr (Or.inr finished)))
  have subset : B ⊆ A := by
    intro a member
    have oldLower := (Finset.mem_inter.mp member).1
    rw [opt1_downSet_eq C hgeom band] at oldLower
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp oldLower).1).2
  have meet : ∀ c ∈ F, ∃ a ∈ B, a ∈ M.componentOfClass A c := by
    intro c member
    obtain ⟨attached, counted⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨e, _, _, lower, component⟩ := q1215_countedComponent_cleanupSeed
      hpath hacyclic hreg htop hbottom hfull hgeom reaches finished
      R keep forms c attached counted
    exact ⟨C.hbond.childAtom e, lower, component⟩
  change F.card ≤ (M.proposition1218StageTwoLowerComponents R.remaining B).card ∧
    F.card ≤ M.bondComponentNumber B
  exact c2586_countedClasses_le_componentCounts subset F meet

/-- Choose the actual strong cleanup ONCE, retain its full conclusion, and
add the original G lower bounds on that SAME run and lower carrier. -/
theorem q1215_actualOption1_currentStrongCleanup_counted
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hfull : M.IsFull) {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (reaches : M.Opt1Reaches C (opt1Start C) st)
    (finished : st.stage = .finished) :
    ∃ R : M.proposition1217Run,
      (R.start = st.remaining ∧ R.remaining ⊆ st.remaining ∧
        C.upSet st.remaining ⊆ R.remaining ∧
        M.NoCBottomFixedEndIn R.remaining (C.downSet st.remaining ∩ R.remaining) ∧
        (∀ a ∈ C.downSet st.remaining ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
        (∀ K ∈ M.proposition1218StageTwoLowerComponents R.remaining
            (C.downSet st.remaining ∩ R.remaining),
          2 ≤ (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card ∨
            (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card = 1 ∧
              ∃ n ∈ K, M.degreeIn R.remaining n = 3) ∧
        R.fourCount = 0 ∧
        (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ p : M.Port, M.portAtom p ∈ R.remaining →
          M.portForm R.remaining p = M.portForm st.remaining p) ∧
        (∀ n ∈ R.remaining, M.degreeIn R.remaining n = M.degreeIn st.remaining n) ∧
        (∀ sa ∈ R.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents st.remaining
            (C.downSet st.remaining),
          (M.udIntactBondsBetween C.hbond st.remaining K (C.upSet st.remaining)).card = 0 ∧
            sa.2 ⊆ K)) ∧
      M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
          (M.proposition1218StageTwoLowerComponents R.remaining
            (C.downSet st.remaining ∩ R.remaining)).card ∧
        M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
          M.bondComponentNumber (C.downSet st.remaining ∩ R.remaining) := by
  classical
  obtain ⟨R, start, subset, keep, noBottom, terminal, strong, four,
    shapes, forms, degrees, origin⟩ := q1215_actualOption1_currentStrongCleanup
      hpath hacyclic hreg htop hbottom hnoTwo hfull hgeom reaches finished
  refine ⟨R, ⟨start, subset, keep, noBottom, terminal, strong, four,
    shapes, forms, degrees, origin⟩, ?_⟩
  exact q1215_cleanup_originalComponentCounts
    hpath hacyclic hreg htop hbottom hfull hgeom reaches finished R keep forms

end Boltzmann.Molecule.RawIncidence
