module

public import Boltzmann.Molecule.Cutting.Prop1215InnerTraceCountedSeed
public import Boltzmann.Molecule.Cutting.Prop1215ThreeB

/-!
# Original G is bounded by both lower component counts after actual traces

The original counted components each meet the same cleanup's lower carrier
by the actual-trace seed theorem. Distinct original thin-D components give
distinct current lower components, since every current path is an original
path inside thin-D. A separate injection supplies the ambient component
count. Generate the strong cleanup once and retain its entire conclusion
while adding both original G bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

private theorem original_classes_eq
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

private theorem counted_classes_le_counts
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
      exact Subtype.ext (original_classes_eq subset
        (original c₁) (original c₂)
        (M.sameBondComponentWithin_of_postCutSameComponentWithin current))
    have count := Fintype.card_le_of_injective f injective
    simpa only [Fintype.card_coe] using count
  · refine M.tb15Card_le_bondComponentNumber F meet ?_
    intro c₁ _ c₂ _ a₁ a₂ h₁ h₂ member₁ member₂ path
    exact original_classes_eq subset member₁ member₂ path

/-- Original G bounds the current and ambient lower component counts on
the same cleanup of the exact inner traces. -/
theorem q1215_inner_traces_cleanup_component_counts
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hfull : M.IsFull)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (R : M.proposition1217Run)
    (keep : C.upSet T ⊆ R.remaining)
    (forms : ∀ p : M.Port, M.portAtom p ∈ R.remaining →
      M.portForm R.remaining p = M.portForm T p) :
    M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
        (M.proposition1218StageTwoLowerComponents R.remaining
          (C.downSet T ∩ R.remaining)).card ∧
      M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
        M.bondComponentNumber (C.downSet T ∩ R.remaining) := by
  classical
  let A := C.refinement.atomsAtThin C.zetaD
  let B := C.downSet T ∩ R.remaining
  let F : Finset (M.BondComponent A) := Finset.univ.filter fun c =>
    (M.udBondsBetween C.hbond (M.componentOfClass A c) C.upTarget).Nonempty ∧
      2 ≤ (M.udBondsBetween C.hbond (M.componentOfClass A c)
        (C.refinement.atomsAtThin C.zetaU ∪
          C.refinement.atomsThinIoo C.zetaD C.zetaU)).card
  have band : T ⊆ C.band :=
    last.remaining_subset.trans (Finset.sdiff_subset.trans
      (first.remaining_subset.trans (q1215_after_middle_subset_option1_band M C whole)))
  have subset : B ⊆ A := by
    intro a member
    have oldLower := (Finset.mem_inter.mp member).1
    rw [opt1_downSet_eq C hgeom band] at oldLower
    exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp oldLower).1).2
  have meet : ∀ c ∈ F, ∃ a ∈ B, a ∈ M.componentOfClass A c := by
    intro c member
    obtain ⟨attached, counted⟩ := (Finset.mem_filter.mp member).2
    obtain ⟨e, _, _, lower, component⟩ := q1215_inner_traces_counted_component_cleanup_seed
      hpath hacyclic hreg htop hbottom hfull hgeom whole first last
      R keep forms c attached counted
    exact ⟨C.hbond.childAtom e, lower, component⟩
  change F.card ≤ (M.proposition1218StageTwoLowerComponents R.remaining B).card ∧
    F.card ≤ M.bondComponentNumber B
  exact counted_classes_le_counts subset F meet

/-- Generate the actual strong cleanup once and retain all its laws and
Y preservation together with both original G bounds. -/
theorem q1215_inner_traces_currentStrongCleanup_counted
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hfull : M.IsFull) {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2) :
    ∃ R : M.proposition1217Run,
      (R.start = T ∧ R.remaining ⊆ T ∧
      C.upSet T ⊆ R.remaining ∧
      M.NoCBottomFixedEndIn R.remaining (C.downSet T ∩ R.remaining) ∧
      (∀ a ∈ C.downSet T ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents R.remaining
          (C.downSet T ∩ R.remaining),
        2 ≤ (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card ∨
          (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card = 1 ∧
            ∃ n ∈ K, M.degreeIn R.remaining n = 3) ∧
      R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ p : M.Port, M.portAtom p ∈ R.remaining →
        M.portForm R.remaining p = M.portForm T p) ∧
      (∀ n ∈ R.remaining, M.degreeIn R.remaining n = M.degreeIn T n) ∧
      (∀ sa ∈ R.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents T
          (C.downSet T),
        (M.udIntactBondsBetween C.hbond T K (C.upSet T)).card = 0 ∧
          sa.2 ⊆ K) ∧
      C.Ycomp ⊆ R.remaining ∧ M.yfeNoFixedEndIn R.remaining (R.remaining ∩ C.Ycomp) ) ∧
      M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
        (M.proposition1218StageTwoLowerComponents R.remaining (C.downSet T ∩ R.remaining)).card ∧
      M.definition1214LayerG C.hbond C.refinement C.zetaD C.zetaU C.Ycomp ≤
        M.bondComponentNumber (C.downSet T ∩ R.remaining) := by
  obtain ⟨R, start, subset, keep, noBottom, lowerTerminal, strong, four,
    shapes, forms, degrees, origin, keepY, freeY⟩ :=
    q1215_option1_inner_traces_currentStrongCleanup hpath hacyclic hreg htop hbottom hnoTwo
      hfull hgeom whole first last terminal
  refine ⟨R, ⟨start, subset, keep, noBottom, lowerTerminal, strong, four,
    shapes, forms, degrees, origin, keepY, freeY⟩, ?_⟩
  exact q1215_inner_traces_cleanup_component_counts hpath hacyclic hreg htop hbottom hfull hgeom
    whole first last R keep forms

end Boltzmann.Molecule.RawIncidence
