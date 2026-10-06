module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSurvivorMarks
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSingleComponents

/-!
# Selecting the next two-mark region inside the fixed original carrier

After single-three-component DOWN, a surviving atom of the original large
carrier has a current degree-three atom in its actual lower component.
The terminal no-single condition therefore makes that current component
have at least two marks. The generic finite selection theorem produces a
connected parent-closed two-mark region and its actual initial live focus.

The original large carrier is fixed throughout. A current large carrier
appears only in the existing region record, whose membership follows from
the newly proved two-mark count; it does not replace the original carrier.
No current canonical UD, upper degree bound, forest, no-reverse condition
or caller-provided selection certificate is needed for these choices.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A current component with two actual marks belongs to the current large
carrier. This is a carrier inclusion, not a redefinition of the original H. -/
theorem p1218_component_subset_large_of_two_marks
    {S L : Finset M.Atom} {a : M.Atom}
    (two : 2 ≤ (M.proposition1218StageTwoLowerComponent S L a ∩
      M.proposition1218StageTwoDegreeThree S L).card) :
    M.proposition1218StageTwoLowerComponent S L a ⊆
      M.proposition1218StageTwoLargeCarrier S L := by
  classical
  obtain ⟨b, member⟩ := Finset.card_pos.mp (by omega :
    0 < (M.proposition1218StageTwoLowerComponent S L a ∩
      M.proposition1218StageTwoDegreeThree S L).card)
  obtain ⟨inComponent, degree⟩ := Finset.mem_inter.mp member
  have same := p1218_lowerComponent_eq_of_mem inComponent
  have seed : b ∈ M.proposition1218StageTwoZ0 S L := by
    apply (p1218_mem_stageTwoZ0 S L b).mpr
    refine ⟨degree, ?_⟩
    rw [same]
    exact two
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨b, seed, same.symm ▸ hx⟩

/-- Generic current two-mark selection, with canonicality replaced by the
actual lower fixed-end and terminal-degree facts used by the construction. -/
theorem proposition1218_stageTwo_component_initialSelection
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD}
    (noBottom : M.NoCBottomFixedEndIn U.state U.lower)
    (terminal : ∀ m ∈ U.lower, M.degreeIn U.state m ≠ 2)
    {a : M.Atom} (ha : a ∈ U.lower)
    (two : 2 ≤ (M.proposition1218StageTwoLowerComponent U.state U.lower a ∩
      M.proposition1218StageTwoDegreeThree U.state U.lower).card) :
    ∃ (A : Finset M.Atom) (n : M.Atom),
      A ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a ∧
      M.proposition1218StageTwoInitialSelection U A n := by
  classical
  obtain ⟨A, subset, connected, closed, twoMarks⟩ :=
    proposition1218_stageTwo_component_two_marks hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U) noBottom ha two
  have inLower : A ⊆ U.lower := subset.trans (p1218_lowerComponent_subset _ _ _)
  have nonempty : (A.filter fun m => M.degreeIn U.state m = 3).Nonempty := by
    obtain ⟨m, member⟩ := Finset.card_pos.mp (by omega :
      0 < (A ∩ M.proposition1218StageTwoDegreeThree U.state U.lower).card)
    exact ⟨m, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp member).1,
      (Finset.mem_filter.mp (Finset.mem_inter.mp member).2).2⟩⟩
  obtain ⟨n, anchor⟩ := proposition1218_stageTwo_nextAnchor_exists
    hpath hacyclic hreg htop hbottom noBottom terminal inLower closed nonempty
  have region : M.proposition1218StageTwoTwoMarkRegion U A :=
    ⟨subset.trans (p1218_component_subset_large_of_two_marks two), connected, closed, twoMarks⟩
  exact ⟨A, n, subset, region, anchor.anchor_mem, anchor.anchor_degree,
    anchor.anchor_focus, anchor.focus_subset, anchor.live_highest, anchor.others_four,
    anchor.focus_noTop, anchor.outside_noBottom⟩

/-- The actual terminal state after (5) supplies the next source region.
Both the surviving mark and the at-least-two count are produced internally,
and the returned region stays in the fixed original large carrier. -/
theorem proposition1218_stageTwo_next_region_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {T : Finset M.Atom}
    (subset : T ⊆ U.state)
    (noBottom : M.NoCBottomFixedEndIn T (U.lower ∩ T))
    (terminal : ∀ m ∈ U.lower ∩ T, M.degreeIn T m ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents T (U.lower ∩ T)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (survives : (M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ T).Nonempty) :
    ∃ (A : Finset M.Atom) (n : M.Atom),
      A ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ T ∧
      M.proposition1218StageTwoInitialSelection (U.restrictTo T subset) A n := by
  classical
  obtain ⟨a, member⟩ := survives
  obtain ⟨inH, inT⟩ := Finset.mem_inter.mp member
  have ha : a ∈ U.lower ∩ T := Finset.mem_inter.mpr
    ⟨p1218_componentHull_subset U.state U.lower _ inH, inT⟩
  let C := M.proposition1218StageTwoLowerComponent T (U.lower ∩ T) a
  have inLower : C ⊆ U.lower ∩ T := p1218_lowerComponent_subset _ _ _
  obtain ⟨b, inC, degree⟩ := proposition1218_stageTwo_survivor_mark
    hpath hacyclic hreg htop hbottom subset noBottom terminal member
  have positive : 0 < (C ∩ M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)).card := by
    apply Finset.card_pos.mpr
    exact ⟨b, Finset.mem_inter.mpr ⟨inC,
      Finset.mem_filter.mpr ⟨inLower inC, degree⟩⟩⟩
  have marks : M.proposition1218StageTwoDegreeThree T C =
      C ∩ M.proposition1218StageTwoDegreeThree T (U.lower ∩ T) := by
    ext b
    simp only [p1218_mem_stageTwoDegreeThree, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, Finset.mem_inter.mp (inLower h.1), h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  have notOne : (M.proposition1218StageTwoDegreeThree T C).card ≠ 1 :=
    noSingle a (Finset.mem_inter.mpr ⟨inH, ha⟩)
  rw [marks] at notOne
  have two : 2 ≤ (C ∩ M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)).card := by
    omega
  obtain ⟨A, n, inComponent, selection⟩ :=
    proposition1218_stageTwo_component_initialSelection hpath hacyclic hreg htop hbottom
      (U := U.restrictTo T subset) noBottom terminal ha two
  refine ⟨A, n, ?_, selection⟩
  intro x hx
  have inC := inComponent hx
  exact Finset.mem_inter.mpr
    ⟨p1218_currentComponent_subset_largeCarrier subset inH inC,
      (Finset.mem_inter.mp (inLower inC)).2⟩

end Boltzmann.Molecule.RawIncidence
