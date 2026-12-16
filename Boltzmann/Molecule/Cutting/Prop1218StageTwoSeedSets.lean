module

public import Boltzmann.Molecule.Cutting.PostCutAdjacency

/-!
# Section 13.5: the actual current-state seed sets Z₀ and Z

Source: arXiv:2408.07818v3, printed page 167, Stages 2 and 3. The state
`S` and the lower carrier `L` are kept separate: degree is measured in `S`,
and components are formed inside `L` using bonds that survive in `S`.
The first seed set contains the degree-three atoms in components with at
least two such atoms. The second also includes the unique degree-three
atom of each one-mark component meeting `Y`.

Each additional seed is charged to an actual atom of `Y` in its component.
Two seeds charged to the same atom have the same component and hence are
equal, because that component has exactly one degree-three atom. This
constructs the injection used for the cardinal bound; component uniqueness
or a numerical counting certificate is not an input.

These are finite-set statements on the given current state. They assert
neither a terminal cutting execution nor the gain of Proposition 13.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Current degree-three atoms in the lower carrier. -/
noncomputable def proposition1218StageTwoDegreeThree (M : RawIncidence)
    (S L : Finset M.Atom) : Finset M.Atom := by
  classical
  exact L.filter fun a => M.degreeIn S a = 3

/-- A lower component for the actual bonds surviving in `S`. An anchor
outside `L` has an empty component, so the interface accepts any atom. -/
noncomputable def proposition1218StageTwoLowerComponent (M : RawIncidence)
    (S L : Finset M.Atom) (a : M.Atom) : Finset M.Atom := by
  classical
  exact L.filter fun b => ∃ ha : a ∈ L, ∃ hb : b ∈ L,
    M.PostCutSameComponentWithin S L ⟨b, hb⟩ ⟨a, ha⟩

/-- Literal membership in the current degree-three carrier. -/
theorem p1218_mem_stageTwoDegreeThree (S L : Finset M.Atom) (a : M.Atom) :
    a ∈ M.proposition1218StageTwoDegreeThree S L ↔ a ∈ L ∧ M.degreeIn S a = 3 := by
  classical
  simp [proposition1218StageTwoDegreeThree]

/-- Every current degree-three seed is a lower atom. -/
theorem p1218_stageTwoDegreeThree_subset (S L : Finset M.Atom) :
    M.proposition1218StageTwoDegreeThree S L ⊆ L := by
  classical
  exact Finset.filter_subset _ _

/-- Membership records the two genuine lower atoms and their post-cut
component relation, without replacing it by ambient connectivity. -/
theorem p1218_mem_lowerComponent (S L : Finset M.Atom) (a b : M.Atom) :
    b ∈ M.proposition1218StageTwoLowerComponent S L a ↔
      ∃ ha : a ∈ L, ∃ hb : b ∈ L,
        M.PostCutSameComponentWithin S L ⟨b, hb⟩ ⟨a, ha⟩ := by
  classical
  constructor
  · intro member
    exact (Finset.mem_filter.mp member).2
  · rintro ⟨ha, hb, same⟩
    exact Finset.mem_filter.mpr ⟨hb, ha, hb, same⟩

/-- All atoms of a current lower component remain in the lower carrier. -/
theorem p1218_lowerComponent_subset (S L : Finset M.Atom) (a : M.Atom) :
    M.proposition1218StageTwoLowerComponent S L a ⊆ L := by
  classical
  exact Finset.filter_subset _ _

/-- A lower atom belongs to its own current component. -/
theorem p1218_lowerComponent_self {S L : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ L) : a ∈ M.proposition1218StageTwoLowerComponent S L a :=
  (p1218_mem_lowerComponent S L a a).mpr
    ⟨ha, ha, M.postCutSameComponentWithin_refl ⟨a, ha⟩⟩

/-- With both endpoint memberships supplied, the component predicate is
exactly the original post-cut equivalence relation. -/
theorem p1218_mem_lowerComponent_iff {S L : Finset M.Atom} {a b : M.Atom}
    (ha : a ∈ L) (hb : b ∈ L) :
    b ∈ M.proposition1218StageTwoLowerComponent S L a ↔
      M.PostCutSameComponentWithin S L ⟨b, hb⟩ ⟨a, ha⟩ := by
  constructor
  · intro member
    obtain ⟨_, _, same⟩ := (p1218_mem_lowerComponent S L a b).mp member
    exact same
  · intro same
    exact (p1218_mem_lowerComponent S L a b).mpr ⟨ha, hb, same⟩

/-- The arbitrary-anchor carrier agrees with the existing subtype-based
post-cut component whenever the anchor belongs to `L`. -/
theorem p1218_lowerComponent_eq_postCutComponent {S L : Finset M.Atom}
    {a : M.Atom} (ha : a ∈ L) :
    M.proposition1218StageTwoLowerComponent S L a =
      M.postCutComponentOfAtomIn S L ⟨a, ha⟩ := by
  classical
  ext b
  rw [p1218_mem_lowerComponent, M.mem_postCutComponentOfAtomIn]
  exact ⟨fun ⟨_, hb, same⟩ => ⟨hb, same⟩,
    fun ⟨hb, same⟩ => ⟨ha, hb, same⟩⟩

/-- Membership in current components is symmetric. -/
theorem p1218_mem_lowerComponent_comm (S L : Finset M.Atom) (a b : M.Atom) :
    b ∈ M.proposition1218StageTwoLowerComponent S L a ↔
      a ∈ M.proposition1218StageTwoLowerComponent S L b := by
  rw [p1218_mem_lowerComponent, p1218_mem_lowerComponent]
  exact ⟨fun ⟨ha, hb, same⟩ => ⟨hb, ha, M.postCutSameComponentWithin_symm same⟩,
    fun ⟨hb, ha, same⟩ => ⟨ha, hb, M.postCutSameComponentWithin_symm same⟩⟩

/-- Moving the anchor to an atom of its component leaves the exact
component carrier unchanged. -/
theorem p1218_lowerComponent_eq_of_mem {S L : Finset M.Atom} {a b : M.Atom}
    (member : b ∈ M.proposition1218StageTwoLowerComponent S L a) :
    M.proposition1218StageTwoLowerComponent S L b =
      M.proposition1218StageTwoLowerComponent S L a := by
  classical
  obtain ⟨ha, hb, sameBA⟩ := (p1218_mem_lowerComponent S L a b).mp member
  ext c
  constructor
  · intro hc
    obtain ⟨_, hcL, sameCB⟩ := (p1218_mem_lowerComponent S L b c).mp hc
    exact (p1218_mem_lowerComponent S L a c).mpr
      ⟨ha, hcL, M.postCutSameComponentWithin_trans sameCB sameBA⟩
  · intro hc
    obtain ⟨_, hcL, sameCA⟩ := (p1218_mem_lowerComponent S L a c).mp hc
    exact (p1218_mem_lowerComponent S L b c).mpr
      ⟨hb, hcL, M.postCutSameComponentWithin_trans sameCA
        (M.postCutSameComponentWithin_symm sameBA)⟩

/-- Two current components with an actual common atom are equal. -/
theorem p1218_lowerComponent_eq_of_overlap {S L : Finset M.Atom} {a b c : M.Atom}
    (left : c ∈ M.proposition1218StageTwoLowerComponent S L a)
    (right : c ∈ M.proposition1218StageTwoLowerComponent S L b) :
    M.proposition1218StageTwoLowerComponent S L a =
      M.proposition1218StageTwoLowerComponent S L b :=
  (p1218_lowerComponent_eq_of_mem left).symm.trans
    (p1218_lowerComponent_eq_of_mem right)

/-- Stage 2's degree-three atoms in components containing at least two
current degree-three atoms. -/
noncomputable def proposition1218StageTwoZ0 (M : RawIncidence)
    (S L : Finset M.Atom) : Finset M.Atom := by
  classical
  exact (M.proposition1218StageTwoDegreeThree S L).filter fun a =>
    2 ≤ (M.proposition1218StageTwoLowerComponent S L a ∩
      M.proposition1218StageTwoDegreeThree S L).card

/-- Stage 3 adds the unique degree-three atom of every one-mark component
that contains an atom of the actual set `Y`. -/
noncomputable def proposition1218StageTwoZ (M : RawIncidence)
    (S L Y : Finset M.Atom) : Finset M.Atom := by
  classical
  exact M.proposition1218StageTwoZ0 S L ∪
    (M.proposition1218StageTwoDegreeThree S L).filter fun a =>
      (M.proposition1218StageTwoLowerComponent S L a ∩
        M.proposition1218StageTwoDegreeThree S L).card = 1 ∧
      (M.proposition1218StageTwoLowerComponent S L a ∩ Y).Nonempty

/-- Literal membership in `Z₀`, with degree measured in the original
displayed current state `S`. -/
theorem p1218_mem_stageTwoZ0 (S L : Finset M.Atom) (a : M.Atom) :
    a ∈ M.proposition1218StageTwoZ0 S L ↔
      a ∈ M.proposition1218StageTwoDegreeThree S L ∧
      2 ≤ (M.proposition1218StageTwoLowerComponent S L a ∩
        M.proposition1218StageTwoDegreeThree S L).card := by
  classical
  simp [proposition1218StageTwoZ0]

/-- Literal membership in `Z` separates the original seeds from the
one-mark components meeting `Y`. -/
theorem p1218_mem_stageTwoZ (S L Y : Finset M.Atom) (a : M.Atom) :
    a ∈ M.proposition1218StageTwoZ S L Y ↔
      a ∈ M.proposition1218StageTwoZ0 S L ∨
      (a ∈ M.proposition1218StageTwoDegreeThree S L ∧
        (M.proposition1218StageTwoLowerComponent S L a ∩
          M.proposition1218StageTwoDegreeThree S L).card = 1 ∧
        (M.proposition1218StageTwoLowerComponent S L a ∩ Y).Nonempty) := by
  classical
  simp [proposition1218StageTwoZ]

/-- The original multi-mark seeds are current degree-three lower atoms. -/
theorem p1218_stageTwoZ0_subset_degreeThree (S L : Finset M.Atom) :
    M.proposition1218StageTwoZ0 S L ⊆ M.proposition1218StageTwoDegreeThree S L := by
  classical
  exact Finset.filter_subset _ _

/-- Stage 3 retains every Stage 2 seed. -/
theorem p1218_stageTwoZ0_subset_Z (S L Y : Finset M.Atom) :
    M.proposition1218StageTwoZ0 S L ⊆ M.proposition1218StageTwoZ S L Y := by
  classical
  exact Finset.subset_union_left

/-- Every selected seed has degree three in the same current state. -/
theorem p1218_stageTwoZ_subset_degreeThree (S L Y : Finset M.Atom) :
    M.proposition1218StageTwoZ S L Y ⊆ M.proposition1218StageTwoDegreeThree S L := by
  intro a member
  rcases (p1218_mem_stageTwoZ S L Y a).mp member with old | extra
  · exact p1218_stageTwoZ0_subset_degreeThree S L old
  · exact extra.1

/-- The added seeds are exactly the one-mark components meeting `Y`.
Such a component cannot also satisfy the two-mark condition of `Z₀`. -/
theorem p1218_mem_stageTwo_Z_sdiff_Z0 (S L Y : Finset M.Atom) (a : M.Atom) :
    a ∈ M.proposition1218StageTwoZ S L Y \ M.proposition1218StageTwoZ0 S L ↔
      a ∈ M.proposition1218StageTwoDegreeThree S L ∧
      (M.proposition1218StageTwoLowerComponent S L a ∩
        M.proposition1218StageTwoDegreeThree S L).card = 1 ∧
      (M.proposition1218StageTwoLowerComponent S L a ∩ Y).Nonempty := by
  classical
  constructor
  · intro member
    obtain ⟨selected, notOld⟩ := Finset.mem_sdiff.mp member
    exact ((p1218_mem_stageTwoZ S L Y a).mp selected).resolve_left notOld
  · intro extra
    refine Finset.mem_sdiff.mpr
      ⟨(p1218_mem_stageTwoZ S L Y a).mpr (Or.inr extra), ?_⟩
    intro old
    have two := ((p1218_mem_stageTwoZ0 S L a).mp old).2
    rw [extra.2.1] at two
    omega

/-- Every added seed chooses an actual `Y` atom in its own component.
Equal chosen atoms force equal components, and their one-mark property
then forces equal seeds. This is the source's actual cardinal charge. -/
theorem proposition1218_stageTwo_Z_sdiff_Z0_card_le (S L Y : Finset M.Atom) :
    (M.proposition1218StageTwoZ S L Y \ M.proposition1218StageTwoZ0 S L).card ≤
      Y.card := by
  classical
  let extra := M.proposition1218StageTwoZ S L Y \ M.proposition1218StageTwoZ0 S L
  have spec (a : ↥extra) := (p1218_mem_stageTwo_Z_sdiff_Z0 S L Y a.1).mp a.2
  have witness (a : ↥extra) :
      ∃ y : M.Atom, y ∈ Y ∧ y ∈ M.proposition1218StageTwoLowerComponent S L a.1 := by
    obtain ⟨y, member⟩ := (spec a).2.2
    exact ⟨y, (Finset.mem_inter.mp member).2, (Finset.mem_inter.mp member).1⟩
  let chosen (a : ↥extra) : M.Atom := Classical.choose (witness a)
  have chosenSpec (a : ↥extra) :
      chosen a ∈ Y ∧ chosen a ∈ M.proposition1218StageTwoLowerComponent S L a.1 :=
    Classical.choose_spec (witness a)
  let charge : ↥extra → ↥Y := fun a => ⟨chosen a, (chosenSpec a).1⟩
  have injective : Function.Injective charge := by
    intro a b equal
    have chosenEqual : chosen a = chosen b := congrArg Subtype.val equal
    have shared : chosen a ∈ M.proposition1218StageTwoLowerComponent S L b.1 := by
      rw [chosenEqual]
      exact (chosenSpec b).2
    have components := p1218_lowerComponent_eq_of_overlap (chosenSpec a).2 shared
    have aLower := p1218_stageTwoDegreeThree_subset S L (spec a).1
    have bLower := p1218_stageTwoDegreeThree_subset S L (spec b).1
    have aMarked : a.1 ∈ M.proposition1218StageTwoLowerComponent S L a.1 ∩
        M.proposition1218StageTwoDegreeThree S L :=
      Finset.mem_inter.mpr ⟨p1218_lowerComponent_self aLower, (spec a).1⟩
    have bMarked : b.1 ∈ M.proposition1218StageTwoLowerComponent S L a.1 ∩
        M.proposition1218StageTwoDegreeThree S L := by
      rw [components]
      exact Finset.mem_inter.mpr ⟨p1218_lowerComponent_self bLower, (spec b).1⟩
    apply Subtype.ext
    exact Finset.card_le_one.mp (le_of_eq (spec a).2.1) a.1 aMarked b.1 bMarked
  exact Finset.card_le_card_of_injective injective

end Boltzmann.Molecule.RawIncidence
