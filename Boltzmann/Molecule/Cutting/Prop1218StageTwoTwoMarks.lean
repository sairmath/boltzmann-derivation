module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSelectionGraph
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoLiveParents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoSeedCounts

/-!
# Section 13.5: actual two-mark regions and the initial live focus

Source: arXiv:2408.07818v3, printed pages 156--157, Lemma 13.5 and
Definition 13.6(1)--(2), with the direction reversed for 3COMPDN.
The selection below consumes an actual component of the fifth batch's
large lower carrier. It keeps whole-state degrees in `S`, surviving bonds
in `S`, and all ordinary path vertices in `L`. The finite graph's branching
budget is proved from the actual C/O ports, rather than supplied by the caller.

The resulting region is connected, contains exactly two degree-three atoms,
and contains every surviving parent within lower of any of its atoms. Here
no-top means this parent closure; it is distinct from a fixed-end condition.
A selected highest marked atom then has a live ancestor focus inside the
region, with every other focus atom of degree four. An ambient topological
order is used only to choose one permissible live-highest mark; live paths
and the focus are never replaced by ambient ancestor paths.

These are the actual first selections of the source algorithm. They do not
assert a restricted sweep, a pair count, or Proposition 13.7's gain. In
particular no assertion identifies the old ambient-order `DownStep` with
this live-order focus. A later sweep acts on the whole current state and
may choose a pair partner outside the fixed region; detaching that region
first would change the source operation. The endpoint-exact output bridge,
Lemma 13.4 boundary charge, later stages, and original obligation remain open.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A whole actual lower component is connected on its own carrier. -/
theorem p1218_lowerComponent_preconnected {S L : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ L) :
    ∀ x y : M.AtomIn (M.proposition1218StageTwoLowerComponent S L a),
      M.PostCutSameComponentWithin S
        (M.proposition1218StageTwoLowerComponent S L a) x y := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S L a
  have stay (x y : M.AtomIn L) (path : M.PostCutSameComponentWithin S L x y)
      (hx : x.1 ∈ C) : y.1 ∈ C := by
    have xa := (p1218_mem_lowerComponent_iff ha x.2).mp hx
    exact (p1218_mem_lowerComponent_iff ha y.2).mpr
      (M.postCutSameComponentWithin_trans (M.postCutSameComponentWithin_symm path) xa)
  have restrict (x y : M.AtomIn L) (path : M.PostCutSameComponentWithin S L x y) :
      ∀ (hx : x.1 ∈ C) (hy : y.1 ∈ C),
        M.PostCutSameComponentWithin S C ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    induction path with
    | rel x y adjacent =>
        intro hx hy
        exact M.postCutSameComponentWithin_rel _ _ adjacent
    | refl x =>
        intro hx hy
        exact M.postCutSameComponentWithin_refl _
    | symm x y _ ih =>
        intro hy hx
        exact M.postCutSameComponentWithin_symm (ih hx hy)
    | trans x y z xy _ ih₁ ih₂ =>
        intro hx hz
        have hy := stay x y xy hx
        exact M.postCutSameComponentWithin_trans (ih₁ hx hy) (ih₂ hy hz)
  intro x y
  have hxL := p1218_lowerComponent_subset S L a x.2
  have hyL := p1218_lowerComponent_subset S L a y.2
  have xa := (p1218_mem_lowerComponent_iff ha hxL).mp x.2
  have ya := (p1218_mem_lowerComponent_iff ha hyL).mp y.2
  exact restrict ⟨x.1, hxL⟩ ⟨y.1, hyL⟩
    (M.postCutSameComponentWithin_trans xa (M.postCutSameComponentWithin_symm ya)) x.2 y.2

/-- Reversing each surviving parent arrow does not change ordinary
connectivity, and keeps all path vertices in the same actual component. -/
theorem p1218_lowerComponent_liveParents_connected {S L : Finset M.Atom} {a : M.Atom}
    (ha : a ∈ L) :
    ∀ x y : M.AtomIn (M.proposition1218StageTwoLowerComponent S L a),
      Relation.EqvGen (fun u v => M.proposition1218LiveParent S v.1 u.1) x y := by
  intro x y
  have path := p1218_lowerComponent_preconnected ha x y
  induction path with
  | rel u v adjacent =>
      rcases (M.p1218_postCutBondAdjacent_iff_liveParent S _ _).mp adjacent with uv | vu
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ uv)
      · exact Relation.EqvGen.rel _ _ vu
  | refl u => exact Relation.EqvGen.refl u
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The actual reversed live-parent graph is acyclic on every carrier. -/
theorem p1218_liveParents_acyclic (hacyclic : M.ParentAcyclic)
    (S C : Finset M.Atom) :
    ∀ x : M.AtomIn C,
      ¬ Relation.TransGen (fun u v : M.AtomIn C =>
        M.proposition1218LiveParent S v.1 u.1) x x := by
  intro x cycle
  have ranked {u v : M.AtomIn C}
      (path : Relation.TransGen (fun x y : M.AtomIn C =>
        M.proposition1218LiveParent S y.1 x.1) u v) : M.Precedes u.1 v.1 := by
    induction path with
    | single edge => exact Relation.TransGen.single (M.p1218_parent_of_liveParent edge)
    | tail _ edge ih =>
        exact Relation.TransGen.trans
          (Relation.TransGen.single (M.p1218_parent_of_liveParent edge)) ih
  exact hacyclic x.1 (ranked cycle)

/-- Apply the finite DAG selection to one actual component. The two-mark
and closure conclusions are produced; only the component's source mark
lower bound is supplied, and the local port budget is proved internally. -/
theorem proposition1218_stageTwo_component_two_marks
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S L : Finset M.Atom}
    (hLS : L ⊆ S) (noBottom : M.NoCBottomFixedEndIn S L)
    {a : M.Atom} (ha : a ∈ L)
    (htwo : 2 ≤ (M.proposition1218StageTwoLowerComponent S L a ∩
      M.proposition1218StageTwoDegreeThree S L).card) :
    ∃ A : Finset M.Atom,
      A ⊆ M.proposition1218StageTwoLowerComponent S L a ∧
      (∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y) ∧
      (∀ x ∈ A, ∀ y ∈ L, M.proposition1218LiveParent S y x → y ∈ A) ∧
      (A ∩ M.proposition1218StageTwoDegreeThree S L).card = 2 := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S L a
  letI : DecidableEq (M.AtomIn C) := Classical.decEq _
  let r : M.AtomIn C → M.AtomIn C → Prop := fun x y =>
    M.proposition1218LiveParent S y.1 x.1
  let T : Finset (M.AtomIn C) := Finset.univ.filter fun x => M.degreeIn S x.1 = 3
  have hCL : C ⊆ L := p1218_lowerComponent_subset S L a
  have marksImage : T.image Subtype.val = C ∩ M.proposition1218StageTwoDegreeThree S L := by
    ext x
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, Finset.mem_filter.mpr ⟨hCL y.2, (Finset.mem_filter.mp hy).2⟩⟩
    · rintro ⟨hx, hthree⟩
      exact ⟨⟨x, hx⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hthree).2⟩, rfl⟩
  have marksCard : T.card = (C ∩ M.proposition1218StageTwoDegreeThree S L).card := by
    rw [← marksImage, Finset.card_image_of_injective _ Subtype.val_injective]
  have branch (x : M.AtomIn C) :
      (Finset.univ.filter fun y => r x y).card + (if x ∈ T then 1 else 0) ≤ 2 := by
    have parentImage : (Finset.univ.filter fun y : M.AtomIn C => r x y).image Subtype.val =
        M.proposition1218LiveParents S C x.1 := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact Finset.mem_filter.mpr ⟨z.2, (Finset.mem_filter.mp hz).2⟩
      · intro hy
        obtain ⟨hyC, parent⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y, hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, parent⟩, rfl⟩
    have count := M.p1218_liveParents_mark_card_le_two hpath hreg htop hbottom C
      hLS (hCL x.2) noBottom
    rw [← parentImage, Finset.card_image_of_injective _ Subtype.val_injective] at count
    simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using count
  have branchGeneric (x : M.AtomIn C) :
      (FiniteMarkedSelection.successors r x).card +
        (if x ∈ T then 1 else 0) ≤ 2 := by
    simpa only [FiniteMarkedSelection.successors] using branch x
  obtain ⟨B, closed, connected, two⟩ :=
    FiniteMarkedSelection.exists_two_marked_closed r
      (p1218_liveParents_acyclic hacyclic S C) T
      (p1218_lowerComponent_liveParents_connected ha) (marksCard.symm ▸ htwo)
      branchGeneric
  let A := B.image Subtype.val
  have hAC : A ⊆ C := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  refine ⟨A, hAC, ?_, ?_, ?_⟩
  · have lift (x y : ↥B)
        (path : Relation.EqvGen (fun u v : ↥B => r u.1 v.1) x y) :
        M.PostCutSameComponentWithin S A
          ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
          ⟨y.1.1, Finset.mem_image.mpr ⟨y.1, y.2, rfl⟩⟩ := by
      induction path with
      | rel u v adjacent =>
          apply M.postCutSameComponentWithin_rel
          exact (M.p1218_postCutBondAdjacent_iff_liveParent S _ _).mpr (Or.inr adjacent)
      | refl u => exact M.postCutSameComponentWithin_refl _
      | symm _ _ _ ih => exact M.postCutSameComponentWithin_symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact M.postCutSameComponentWithin_trans ih₁ ih₂
    intro x y
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp x.2
    obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp y.2
    simpa only [hux, hvy] using lift ⟨u, hu⟩ ⟨v, hv⟩ (connected ⟨u, hu⟩ ⟨v, hv⟩)
  · intro x hx y hy parent
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have yu : y ∈ M.proposition1218StageTwoLowerComponent S L u.1 :=
      (p1218_mem_lowerComponent_iff (hCL u.2) hy).mpr
        (M.postCutSameComponentWithin_rel _ _
          ((M.p1218_postCutBondAdjacent_iff_liveParent S _ _).mpr (Or.inl parent)))
    have hyC : y ∈ C := by
      rwa [p1218_lowerComponent_eq_of_mem u.2] at yu
    exact Finset.mem_image.mpr ⟨⟨y, hyC⟩, closed u hu ⟨y, hyC⟩ parent, rfl⟩
  · have image : (B ∩ T).image Subtype.val =
        A ∩ M.proposition1218StageTwoDegreeThree S L := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hyB, hyT⟩ := Finset.mem_inter.mp hy
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y, hyB, rfl⟩,
          Finset.mem_filter.mpr ⟨hCL y.2, (Finset.mem_filter.mp hyT).2⟩⟩
      · intro hx
        obtain ⟨hxA, hxG⟩ := Finset.mem_inter.mp hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxA
        exact Finset.mem_image.mpr ⟨y, Finset.mem_inter.mpr ⟨hy,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxG).2⟩⟩, rfl⟩
    rw [← image, Finset.card_image_of_injective _ Subtype.val_injective]
    exact two

/-- The actual two-mark region selected in the large source carrier. -/
structure proposition1218StageTwoTwoMarkRegion (M : RawIncidence)
    (U : M.proposition1217UD) (A : Finset M.Atom) : Prop where
  subsetLarge : A ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower
  connected : ∀ x y : M.AtomIn A, M.PostCutSameComponentWithin U.state A x y
  parentClosed : ∀ x ∈ A, ∀ y ∈ U.lower,
    M.proposition1218LiveParent U.state y x → y ∈ A
  twoMarks : (A ∩ M.proposition1218StageTwoDegreeThree U.state U.lower).card = 2

/-- Each actual component in the large carrier produces a permitted source
region, without a caller-supplied branching budget or selected-set witness. -/
theorem proposition1218_stageTwo_large_component_select
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {a : M.Atom} (ha : a ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    ∃ A : Finset M.Atom,
      A ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a ∧
      M.proposition1218StageTwoTwoMarkRegion U A := by
  have lower := p1218_componentHull_subset U.state U.lower _ ha
  obtain ⟨A, subset, connected, closed, two⟩ :=
    proposition1218_stageTwo_component_two_marks hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U) canonical.2.2 lower
      (p1218_largeCarrier_component_marks ha)
  exact ⟨A, subset, subset.trans (p1218_lowerComponent_subset_componentHull ha),
    connected, closed, two⟩

/-- One upward step along a surviving bond, with both endpoints in lower. -/
def proposition1218StageTwoLiveUp (M : RawIncidence) (S L : Finset M.Atom)
    (a b : M.Atom) : Prop :=
  a ∈ L ∧ b ∈ L ∧ M.proposition1218LiveParent S b a

/-- The source focus of a selected anchor, using actual surviving paths
inside lower rather than ambient ancestor paths across broken segments. -/
noncomputable def proposition1218StageTwoLiveFocus (M : RawIncidence)
    (S L : Finset M.Atom) (n : M.Atom) : Finset M.Atom := by
  classical
  exact L.filter fun m => Relation.ReflTransGen (M.proposition1218StageTwoLiveUp S L) n m

/-- A strict live upward path is ranked by the original acyclic parent
order. Only this one-way inclusion is used to choose a permissible anchor. -/
theorem p1218_precedes_of_liveUp {S L : Finset M.Atom} {a b : M.Atom}
    (path : Relation.TransGen (M.proposition1218StageTwoLiveUp S L) a b) :
    M.Precedes a b := by
  induction path with
  | single edge => exact Relation.TransGen.single (M.p1218_parent_of_liveParent edge.2.2)
  | tail _ edge ih =>
      exact Relation.TransGen.trans
        (Relation.TransGen.single (M.p1218_parent_of_liveParent edge.2.2)) ih

/-- The selected region contains the whole live focus of each of its atoms. -/
theorem p1218_liveFocus_subset_region {U : M.proposition1217UD} {A : Finset M.Atom}
    (region : M.proposition1218StageTwoTwoMarkRegion U A) {n : M.Atom} (hn : n ∈ A) :
    M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A := by
  classical
  intro m hm
  have path := (Finset.mem_filter.mp hm).2
  clear hm
  induction path with
  | refl => exact hn
  | tail _ step ih => exact region.parentClosed _ ih _ step.2.1 step.2.2

/-- An actual anchor and its whole live focus are produced from the selected
region. All other focus atoms are four-degree, providing the initial local
MONO fixed-end conditions without asserting a legal native DOWN step. -/
theorem proposition1218_stageTwo_region_anchor
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A : Finset M.Atom} (region : M.proposition1218StageTwoTwoMarkRegion U A) :
    ∃ n : M.Atom, n ∈ A ∧ M.degreeIn U.state n = 3 ∧
      n ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A ∧
      (∀ m ∈ A, M.degreeIn U.state m = 3 →
        ¬ Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) n m) ∧
      (∀ m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n},
        M.degreeIn U.state m = 4) ∧
      M.NoCTopFixedEndIn U.state
        (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n}) ∧
      M.NoCBottomFixedEndIn U.state
        (U.lower \ (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n})) := by
  classical
  have hAL : A ⊆ U.lower := region.subsetLarge.trans
    (p1218_componentHull_subset U.state U.lower _)
  have nonempty : (A ∩ M.proposition1218StageTwoDegreeThree U.state U.lower).Nonempty := by
    apply Finset.card_pos.mp
    rw [region.twoMarks]
    decide
  obtain ⟨n, highest⟩ := M.exists_isHighestIn hacyclic nonempty
  obtain ⟨hnA, hnG⟩ := Finset.mem_inter.mp highest.1
  have hnThree := (Finset.mem_filter.mp hnG).2
  have focusSubset := p1218_liveFocus_subset_region region hnA
  have four : ∀ m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n},
      M.degreeIn U.state m = 4 := by
    intro m hm
    obtain ⟨hmF, hmn⟩ := Finset.mem_sdiff.mp hm
    have hmL := (Finset.mem_filter.mp hmF).1
    have path := (Finset.mem_filter.mp hmF).2
    have strict : Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) n m :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp path).resolve_left
        (fun eq => hmn (Finset.mem_singleton.mpr eq))
    have notThree : M.degreeIn U.state m ≠ 3 := by
      intro three
      exact highest.2 m (Finset.mem_inter.mpr ⟨focusSubset hmF,
        Finset.mem_filter.mpr ⟨hmL, three⟩⟩) (p1218_precedes_of_liveUp strict)
    have lower := proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom canonical hmL
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state m
    omega
  refine ⟨n, hnA, hnThree, Finset.mem_filter.mpr
    ⟨hAL hnA, Relation.ReflTransGen.refl⟩, focusSubset, ?_, four, ?_,
    canonical.2.2.mono Finset.sdiff_subset⟩
  · intro m hm three path
    exact highest.2 m (Finset.mem_inter.mpr ⟨hm,
      Finset.mem_filter.mpr ⟨hAL hm, three⟩⟩) (p1218_precedes_of_liveUp path)
  · intro p hp _ _ fixed
    have degree := four _ hp
    have total := M.degreeIn_add_card_fixedPortsIn htop hbottom U.state (M.portAtom p)
    have empty : M.fixedPortsIn U.state (M.portAtom p) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have member := (M.mem_fixedPortsIn U.state (M.portAtom p) p).mpr ⟨rfl, fixed⟩
    rw [empty] at member
    exact Finset.notMem_empty p member

/-- The concrete initial selections of the dual Definition 13.6. This is
an output proposition proved below, not a selection certificate input. -/
structure proposition1218StageTwoInitialSelection (M : RawIncidence)
    (U : M.proposition1217UD) (A : Finset M.Atom) (n : M.Atom) : Prop where
  region : M.proposition1218StageTwoTwoMarkRegion U A
  anchor_mem : n ∈ A
  anchor_degree : M.degreeIn U.state n = 3
  anchor_focus : n ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n
  focus_subset : M.proposition1218StageTwoLiveFocus U.state U.lower n ⊆ A
  live_highest : ∀ m ∈ A, M.degreeIn U.state m = 3 →
    ¬ Relation.TransGen (M.proposition1218StageTwoLiveUp U.state U.lower) n m
  others_four : ∀ m ∈ M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n},
    M.degreeIn U.state m = 4
  focus_noTop : M.NoCTopFixedEndIn U.state
    (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n})
  outside_noBottom : M.NoCBottomFixedEndIn U.state
    (U.lower \ (M.proposition1218StageTwoLiveFocus U.state U.lower n \ {n}))

/-- Construct both source choices on any specified large-carrier component.
The source component membership supplies the necessary nonempty premise. -/
theorem proposition1218_stageTwo_initialSelection_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {a : M.Atom} (ha : a ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    ∃ (A : Finset M.Atom) (n : M.Atom),
      A ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a ∧
      M.proposition1218StageTwoInitialSelection U A n := by
  obtain ⟨A, subset, region⟩ := proposition1218_stageTwo_large_component_select
    hpath hacyclic hreg htop hbottom canonical ha
  obtain ⟨n, member, degree, focus, focusSubset, highest, four, noTop, noBottom⟩ :=
    proposition1218_stageTwo_region_anchor hpath hacyclic hreg htop hbottom canonical region
  exact ⟨A, n, subset, region, member, degree, focus, focusSubset, highest, four, noTop, noBottom⟩

/-- Nonempty Z0 supplies an actual large component and hence the initial
source choices. No positivity is inferred from an unrestricted real threshold. -/
theorem proposition1218_stageTwo_initialSelection_of_Z0_nonempty
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (nonempty : (M.proposition1218StageTwoZ0 U.state U.lower).Nonempty) :
    ∃ (A : Finset M.Atom) (n : M.Atom), M.proposition1218StageTwoInitialSelection U A n := by
  obtain ⟨a, ha⟩ := nonempty
  have subset : M.proposition1218StageTwoZ0 U.state U.lower ⊆ U.lower := by
    intro b hb
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
  have large : a ∈ M.proposition1218StageTwoLargeCarrier U.state U.lower :=
    p1218_subset_componentHull subset ha
  obtain ⟨A, n, _, selection⟩ := proposition1218_stageTwo_initialSelection_exists
    hpath hacyclic hreg htop hbottom canonical large
  exact ⟨A, n, selection⟩

/-- One Stage 1 R,V supplies its original statistics and the actual first
two 3COMPDN choices whenever its Z0 is nonempty. Neither a second state nor
a selected region, focus inclusion, or local numerical budget is assumed. -/
theorem proposition1218_stageOne_exists_source_two_mark_selection
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      ((M.proposition1218StageTwoZ0 V.state V.lower).Nonempty →
        ∃ (A : Finset M.Atom) (n : M.Atom), M.proposition1218StageTwoInitialSelection V A n) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics⟩ :=
    proposition1218_stageOne_exists_source_seedStatistics hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  exact ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, fun nonempty =>
      proposition1218_stageTwo_initialSelection_of_Z0_nonempty
        hpath hacyclic hreg htop hbottom canonical nonempty⟩

end Boltzmann.Molecule.RawIncidence
