module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveCarrier

/-!
# The first actual two-mark region for Stage 5's 3COMPUP

The existing finite DAG selection is applied in the downward direction.
The branching budget is derived from actual bottom ports: a degree-three
atom has at most one live bottom port under the C-top condition, including
O-atoms by their regular serial geometry. The resulting connected region
contains exactly two marks and is closed under current surviving children.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Live children use distinct bottom ports; at a degree-three atom the
proved live-port uniqueness reserves one unit of its two-port budget. -/
theorem p1218_liveChildren_mark_card_le_two
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (C : Finset M.Atom)
    {S : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    {n : M.Atom} (alive : n ∈ S) :
    (C.filter (M.proposition1218LiveParent S n)).card +
      (if M.degreeIn S n = 3 then 1 else 0) ≤ 2 := by
  classical
  let children := C.filter (M.proposition1218LiveParent S n)
  have ports (a : ↥children) : ∃ p : M.Port,
      M.portAtom p = n ∧ M.portSide p = .bottom ∧ M.LivePortIn S p ∧
        M.EdgeAtAtomOnSide a.val .top (M.portEdge p) := by
    obtain ⟨e, intact, via⟩ := (Finset.mem_filter.mp a.property).2
    obtain ⟨p, owner, side, edge⟩ := M.exists_port_of_edgeAtAtomOnSide via.2.1
    refine ⟨p, owner, side, ?_, ?_⟩
    · refine ⟨edge.symm ▸ intact, a.val, ?_, ?_⟩
      · exact edge.symm ▸ (M.r106_mem_segmentAtoms_of_parentVia via).2
      · rw [owner]
        exact (acyclic.parent_ne ⟨e, via⟩).symm
    · exact edge.symm ▸ via.2.2
  let f (a : ↥children) : M.Port := Classical.choose (ports a)
  have spec (a : ↥children) := Classical.choose_spec (ports a)
  have injective : Function.Injective f := by
    intro a b equal
    apply Subtype.ext
    have second : M.EdgeAtAtomOnSide b.val .top (M.portEdge (f b)) := (spec b).2.2.2
    rw [← equal] at second
    exact path.eq_atom_of_edgeAtAtomOnSide (spec a).2.2.2 second
  by_cases three : M.degreeIn S n = 3
  · have unique : children.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have equal : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
        apply M.livePortIn_unique_on_side path regular top bottom alive three
          (side := .bottom) ?_ (spec ⟨a, ha⟩).1 (spec ⟨a, ha⟩).2.1
          (spec ⟨a, ha⟩).2.2.1 (spec ⟨b, hb⟩).1 (spec ⟨b, hb⟩).2.1
          (spec ⟨b, hb⟩).2.2.1
        intro kind p owner otherSide
        have side : M.portSide p = .top := by
          cases h : M.portSide p with
          | top => rfl
          | bottom => exact False.elim (otherSide h)
        exact noTop p (owner ▸ alive) (owner ▸ kind) side
      exact congrArg Subtype.val (injective equal)
    simpa only [ite_eq_left three] using (show children.card + 1 ≤ 2 by omega)
  · have member (a : ↥children) : f a ∈ M.bottomPortsAt n :=
      (M.mem_bottomPortsAt n (f a)).mpr ⟨(spec a).1, (spec a).2.1⟩
    have count := Fintype.card_le_of_injective
      (fun a : ↥children => (⟨f a, member a⟩ : ↥(M.bottomPortsAt n)))
      (fun _ _ equal => injective (congrArg Subtype.val equal))
    simp only [Fintype.card_coe, M.card_bottomPortsAt bottom n] at count
    simpa only [ite_eq_right three, Nat.add_zero] using count

/-- Definition 13.6's first region selection in the actual UP direction.
Connectivity and child closure both use surviving bonds in the same state,
and the branching budget is proved from ports rather than assumed. -/
theorem p1218_stageFive_component_select
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom}
    (noTop : M.NoCTopFixedEndIn S S) {a : M.Atom} (alive : a ∈ S)
    (twoMarks : 2 ≤ (M.proposition1218StageTwoLowerComponent S S a ∩
      M.proposition1218StageTwoDegreeThree S S).card) :
    ∃ A : Finset M.Atom,
      A ⊆ M.proposition1218StageTwoLowerComponent S S a ∧
      (∀ x y : M.AtomIn A, M.PostCutSameComponentWithin S A x y) ∧
      (∀ x ∈ A, ∀ y ∈ S, M.proposition1218LiveParent S x y → y ∈ A) ∧
      (A ∩ M.proposition1218StageTwoDegreeThree S S).card = 2 := by
  classical
  let C := M.proposition1218StageTwoLowerComponent S S a
  letI : DecidableEq (M.AtomIn C) := Classical.decEq _
  let r : M.AtomIn C → M.AtomIn C → Prop := fun x y =>
    M.proposition1218LiveParent S x.val y.val
  let marks := Finset.univ.filter fun x : M.AtomIn C => M.degreeIn S x.val = 3
  have inside : C ⊆ S := p1218_lowerComponent_subset S S a
  have marksImage : marks.image Subtype.val = C ∩ M.proposition1218StageTwoDegreeThree S S := by
    ext x
    constructor
    · intro member
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp member
      exact Finset.mem_inter.mpr ⟨b.property,
        (p1218_mem_stageTwoDegreeThree S S b.val).mpr
          ⟨inside b.property, (Finset.mem_filter.mp hb).2⟩⟩
    · intro member
      obtain ⟨inC, marked⟩ := Finset.mem_inter.mp member
      exact Finset.mem_image.mpr ⟨⟨x, inC⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp marked).2⟩, rfl⟩
  have marksCard : marks.card = (C ∩ M.proposition1218StageTwoDegreeThree S S).card := by
    rw [← marksImage, Finset.card_image_of_injective _ Subtype.val_injective]
  have acyclicR (x : M.AtomIn C) : ¬ Relation.TransGen r x x := by
    have mapped {u v : M.AtomIn C} (chain : Relation.TransGen r u v) :
        Relation.TransGen M.Parent u.val v.val := by
      induction chain with
      | single edge => exact Relation.TransGen.single (M.p1218_parent_of_liveParent edge)
      | tail _ edge ih => exact ih.tail (M.p1218_parent_of_liveParent edge)
    exact fun cycle => acyclic x.val (mapped cycle)
  have connectedR (x y : M.AtomIn C) : Relation.EqvGen r x y := by
    have connected := p1218_lowerComponent_preconnected alive x y
    induction connected with
    | rel u v adjacent =>
        rcases (M.p1218_postCutBondAdjacent_iff_liveParent S _ _).mp adjacent with forward | backward
        · exact Relation.EqvGen.rel _ _ forward
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ backward)
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have branch (x : M.AtomIn C) :
      (FiniteMarkedSelection.successors r x).card + (if x ∈ marks then 1 else 0) ≤ 2 := by
    have image : (FiniteMarkedSelection.successors r x).image Subtype.val =
        C.filter (M.proposition1218LiveParent S x.val) := by
      ext y
      constructor
      · intro member
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp member
        exact Finset.mem_filter.mpr ⟨b.property, (FiniteMarkedSelection.mem_successors (r := r) x b).mp hb⟩
      · intro member
        obtain ⟨inC, edge⟩ := Finset.mem_filter.mp member
        exact Finset.mem_image.mpr ⟨⟨y, inC⟩,
          (FiniteMarkedSelection.mem_successors (r := r) x ⟨y, inC⟩).mpr edge, rfl⟩
    have bound := p1218_liveChildren_mark_card_le_two path acyclic regular top bottom C noTop
      (inside x.property)
    rw [← image, Finset.card_image_of_injective _ Subtype.val_injective] at bound
    simpa only [marks, Finset.mem_filter, Finset.mem_univ, true_and] using bound
  obtain ⟨B, closed, connected, two⟩ := FiniteMarkedSelection.exists_two_marked_closed r
    acyclicR marks connectedR (marksCard.symm ▸ twoMarks) branch
  let A := B.image Subtype.val
  have inComponent : A ⊆ C := by
    intro x member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
    exact b.property
  refine ⟨A, inComponent, ?_, ?_, ?_⟩
  · have lift (x y : ↥B)
        (chain : Relation.EqvGen (fun u v : ↥B => r u.val v.val) x y) :
        M.PostCutSameComponentWithin S A
          ⟨x.val.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
          ⟨y.val.val, Finset.mem_image.mpr ⟨y.val, y.property, rfl⟩⟩ := by
      induction chain with
      | rel u v edge =>
          exact M.postCutSameComponentWithin_rel _ _
            ((M.p1218_postCutBondAdjacent_iff_liveParent S _ _).mpr (Or.inl edge))
      | refl x => exact M.postCutSameComponentWithin_refl _
      | symm _ _ _ ih => exact M.postCutSameComponentWithin_symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact M.postCutSameComponentWithin_trans ih₁ ih₂
    intro x y
    obtain ⟨u, hu, ux⟩ := Finset.mem_image.mp x.property
    obtain ⟨v, hv, vy⟩ := Finset.mem_image.mp y.property
    simpa only [ux, vy] using lift ⟨u, hu⟩ ⟨v, hv⟩ (connected ⟨u, hu⟩ ⟨v, hv⟩)
  · intro x member y yAlive child
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp member
    have yu : y ∈ M.proposition1218StageTwoLowerComponent S S u.val :=
      (p1218_mem_lowerComponent_iff (inside u.property) yAlive).mpr
        (M.postCutSameComponentWithin_rel _ _
          ((M.p1218_postCutBondAdjacent_iff_liveParent S _ _).mpr (Or.inr child)))
    have inC : y ∈ C := by rwa [p1218_lowerComponent_eq_of_mem u.property] at yu
    exact Finset.mem_image.mpr ⟨⟨y, inC⟩, closed u hu ⟨y, inC⟩ child, rfl⟩
  · have image : (B ∩ marks).image Subtype.val = A ∩ M.proposition1218StageTwoDegreeThree S S := by
      ext x
      constructor
      · intro member
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp member
        obtain ⟨inB, marked⟩ := Finset.mem_inter.mp hb
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨b, inB, rfl⟩,
          (p1218_mem_stageTwoDegreeThree S S b.val).mpr
            ⟨inside b.property, (Finset.mem_filter.mp marked).2⟩⟩
      · intro member
        obtain ⟨inA, marked⟩ := Finset.mem_inter.mp member
        obtain ⟨b, inB, rfl⟩ := Finset.mem_image.mp inA
        exact Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨inB,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp marked).2⟩⟩, rfl⟩
    rw [← image, Finset.card_image_of_injective _ Subtype.val_injective]
    exact two

end Boltzmann.Molecule.RawIncidence
