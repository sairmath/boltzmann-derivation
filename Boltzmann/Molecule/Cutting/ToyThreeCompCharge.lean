module

public import Boltzmann.Molecule.Cutting.ToyThreeCompGain

/-!
# Section 11: actual attachment maps for the component charge

Locked source: arXiv:2408.07818v3, printed page 117, equation (11.12).
Degree-three components meeting the selected region are charged to their
actual marked atoms. The other components are charged through actual boundary
parents and top ports of their children in the region. Thus each child can
receive at most two component charges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Distinct parents reaching a selected child carrier inject into its actual
top ports; this proves the capacity two bound without collapsing bonds. -/
theorem toy_parent_family_card_le_two_mul_children (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {P T : Finset M.Atom} (hreaches : ∀ q ∈ P, ∃ a ∈ T, M.Parent q a) :
    P.card ≤ 2 * T.card := by
  classical
  have hwitness (q : ↥P) : ∃ p : M.Port, M.portAtom p ∈ T ∧
      M.portSide p = .top ∧ M.EdgeAtAtomOnSide q.1 .bottom (M.portEdge p) := by
    obtain ⟨a, ha, e, _, hbottom, htopEdge⟩ := hreaches q.1 q.2
    obtain ⟨p, hpa, hps, hpe⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp htopEdge
    exact ⟨p, hpa ▸ ha, hps, hpe ▸ hbottom⟩
  let f (q : ↥P) := Classical.choose (hwitness q)
  have hf (q : ↥P) := Classical.choose_spec (hwitness q)
  let ports := T.biUnion M.topPortsAt
  have hmem (q : ↥P) : f q ∈ ports :=
    Finset.mem_biUnion.mpr ⟨M.portAtom (f q), (hf q).1,
      (M.mem_topPortsAt _ _).mpr ⟨rfl, (hf q).2.1⟩⟩
  have hinj : Function.Injective f := by
    intro q r heq
    apply Subtype.ext
    have hright : M.EdgeAtAtomOnSide r.1 .bottom (M.portEdge (f r)) := (hf r).2.2
    rw [← heq] at hright
    exact hpath.eq_atom_of_edgeAtAtomOnSide (hf q).2.2 hright
  have hcard : P.card ≤ ports.card := by
    have h := Fintype.card_le_of_injective
      (fun q : ↥P => (⟨f q, hmem q⟩ : ↥ports))
      (fun _ _ heq => hinj (congrArg Subtype.val heq))
    simpa only [Fintype.card_coe] using h
  have hunion : ports.card ≤ ∑ a ∈ T, (M.topPortsAt a).card := Finset.card_biUnion_le
  have hsum : (∑ a ∈ T, (M.topPortsAt a).card) = 2 * T.card := by
    simp only [M.card_topPortsAt htop, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- Old degree-three atoms on the actual boundary of the selected region. -/
noncomputable def toyThreeBoundaryAtoms (M : RawIncidence) (S A : Finset M.Atom) :
    Finset M.Atom := M.toyBoundaryAtoms S A ∩ M.toyDegreeThreeAtoms S

/-- Children in the selected region to which old marked boundary parents
attach. These are the actual `n(m)` in the charge argument. -/
noncomputable def toyThreeAttachmentAtoms (M : RawIncidence) (S A : Finset M.Atom) :
    Finset M.Atom := A.filter fun a => ∃ q ∈ M.toyThreeBoundaryAtoms S A, M.Parent q a

/-- No-bottom closure orients every boundary edge into the selected region. -/
theorem toyThreeBoundary_parent_in_attachment (M : RawIncidence)
    {S A : Finset M.Atom} (hbottom : M.ToyNoBottomIn S A)
    {q : M.Atom} (hq : q ∈ M.toyThreeBoundaryAtoms S A) :
    ∃ a ∈ M.toyThreeAttachmentAtoms S A, M.Parent q a := by
  obtain ⟨hqboundary, _⟩ := Finset.mem_inter.mp hq
  obtain ⟨hqoutside, a, ha, hadj⟩ := Finset.mem_filter.mp hqboundary
  have hparent : M.Parent q a := by
    rcases hadj with hforward | hreverse
    · exact False.elim ((Finset.mem_sdiff.mp hqoutside).2
        (hbottom.2 a ha q (Finset.mem_sdiff.mp hqoutside).1 hforward))
    · exact hreverse
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, q, hq, hparent⟩, hparent⟩

/-- Each selected-region child receives at most two marked boundary atoms,
proved by their distinct original top-port incidences. -/
theorem toyThreeBoundary_card_le_two_mul_attachment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {S A : Finset M.Atom} (hbottom : M.ToyNoBottomIn S A) :
    (M.toyThreeBoundaryAtoms S A).card ≤ 2 * (M.toyThreeAttachmentAtoms S A).card :=
  M.toy_parent_family_card_le_two_mul_children hpath htop
    (fun _ hq => M.toyThreeBoundary_parent_in_attachment hbottom hq)

/-- Every old marked component meeting or adjacent to `A` is reached by an
actual marked atom in `A` or an actual marked boundary atom. -/
theorem toyThreeAdjacentComponents_card_le_marks_add_boundary (M : RawIncidence)
    (S A : Finset M.Atom) :
    (M.toyThreeAdjacentComponents S A).card ≤
      (A ∩ M.toyDegreeThreeAtoms S).card + (M.toyThreeBoundaryAtoms S A).card := by
  classical
  let T := M.toyDegreeThreeAtoms S
  let markAtoms : Finset (M.AtomIn T) := Finset.univ.filter fun n => n.1 ∈ A
  let boundaryAtoms : Finset (M.AtomIn T) :=
    Finset.univ.filter fun n => n.1 ∈ M.toyThreeBoundaryAtoms S A
  have hcover : M.toyThreeAdjacentComponents S A ⊆
      markAtoms.image (M.atomBondComponent T) ∪ boundaryAtoms.image (M.atomBondComponent T) := by
    intro c hc
    obtain ⟨_, n, hnc, hn⟩ := Finset.mem_filter.mp hc
    by_cases hnA : n.1 ∈ A
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnA⟩, hnc⟩)
    · rcases hn with hn | ⟨a, ha, hadj⟩
      · exact False.elim (hnA hn)
      · have hnS := ((M.mem_toyDegreeThreeAtoms S n.1).mp n.2).1
        have hboundary : n.1 ∈ M.toyThreeBoundaryAtoms S A :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hnS, hnA⟩, a, ha, hadj⟩, n.2⟩
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboundary⟩, hnc⟩)
  have hmarks : markAtoms.card = (A ∩ T).card := by
    have himage : markAtoms.image Subtype.val = A ∩ T := by
      ext n
      constructor
      · intro hn
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩
      · intro hn
        obtain ⟨hnA, hnT⟩ := Finset.mem_inter.mp hn
        exact Finset.mem_image.mpr ⟨⟨n, hnT⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hnA⟩, rfl⟩
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  change markAtoms.card = (A ∩ M.toyDegreeThreeAtoms S).card at hmarks
  have hboundary : boundaryAtoms.card = (M.toyThreeBoundaryAtoms S A).card := by
    have himage : boundaryAtoms.image Subtype.val = M.toyThreeBoundaryAtoms S A := by
      ext n
      constructor
      · intro hn
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
        exact (Finset.mem_filter.mp ha).2
      · intro hn
        exact Finset.mem_image.mpr ⟨⟨n, (Finset.mem_inter.mp hn).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (by have h1 := Finset.card_image_le (s := markAtoms) (f := M.atomBondComponent T)
        have h2 := Finset.card_image_le (s := boundaryAtoms) (f := M.atomBondComponent T)
        omega))

/-- The first charging bound in (11.12), with its constant two derived from
the two selected marked atoms and its capacity two derived from top ports. -/
theorem toyThreeAdjacentComponents_card_le_two_add_twice_attachments (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {S A : Finset M.Atom} (hbottom : M.ToyNoBottomIn S A)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2) :
    (M.toyThreeAdjacentComponents S A).card ≤
      2 + 2 * (M.toyThreeAttachmentAtoms S A).card := by
  have h1 := M.toyThreeAdjacentComponents_card_le_marks_add_boundary S A
  have h2 := M.toyThreeBoundary_card_le_two_mul_attachment hpath htop hbottom
  omega

/-- The actual old marked components containing an atom of the region. -/
noncomputable def toyThreeMeetingComponents (M : RawIncidence) (S A : Finset M.Atom) :
    Finset (M.BondComponent (M.toyDegreeThreeAtoms S)) :=
  (Finset.univ.filter fun n : M.AtomIn (M.toyDegreeThreeAtoms S) => n.1 ∈ A).image
    (M.atomBondComponent (M.toyDegreeThreeAtoms S))

/-- Marked boundary parents whose old marked component does not meet `A`.
These are precisely the nonexceptional components used for charging. -/
noncomputable def toyThreeRemoteBoundaryAtoms (M : RawIncidence) (S A : Finset M.Atom) :
    Finset M.Atom := (M.toyThreeBoundaryAtoms S A).filter fun q =>
      ∀ hq : q ∈ M.toyDegreeThreeAtoms S,
        M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hq⟩ ∉
          M.toyThreeMeetingComponents S A

/-- The child targets of the nonexceptional boundary parents. -/
noncomputable def toyThreeRemoteAttachmentAtoms (M : RawIncidence) (S A : Finset M.Atom) :
    Finset M.Atom := A.filter fun a =>
      ∃ q ∈ M.toyThreeRemoteBoundaryAtoms S A, M.Parent q a

/-- Every child receiving a remote marked-component charge originally has
degree four, since a degree-three child would put its parent's component in
one of the components meeting `A`. -/
theorem toyThreeRemoteAttachment_degree_four (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hdegree : ∀ a ∈ A, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4)
    {a : M.Atom} (ha : a ∈ M.toyThreeRemoteAttachmentAtoms S A) :
    M.degreeIn S a = 4 := by
  obtain ⟨haA, q, hq, hparent⟩ := Finset.mem_filter.mp ha
  rcases hdegree a haA with h3 | h4
  · obtain ⟨hqboundary, hqremote⟩ := Finset.mem_filter.mp hq
    have hqT := (Finset.mem_inter.mp hqboundary).2
    have haT := (M.mem_toyDegreeThreeAtoms S a).mpr ⟨hAS haA, h3⟩
    have heq : M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨q, hqT⟩ =
        M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨a, haT⟩ :=
      (M.bondComponentMk_eq_iff _ _ _).mpr (Relation.EqvGen.rel _ _ (Or.inl hparent))
    apply False.elim (hqremote hqT _)
    rw [heq]
    exact Finset.mem_image.mpr ⟨⟨a, haT⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, haA⟩, rfl⟩
  · exact h4

/-- The nonexceptional boundary parents retain the same capacity two bound. -/
theorem toyThreeRemoteBoundary_card_le_two_mul_attachment (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {S A : Finset M.Atom} (hbottom : M.ToyNoBottomIn S A) :
    (M.toyThreeRemoteBoundaryAtoms S A).card ≤
      2 * (M.toyThreeRemoteAttachmentAtoms S A).card := by
  apply M.toy_parent_family_card_le_two_mul_children hpath htop
  intro q hq
  obtain ⟨a, ha, hparent⟩ := M.toyThreeBoundary_parent_in_attachment hbottom
    (Finset.mem_filter.mp hq).1
  exact ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, q, hq, hparent⟩, hparent⟩

/-- A marked component either meets `A` or has an actual remote boundary
representative. This proves the charge domain before taking cardinalities. -/
theorem toyThreeAdjacentComponents_covered_by_meeting_and_remote (M : RawIncidence)
    (S A : Finset M.Atom) :
    M.toyThreeAdjacentComponents S A ⊆ M.toyThreeMeetingComponents S A ∪
      (Finset.univ.filter fun n : M.AtomIn (M.toyDegreeThreeAtoms S) =>
        n.1 ∈ M.toyThreeRemoteBoundaryAtoms S A).image
          (M.atomBondComponent (M.toyDegreeThreeAtoms S)) := by
  intro c hc
  by_cases hmeet : c ∈ M.toyThreeMeetingComponents S A
  · exact Finset.mem_union_left _ hmeet
  · obtain ⟨_, n, hnc, hn⟩ := Finset.mem_filter.mp hc
    have hnA : n.1 ∉ A := by
      intro hnA
      exact hmeet (Finset.mem_image.mpr ⟨n,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnA⟩, hnc⟩)
    rcases hn with hn | ⟨a, ha, hadj⟩
    · exact False.elim (hnA hn)
    · have hnS := ((M.mem_toyDegreeThreeAtoms S n.1).mp n.2).1
      have hnremote : n.1 ∈ M.toyThreeRemoteBoundaryAtoms S A := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnS, hnA⟩, a, ha, hadj⟩, n.2⟩, ?_⟩
        intro hnT
        have heq : M.atomBondComponent (M.toyDegreeThreeAtoms S) ⟨n.1, hnT⟩ = c := hnc
        exact heq.symm ▸ hmeet
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnremote⟩, hnc⟩)

/-- The number of components meeting `A` is bounded by the actual marked
atoms in `A`, via their quotient projection. -/
theorem toyThreeMeetingComponents_card_le_marks (M : RawIncidence) (S A : Finset M.Atom) :
    (M.toyThreeMeetingComponents S A).card ≤ (A ∩ M.toyDegreeThreeAtoms S).card := by
  classical
  let atoms : Finset (M.AtomIn (M.toyDegreeThreeAtoms S)) :=
    Finset.univ.filter fun n => n.1 ∈ A
  have himage : atoms.image Subtype.val = A ∩ M.toyDegreeThreeAtoms S := by
    ext a
    constructor
    · intro ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hn).2, n.2⟩
    · intro ha
      obtain ⟨haA, haT⟩ := Finset.mem_inter.mp ha
      exact Finset.mem_image.mpr ⟨⟨a, haT⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, haA⟩, rfl⟩
  have hc := Finset.card_image_of_injective atoms Subtype.val_injective
  rw [himage] at hc
  exact (Finset.card_image_le (s := atoms) (f := M.atomBondComponent _)).trans_eq hc.symm

/-- Equation (11.12)'s component charge reaches only original degree-four
children, with at most two initial marked-component exceptions. -/
theorem toyThreeAdjacentComponents_card_le_marks_add_twice_remote (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    {S A : Finset M.Atom} (hbottom : M.ToyNoBottomIn S A) :
    (M.toyThreeAdjacentComponents S A).card ≤ (A ∩ M.toyDegreeThreeAtoms S).card +
      2 * (M.toyThreeRemoteAttachmentAtoms S A).card := by
  classical
  let remote : Finset (M.AtomIn (M.toyDegreeThreeAtoms S)) :=
    Finset.univ.filter fun n => n.1 ∈ M.toyThreeRemoteBoundaryAtoms S A
  have himage : remote.image Subtype.val = M.toyThreeRemoteBoundaryAtoms S A := by
    ext a
    constructor
    · intro ha
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hn).2
    · intro ha
      have haT := (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
      exact Finset.mem_image.mpr ⟨⟨a, haT⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hc : remote.card = (M.toyThreeRemoteBoundaryAtoms S A).card := by
    rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcover := Finset.card_le_card (M.toyThreeAdjacentComponents_covered_by_meeting_and_remote S A)
  have hunion := Finset.card_union_le (M.toyThreeMeetingComponents S A)
    (remote.image (M.atomBondComponent (M.toyDegreeThreeAtoms S)))
  have him := Finset.card_image_le (s := remote) (f := M.atomBondComponent _)
  have hmeet := M.toyThreeMeetingComponents_card_le_marks S A
  have hboundary := M.toyThreeRemoteBoundary_card_le_two_mul_attachment hpath htop hbottom
  change _ ≤ (M.toyThreeMeetingComponents S A ∪ remote.image (M.atomBondComponent _)).card at hcover
  omega

end Boltzmann.Molecule.RawIncidence
