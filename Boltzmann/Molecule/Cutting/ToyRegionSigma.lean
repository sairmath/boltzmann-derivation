module

public import Boltzmann.Molecule.Cutting.ToyThreeCompLoop
public import Boltzmann.Molecule.Cutting.ToyUpCriterion
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Section 11: the sigma gain forced by two marked atoms in a connected region

Locked source: arXiv:2408.07818v3, printed pages 110 and 117.

The live-edge carrier after an arbitrary cut is computed exactly. A finite
port-fiber count then bounds the number of removed edges, retaining both
incidences of every internal bond. This derives a positive sigma increment
for the selected two-mark region before using any execution count identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Actual non-fixed ports whose atom belongs to the selected cut region. -/
noncomputable def toyRegionPorts (M : RawIncidence) (S A : Finset M.Atom) : Finset M.Port :=
  Finset.univ.filter fun p => M.portAtom p ∈ A ∧
    M.portForm S p ≠ .nonemptyEnd .fixed

/-- Removing `A` removes exactly the image of its non-fixed ports from the
live-edge carrier. The original edge identities remain unchanged. -/
theorem toyLiveEdges_sdiff (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    M.toyLiveEdges (S \ A) = M.toyLiveEdges S \
      (M.toyRegionPorts S A).image M.portEdge := by
  classical
  ext e
  rw [Finset.mem_sdiff, mem_toyLiveEdges, mem_toyLiveEdges]
  constructor
  · rintro ⟨hne, hnonempty, hint⟩
    refine ⟨⟨hne, hnonempty, hint.mono Finset.sdiff_subset⟩, ?_⟩
    rintro hmem
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
    have hpA := (Finset.mem_filter.mp hp).2.1
    exact (Finset.mem_sdiff.mp (hint (M.portAtom_mem_segmentAtoms p))).2 hpA
  · rintro ⟨⟨hne, hnonempty, hint⟩, hnot⟩
    refine ⟨hne, hnonempty, ?_⟩
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hint hn, ?_⟩
    intro hnA
    obtain ⟨p, hpn, hsame⟩ := (M.mem_segmentAtoms e n).mp hn
    have hpe : M.portEdge p = e := ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm
    apply hnot
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpe⟩
    exact ⟨hpn ▸ hnA, (M.toy_portForm_ne_fixed_iff hC S p).mpr (hpe ▸ ⟨hne, hint⟩)⟩

/-- The selected-region edge image really is a subset of the live-edge set. -/
theorem toyRegionPortEdges_subset_live (M : RawIncidence) (hC : M.IsCMolecule)
    (S A : Finset M.Atom) :
    (M.toyRegionPorts S A).image M.portEdge ⊆ M.toyLiveEdges S := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  have hnf := (Finset.mem_filter.mp hp).2.2
  have h := (M.toy_portForm_ne_fixed_iff hC S p).mp hnf
  exact (M.mem_toyLiveEdges S _).mpr
    ⟨h.1, ⟨M.portAtom p, M.portAtom_mem_segmentAtoms p⟩, h.2⟩

/-- The selected port count is the sum of the actual current degrees in `A`. -/
theorem toyRegionPorts_card (M : RawIncidence) (S A : Finset M.Atom) :
    (M.toyRegionPorts S A).card = ∑ a ∈ A, M.degreeIn S a := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := M.toyRegionPorts S A)
    (t := A) (f := M.portAtom) (fun p hp => (Finset.mem_filter.mp hp).2.1)
  rw [h]
  apply Finset.sum_congr rfl
  intro a ha
  change ((M.toyRegionPorts S A).filter fun p => M.portAtom p = a).card =
    (M.nonFixedPortsIn S a).card
  congr 1
  ext p
  simp only [toyRegionPorts, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_nonFixedPortsIn]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · exact fun h => ⟨⟨h.1 ▸ ha, h.2⟩, h.1⟩

/-- Either side port of an internal bond belongs to the actual region ports. -/
theorem toy_internal_bond_port_mem (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (e : M.BondIn hpath.bondOrientation A) (side : Side) :
    hpath.bondOrientation.portOnSide e.1 side ∈ M.toyRegionPorts S A := by
  let orientation := hpath.bondOrientation
  have hend := (M.mem_bondsWithin orientation A e.1).mp e.2
  have hintact : M.SegmentIntact S e.1.1 := by
    intro n hn
    obtain ⟨p, hpn, hsame⟩ := (M.mem_segmentAtoms e.1.1 n).mp hn
    have hpe : M.portEdge p = e.1.1 := ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm
    cases hs : M.portSide p with
    | bottom =>
        have hpinc : M.EdgeAtAtomOnSide n .bottom e.1.1 :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpn, hs, hpe⟩
        have heq := hpath.eq_atom_of_edgeAtAtomOnSide hpinc
          (orientation.parentVia_endpoints e.1).2.1
        exact heq ▸ hAS hend.1
    | top =>
        have hpinc : M.EdgeAtAtomOnSide n .top e.1.1 :=
          (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpn, hs, hpe⟩
        have heq := hpath.eq_atom_of_edgeAtAtomOnSide hpinc
          (orientation.parentVia_endpoints e.1).2.2
        exact heq ▸ hAS hend.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · cases side with
    | bottom => exact hend.1
    | top => exact hend.2
  · rw [M.portForm_of_intact (by
      simpa only [orientation.portEdge_portOnSide] using hintact)]
    simp only [orientation.portEdge_portOnSide, e.1.2]
    exact EdgeForm.noConfusion

/-- The port count retains a second, distinct incidence for each internal
bond. No identification of bonds by their endpoints is used. -/
theorem toyRegionPorts_internal_bond_bound (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    ((M.toyRegionPorts S A).image M.portEdge).card +
      M.bondNumberWithin hpath.bondOrientation A ≤ (M.toyRegionPorts S A).card := by
  classical
  let P := M.toyRegionPorts S A
  let E := P.image M.portEdge
  let I := (M.bondsWithin hpath.bondOrientation A).image Subtype.val
  have hIcard : I.card = M.bondNumberWithin hpath.bondOrientation A := by
    exact Finset.card_image_of_injective _ Subtype.val_injective
  have hIE : I ⊆ E := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨hpath.bondOrientation.portOnSide b .bottom,
      M.toy_internal_bond_port_mem hpath hC hAS ⟨b, hb⟩ .bottom,
      hpath.bondOrientation.portEdge_portOnSide b .bottom⟩
  have hfiber : ∀ e ∈ E, 1 + (if e ∈ I then 1 else 0) ≤
      (P.filter fun p => M.portEdge p = e).card := by
    intro e he
    by_cases hi : e ∈ I
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
      let p := hpath.bondOrientation.portOnSide b .bottom
      let q := hpath.bondOrientation.portOnSide b .top
      have hpq : p ≠ q := by
        intro heq
        have := congrArg M.portSide heq
        simp [p, q] at this
      have hpair : {p, q} ⊆ P.filter (fun r => M.portEdge r = b.1) := by
        intro r hr
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hr : r = p ∨ r = q) with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨M.toy_internal_bond_port_mem hpath hC hAS ⟨b, hb⟩ .bottom,
              hpath.bondOrientation.portEdge_portOnSide b .bottom⟩
        · exact Finset.mem_filter.mpr
            ⟨M.toy_internal_bond_port_mem hpath hC hAS ⟨b, hb⟩ .top,
              hpath.bondOrientation.portEdge_portOnSide b .top⟩
      have hcard := Finset.card_le_card hpair
      have hi' : b.1 ∈ I := Finset.mem_image.mpr ⟨b, hb, rfl⟩
      simpa [hi', hpq] using hcard
    · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp he
      have hnonempty : (P.filter fun p => M.portEdge p = e).Nonempty :=
        ⟨p, Finset.mem_filter.mpr ⟨hp, hpe⟩⟩
      simpa [hi] using Finset.card_pos.mpr hnonempty
  have hsum := Finset.sum_le_sum hfiber
  have hcard := Finset.card_eq_sum_card_fiberwise (s := P) (t := E)
    (f := M.portEdge) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hfilter' : E.filter (fun e => e ∈ I) = I := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hIE h, h⟩⟩
  rw [← hcard] at hsum
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.sum_boole, hfilter', hIcard, Nat.cast_id, P, E] using hsum

/-- The exact arbitrary-cut sigma increment uses the actual removed-edge
image, rather than a quotient manufactured from a cardinal equality. -/
theorem toySigma_sdiff_region (M : RawIncidence) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    M.toySigma (S \ A) - M.toySigma S = 3 * (A.card : ℤ) -
      (((M.toyRegionPorts S A).image M.portEdge).card : ℤ) := by
  have hE := Finset.card_sdiff_add_card_eq_card (M.toyRegionPortEdges_subset_live hC S A)
  have hA := Finset.card_sdiff_add_card_eq_card hAS
  rw [← M.toyLiveEdges_sdiff hC S A] at hE
  unfold toySigma
  omega

/-- Connectedness supplies enough genuine internal bonds to lower-bound the
sigma increment in terms of the region's current degrees. -/
theorem toySigma_sdiff_connected_lower (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hconn : (M.bondSimpleGraph A).Preconnected) :
    4 * (A.card : ℤ) - (∑ a ∈ A, M.degreeIn S a : ℕ) - 1 ≤
      M.toySigma (S \ A) - M.toySigma S := by
  have hports := M.toyRegionPorts_internal_bond_bound hpath hC hAS
  rw [M.toyRegionPorts_card] at hports
  have hbonds := M.atomCard_le_bondNumber_add_componentNumber hpath.bondOrientation A
  rw [M.toy_bondComponentNumber_eq_one hA hconn] at hbonds
  rw [M.toySigma_sdiff_region hC hAS]
  omega

/-- A connected selected region with exactly two degree-three atoms has
strictly positive sigma increment, derived from its actual degree sum. -/
theorem toySigma_sdiff_two_mark_positive (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S)
    (hconn : (M.bondSimpleGraph A).Preconnected)
    (hdegree : ∀ n ∈ A, M.degreeIn S n = 3 ∨ M.degreeIn S n = 4)
    (htwo : (A ∩ M.toyDegreeThreeAtoms S).card = 2) :
    1 ≤ M.toySigma (S \ A) - M.toySigma S := by
  classical
  have hA : A.Nonempty := (Finset.card_pos.mp (show
    0 < (A ∩ M.toyDegreeThreeAtoms S).card by omega)).mono Finset.inter_subset_left
  have hsum : (∑ a ∈ A, M.degreeIn S a) + (A ∩ M.toyDegreeThreeAtoms S).card =
      4 * A.card := by
    have hpoint : ∀ a ∈ A, M.degreeIn S a +
        (if a ∈ M.toyDegreeThreeAtoms S then 1 else 0) = 4 := by
      intro a ha
      rcases hdegree a ha with h3 | h4
      · simp [M.mem_toyDegreeThreeAtoms, hAS ha, h3]
      · simp [M.mem_toyDegreeThreeAtoms, hAS ha, h4]
    have heq := Finset.sum_congr rfl hpoint
    have hfilter : A.filter (fun a => a ∈ M.toyDegreeThreeAtoms S) =
        A ∩ M.toyDegreeThreeAtoms S := by ext a; simp
    simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_boole, hfilter, Nat.cast_id, Nat.mul_comm] using heq
  have hlower := M.toySigma_sdiff_connected_lower hpath hC hAS hA hconn
  omega

/-- Two distinct selected-region incidences on one edge force that exact
original edge to be an internal bond of the region. -/
theorem toy_two_region_ports_internal_bond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {S A : Finset M.Atom}
    {p q : M.Port} (hp : p ∈ M.toyRegionPorts S A) (hq : q ∈ M.toyRegionPorts S A)
    (hpq : p ≠ q) (hedge : M.portEdge p = M.portEdge q) :
    M.portEdge p ∈ (M.bondsWithin hpath.bondOrientation A).image Subtype.val := by
  classical
  let e := M.portEdge p
  have hpE : p ∈ M.portsOfEdge e := (M.mem_portsOfEdge _ _).mpr rfl
  have hqE : q ∈ M.portsOfEdge e := (M.mem_portsOfEdge _ _).mpr hedge.symm
  have hb : M.edgeForm e = .bond := by
    cases he : M.edgeForm e with
    | bond => rfl
    | nonemptyEnd status =>
        have hc := hpath.nonemptyEndArity e status he
        exact False.elim (hpq ((Finset.card_le_one.mp (show (M.portsOfEdge e).card ≤ 1 by omega)) p hpE q hqE))
    | emptyEnd =>
        have hc := hpath.emptyEndArity e he
        exact False.elim (hpq ((Finset.card_le_one.mp (show (M.portsOfEdge e).card ≤ 1 by omega)) p hpE q hqE))
  let b : M.BondEdge := ⟨e, hb⟩
  have hpCanon : p = hpath.bondOrientation.portOnSide b (M.portSide p) :=
    M.port_eq_of_portEdge_of_portSide hpath rfl rfl
      (hpath.bondOrientation.portEdge_portOnSide b (M.portSide p))
      (hpath.bondOrientation.portSide_portOnSide b (M.portSide p))
  have hqCanon : q = hpath.bondOrientation.portOnSide b (M.portSide q) :=
    M.port_eq_of_portEdge_of_portSide hpath hedge.symm rfl
      (hpath.bondOrientation.portEdge_portOnSide b (M.portSide q))
      (hpath.bondOrientation.portSide_portOnSide b (M.portSide q))
  have hside : M.portSide p ≠ M.portSide q := by
    intro hs
    exact hpq (M.port_eq_of_portEdge_of_portSide hpath rfl rfl hedge.symm hs.symm)
  have hpA := (Finset.mem_filter.mp hp).2.1
  have hqA := (Finset.mem_filter.mp hq).2.1
  have hbA : b ∈ M.bondsWithin hpath.bondOrientation A := by
    apply (M.mem_bondsWithin _ _ _).mpr
    cases hpS : M.portSide p <;> cases hqS : M.portSide q
    · exact False.elim (hside (hpS.trans hqS.symm))
    · rw [hpS] at hpCanon
      rw [hqS] at hqCanon
      change M.portAtom (hpath.bondOrientation.portOnSide b .bottom) ∈ A ∧
        M.portAtom (hpath.bondOrientation.portOnSide b .top) ∈ A
      exact ⟨hpCanon ▸ hpA, hqCanon ▸ hqA⟩
    · rw [hpS] at hpCanon
      rw [hqS] at hqCanon
      change M.portAtom (hpath.bondOrientation.portOnSide b .bottom) ∈ A ∧
        M.portAtom (hpath.bondOrientation.portOnSide b .top) ∈ A
      exact ⟨hqCanon ▸ hqA, hpCanon ▸ hpA⟩
    · exact False.elim (hside (hpS.trans hqS.symm))
  exact Finset.mem_image.mpr ⟨b, hbA, rfl⟩

/-- Exact arbitrary-region handshake. Every removed edge has one selected
incidence, and has a second precisely when its original bond is internal. -/
theorem toyRegionPorts_handshake (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    (M.toyRegionPorts S A).card = ((M.toyRegionPorts S A).image M.portEdge).card +
      M.bondNumberWithin hpath.bondOrientation A := by
  classical
  apply Nat.le_antisymm _ (M.toyRegionPorts_internal_bond_bound hpath hC hAS)
  let P := M.toyRegionPorts S A
  let E := P.image M.portEdge
  let I := (M.bondsWithin hpath.bondOrientation A).image Subtype.val
  have hIcard : I.card = M.bondNumberWithin hpath.bondOrientation A :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hIE : I ⊆ E := by
    intro e he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨hpath.bondOrientation.portOnSide b .bottom,
      M.toy_internal_bond_port_mem hpath hC hAS ⟨b, hb⟩ .bottom,
      hpath.bondOrientation.portEdge_portOnSide b .bottom⟩
  have hfiber : ∀ e ∈ E, (P.filter fun p => M.portEdge p = e).card ≤
      1 + (if e ∈ I then 1 else 0) := by
    intro e _
    by_cases hi : e ∈ I
    · have hsub : P.filter (fun p => M.portEdge p = e) ⊆ M.portsOfEdge e := by
        intro p hp
        exact (M.mem_portsOfEdge _ _).mpr (Finset.mem_filter.mp hp).2
      obtain ⟨b, _, hbe⟩ := Finset.mem_image.mp hi
      have hcard := hpath.bondOrientation.bondsHaveTwoPorts e (hbe ▸ b.2)
      have hc := Finset.card_le_card hsub
      simp only [ite_eq_left (show e ∈ I from Finset.mem_image.mpr ⟨b, by assumption, hbe⟩)]
      omega
    · simp only [ite_eq_right hi, Nat.add_zero]
      apply Finset.card_le_one.mpr
      intro p hp q hq
      by_contra hne
      have heq := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      have hb := M.toy_two_region_ports_internal_bond hpath
        (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hne heq
      exact hi ((Finset.mem_filter.mp hp).2 ▸ hb)
  have hsum := Finset.sum_le_sum hfiber
  have hcard := Finset.card_eq_sum_card_fiberwise (s := P) (t := E)
    (f := M.portEdge) (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hfilter : E.filter (fun e => e ∈ I) = I := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hIE h, h⟩⟩
  rw [← hcard] at hsum
  simpa only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, Finset.sum_boole, hfilter, hIcard, Nat.cast_id, P, E] using hsum

/-- The exact localized sigma formula, with the original internal bond
multiplicity and current degree sum both retained. -/
theorem toySigma_sdiff_degree_bond_formula (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {S A : Finset M.Atom} (hAS : A ⊆ S) :
    M.toySigma (S \ A) - M.toySigma S = 3 * (A.card : ℤ) -
      (∑ a ∈ A, M.degreeIn S a : ℕ) + M.bondNumberWithin hpath.bondOrientation A := by
  rw [M.toySigma_sdiff_region hC hAS]
  have hhand := M.toyRegionPorts_handshake hpath hC hAS
  rw [M.toyRegionPorts_card] at hhand
  omega

end Boltzmann.Molecule.RawIncidence
