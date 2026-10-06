module

public import Boltzmann.Molecule.Cutting.ToyUpSigma
public import Boltzmann.Molecule.Cutting.ToyBasic
public import Boltzmann.Molecule.Cutting.ToyComponents

/-!
# The initial potential and the criterion in Proposition 11.12(3)

Locked source: arXiv:2408.07818v3, printed pages 109--110.
All counts are of the original incidence carriers or the actual recorded
UP cuts.  Parallel bond identities are retained until `NoTwoOvSegments`
proves that the endpoint map is injective.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- In a toy molecule, the atoms of a segment are exactly the atoms incident
to its single original edge. -/
theorem toy_segmentAtoms_nonempty_iff (M : RawIncidence) (hC : M.IsCMolecule)
    (e : M.Edge) : (M.segmentAtoms e).Nonempty ↔ (M.portsOfEdge e).Nonempty := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨p, _, hsame⟩ := (M.mem_segmentAtoms e a).mp ha
    exact ⟨p, (M.mem_portsOfEdge e p).mpr
      ((M.toy_sameMaximalOvSegment_iff hC).mp hsame).symm⟩
  · rintro ⟨p, hp⟩
    have he := (M.mem_portsOfEdge e p).mp hp
    exact ⟨M.portAtom p, he ▸ M.portAtom_mem_segmentAtoms p⟩

/-- Initial live edges are exactly bonds and nonempty free ends. -/
theorem toyLiveEdges_univ (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hC : M.IsCMolecule) :
    M.toyLiveEdges Finset.univ = M.bondEdges ∪ M.freeNonemptyEndEdges := by
  classical
  ext e
  rw [M.mem_toyLiveEdges, Finset.mem_union, M.mem_bondEdges,
    M.mem_freeNonemptyEndEdges, M.toy_segmentAtoms_nonempty_iff hC]
  have hint := M.segmentIntact_univ e
  cases he : M.edgeForm e with
  | bond =>
      have hc := hpath.bondOrientation.bondsHaveTwoPorts e he
      have hne : (M.portsOfEdge e).Nonempty := Finset.card_pos.mp (by omega)
      simp [hne, hint]
  | nonemptyEnd status =>
      have hc := hpath.nonemptyEndArity e status he
      have hne : (M.portsOfEdge e).Nonempty := Finset.card_pos.mp (by omega)
      cases status <;> simp [hne, hint]
  | emptyEnd =>
      have hc := hpath.emptyEndArity e he
      have hne : ¬ (M.portsOfEdge e).Nonempty := by
        intro h
        have := Finset.card_pos.mpr h
        omega
      simp [hne]

/-- Exact initial incidence handshake: a live bond contributes twice to
the degrees and a live free end contributes once. -/
theorem toy_initial_handshake (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule) :
    ∑ a : M.Atom, M.degreeIn Finset.univ a =
      (M.toyLiveEdges Finset.univ).card + M.bondEdges.card := by
  classical
  let P : Finset M.Port := Finset.univ.filter fun p =>
    M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed
  have hsumAtom : ∑ a : M.Atom, M.degreeIn Finset.univ a = P.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter P
      (Finset.univ : Finset M.Atom) M.portAtom
    have hf : ∀ a : M.Atom, P.filter (fun p => M.portAtom p = a) =
        M.nonFixedPortsIn Finset.univ a := by
      intro a
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
        M.mem_nonFixedPortsIn, M.portForm_univ]
      tauto
    simpa only [hf, degreeIn, Finset.mem_univ, Finset.filter_true] using h
  have hsumEdge : P.card = 2 * M.bondEdges.card + M.freeNonemptyEndEdges.card := by
    have h := Finset.sum_card_fiberwise_eq_card_filter P
      (Finset.univ : Finset M.Edge) M.portEdge
    have hf : ∀ e : M.Edge, (P.filter (fun p => M.portEdge p = e)).card =
        (if M.edgeForm e = .bond then 2 else 0) +
        (if M.edgeForm e = .nonemptyEnd .free then 1 else 0) := by
      intro e
      have hfilter : P.filter (fun p => M.portEdge p = e) =
          if M.edgeForm e = .nonemptyEnd .fixed then ∅ else M.portsOfEdge e := by
        ext p
        by_cases he : M.edgeForm e = .nonemptyEnd .fixed
        · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
            ite_eq_left he, Finset.notMem_empty, iff_false, not_and]
          intro hne hpe
          exact hne (hpe ▸ he)
        · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and,
            ite_eq_right he, M.mem_portsOfEdge]
          constructor
          · exact And.right
          · intro hpe
            exact ⟨hpe ▸ he, hpe⟩
      rw [hfilter]
      cases he : M.edgeForm e with
      | bond => simpa using hpath.bondOrientation.bondsHaveTwoPorts e he
      | nonemptyEnd status =>
          cases status with
          | free => simpa using hpath.nonemptyEndArity e .free he
          | fixed => simp
      | emptyEnd => simpa using hpath.emptyEndArity e he
    simp only [hf, Finset.mem_univ, Finset.filter_true] at h
    rw [← h, Finset.sum_add_distrib]
    simp [bondEdges, freeNonemptyEndEdges, edgeFinset, Finset.sum_ite, Nat.mul_comm]
  have hdisj : Disjoint M.bondEdges M.freeNonemptyEndEdges := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    have hb := (M.mem_bondEdges e).mp he
    have hfree := (M.mem_freeNonemptyEndEdges e).mp hf
    rw [hb] at hfree
    exact EdgeForm.noConfusion hfree
  rw [M.toyLiveEdges_univ hpath hC, Finset.card_union_of_disjoint hdisj]
  omega

/-- The original atoms of degree three, before any cut. -/
noncomputable abbrev toyInitialThreeAtoms (M : RawIncidence) : Finset M.Atom :=
  M.toyDegreeThreeAtoms Finset.univ

/-- With no degree-two atom and no top fixed end, every initial atom has
degree three or four. -/
theorem toy_initial_degree_three_or_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) (a : M.Atom) :
    M.degreeIn Finset.univ a = 3 ∨ M.degreeIn Finset.univ a = 4 := by
  have hlow := M.two_le_degreeIn_of_monoProperty hpath hacyclic
    (M.isRegular_of_isCMolecule hC) htop hbottom
    (M.monoProperty_initialUpState hnoTop) (Finset.mem_univ a)
  have hsum := M.degreeIn_add_card_fixedPortsIn htop hbottom Finset.univ a
  have := hnoTwo a
  change 2 ≤ M.degreeIn Finset.univ a at hlow
  omega

/-- The initial potential formula on page 110, obtained by counting each
port and each edge on its actual carrier. -/
theorem toySigma_initial (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) :
    M.toySigma Finset.univ = (Fintype.card M.Atom : ℤ) - M.bondEdges.card -
      M.toyInitialThreeAtoms.card := by
  classical
  have hpoint : ∀ a : M.Atom, M.degreeIn Finset.univ a +
      (if M.degreeIn Finset.univ a = 3 then 1 else 0) = 4 := by
    intro a
    rcases M.toy_initial_degree_three_or_four hpath hacyclic hC htop hbottom
      hnoTop hnoTwo a with h | h <;> simp [h]
  have hsum := congrArg (fun f : M.Atom → ℕ => ∑ a, f a) (funext hpoint)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hsum
  have hthree : ∑ a : M.Atom, (if M.degreeIn Finset.univ a = 3 then 1 else 0) =
      M.toyInitialThreeAtoms.card := by
    simp [toyInitialThreeAtoms, toyDegreeThreeAtoms]
  rw [hthree] at hsum
  have hhand := M.toy_initial_handshake hpath hC
  unfold toySigma
  rw [Finset.card_univ]
  omega

/-- The actual endpoint map from original bond identities to graph edges. -/
noncomputable def toyBondGraphEdge (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (e : M.BondEdge) : (M.bondSimpleGraph Finset.univ).edgeSet := by
  let p : M.AtomIn Finset.univ := ⟨orientation.parentAtom e, Finset.mem_univ _⟩
  let c : M.AtomIn Finset.univ := ⟨orientation.childAtom e, Finset.mem_univ _⟩
  refine ⟨s(p, c), ?_⟩
  apply (SimpleGraph.mem_edgeSet _).mpr
  apply (M.bondSimpleGraph_adj _ p c).mpr
  refine ⟨?_, Or.inl ⟨e.1, orientation.parentVia_endpoints e⟩⟩
  intro heq
  have hpc : orientation.parentAtom e = orientation.childAtom e :=
    congrArg Subtype.val heq
  have hparent : M.Parent (orientation.parentAtom e) (orientation.parentAtom e) :=
    ⟨e.1, hpc.symm ▸ orientation.parentVia_endpoints e⟩
  exact hacyclic _ (Relation.TransGen.single hparent)

/-- `NoTwoOvSegments` proves injectivity of the actual bond endpoint map;
the proof works for either orientation of the unordered endpoint pair. -/
theorem toyBondGraphEdge_injective (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments) :
    Function.Injective (M.toyBondGraphEdge orientation hacyclic) := by
  intro e f hef
  have hpair :
      s((⟨orientation.parentAtom e, Finset.mem_univ _⟩ : M.AtomIn Finset.univ),
        ⟨orientation.childAtom e, Finset.mem_univ _⟩) =
      s((⟨orientation.parentAtom f, Finset.mem_univ _⟩ : M.AtomIn Finset.univ),
        ⟨orientation.childAtom f, Finset.mem_univ _⟩) := congrArg Subtype.val hef
  have hmem (g : M.BondEdge) (side : Side) :
      M.portAtom (orientation.portOnSide g side) ∈ M.segmentAtoms g.1 := by
    have := M.portAtom_mem_segmentAtoms (orientation.portOnSide g side)
    simpa only [orientation.portEdge_portOnSide] using this
  have hne : orientation.parentAtom e ≠ orientation.childAtom e := by
    intro hpc
    have hparent : M.Parent (orientation.parentAtom e) (orientation.parentAtom e) :=
      ⟨e.1, hpc.symm ▸ orientation.parentVia_endpoints e⟩
    exact hacyclic _ (Relation.TransGen.single hparent)
  apply Subtype.ext
  apply (M.toy_sameMaximalOvSegment_iff hC).mp
  rcases Sym2.eq_iff.mp hpair with h | h
  · have hp : orientation.parentAtom e = orientation.parentAtom f :=
      congrArg Subtype.val h.1
    have hc : orientation.childAtom e = orientation.childAtom f :=
      congrArg Subtype.val h.2
    exact h104 _ _ hne _ _ (hmem e .bottom) (hmem e .top)
      (hp.symm ▸ hmem f .bottom) (hc.symm ▸ hmem f .top)
  · have hp : orientation.parentAtom e = orientation.childAtom f :=
      congrArg Subtype.val h.1
    have hc : orientation.childAtom e = orientation.parentAtom f :=
      congrArg Subtype.val h.2
    exact h104 _ _ hne _ _ (hmem e .bottom) (hmem e .top)
      (hp.symm ▸ hmem f .top) (hc.symm ▸ hmem f .bottom)

/-- Every edge of the simple graph is the image of an original bond. -/
theorem toyBondGraphEdge_surjective (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic) :
    Function.Surjective (M.toyBondGraphEdge orientation hacyclic) := by
  rintro ⟨pair, hpair⟩
  induction pair using Sym2.inductionOn with
  | _ p c =>
      have hadj := (M.bondSimpleGraph_adj _ p c).mp
        ((SimpleGraph.mem_edgeSet _).mp hpair)
      rcases hadj.2 with hp | hc
      · obtain ⟨e, hep, hec⟩ :=
          orientation.parent_iff_exists_bondEdge p.1 c.1 |>.mp hp
        refine ⟨e, Subtype.ext ?_⟩
        change s((⟨orientation.parentAtom e, Finset.mem_univ _⟩ : M.AtomIn _),
          ⟨orientation.childAtom e, Finset.mem_univ _⟩) = s(p, c)
        exact congrArg₂ (fun x y => s(x, y)) (Subtype.ext hep.symm)
          (Subtype.ext hec.symm)
      · obtain ⟨e, hec, hep⟩ :=
          orientation.parent_iff_exists_bondEdge c.1 p.1 |>.mp hc
        refine ⟨e, Subtype.ext ?_⟩
        change s((⟨orientation.parentAtom e, Finset.mem_univ _⟩ : M.AtomIn _),
          ⟨orientation.childAtom e, Finset.mem_univ _⟩) = s(p, c)
        rw [Sym2.eq_swap]
        exact congrArg₂ (fun x y => s(x, y)) (Subtype.ext hep.symm)
          (Subtype.ext hec.symm)

/-- Equality of bond and simple-graph edge counts follows from the proved
bijectivity of their actual endpoint map. -/
theorem toy_bondEdges_card_eq_graph_edges (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments) :
    M.bondEdges.card = Nat.card (M.bondSimpleGraph Finset.univ).edgeSet := by
  classical
  have hcard := Fintype.card_congr (Equiv.ofBijective
    (M.toyBondGraphEdge orientation hacyclic)
    ⟨M.toyBondGraphEdge_injective orientation hacyclic hC h104,
      M.toyBondGraphEdge_surjective orientation hacyclic⟩)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, bondEdges,
    edgeFinset] using hcard

/-- The connected carrier in Proposition 11.12 is connected as an induced
bond graph; no paths leave that whole-molecule carrier. -/
theorem toy_bondGraph_connected (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) :
    (M.bondSimpleGraph Finset.univ).Connected := by
  classical
  have hconvert : ∀ {a b : M.Atom}, M.OvConnected a b →
      M.SameBondComponentWithin Finset.univ
        ⟨a, Finset.mem_univ _⟩ ⟨b, Finset.mem_univ _⟩ := by
    intro a b hab
    induction hab with
    | refl => exact Relation.EqvGen.refl _
    | @tail b c _ hbc ih =>
        refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
        rcases hbc with h | h
        · exact Or.inl ((M.toy_ovParent_iff_parent hpath hC).mp h)
        · exact Or.inr ((M.toy_ovParent_iff_parent hpath hC).mp h)
  obtain ⟨a, ha⟩ := hne
  letI : Nonempty (M.AtomIn Finset.univ) := ⟨⟨a, ha⟩⟩
  refine ⟨?_⟩
  intro a b
  apply (M.bondSimpleGraph_reachable_iff _ a b).mpr
  exact hconvert (hconn a.1 a.2 b.1 b.2)

/-- A connected toy molecule has at least `|M|-1` original bonds, with
equality exactly when its original induced bond graph is a tree. -/
theorem toy_bond_count_tree_criterion (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) :
    Fintype.card M.Atom ≤ M.bondEdges.card + 1 ∧
      ((M.bondSimpleGraph Finset.univ).IsTree ↔
        M.bondEdges.card + 1 = Fintype.card M.Atom) := by
  classical
  have hg := M.toy_bondGraph_connected hpath hC hconn hne
  have hcard := M.toy_bondEdges_card_eq_graph_edges hpath.bondOrientation
    hacyclic hC h104
  have hv : Nat.card (M.AtomIn Finset.univ) = Fintype.card M.Atom := by
    simp [AtomIn, Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · have h := hg.card_vert_le_card_edgeSet_add_one
    rwa [← hcard, hv] at h
  · rw [SimpleGraph.isTree_iff_connected_and_card, ← hcard, hv]
    exact and_iff_right hg

/-- Under the initial no-degree-two assumption, fullness is exactly absence
of an initial degree-three atom. -/
theorem toy_full_iff_initialThree_card_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2) :
    M.IsFull ↔ M.toyInitialThreeAtoms.card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hfull a ha
    have hfour := (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop
      hbottom).mpr hfull a
    have hthree := (Finset.mem_filter.mp ha).2
    rw [M.degreeIn_univ_eq_degree hpath hacyclic a] at hthree
    omega
  · intro hnone
    apply (M.forall_degree_eq_four_iff_isFull hpath hacyclic htop hbottom).mp
    intro a
    rcases M.toy_initial_degree_three_or_four hpath hacyclic hC htop hbottom
      hnoTop hnoTwo a with hthree | hfour
    · exact False.elim (hnone a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hthree⟩))
    · rwa [M.degreeIn_univ_eq_degree hpath hacyclic a] at hfour

/-- The first-degree-two argument gives a zero `{2}` count when the actual
run has no `{33}` and the initial molecule has no degree-two atom. -/
theorem toyUp_countTwo_zero_of_countThirtyThree_zero (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin)
    (hzero : M.toyUpCount M.PieceIsThirtyThree steps = 0) :
    M.toyUpCount M.PieceIsTwo steps = 0 := by
  classical
  apply (M.toyUpCount_eq_zero_iff _ _).mpr
  intro entry hentry htwo
  obtain ⟨n, hA, hnTwo⟩ := htwo
  have hne : entry.2.Nonempty := by rw [hA]; simp
  have hshape := hrun.three_or_four_of_no_thirtyThree M hpath hacyclic hC
    htop hbottom h104 hconn (M.toyUp_initial_invariant)
    (M.monoProperty_initialUpState hnoTop) (fun a _ => hnoTwo a)
    hzero entry hentry hne
  have hnTwo' := hnTwo.1
  rcases hshape with ⟨m, hm, hmThree⟩ | ⟨m, hm, hmFour⟩
  · have hmn : m = n := Finset.singleton_injective (hm.symm.trans hA)
    subst m
    omega
  · have hmn : m = n := Finset.singleton_injective (hm.symm.trans hA)
    subst m
    omega

/-- Proposition 11.12(3)'s exact dichotomy: an actual complete UP run
produces no `{33}` exactly when the initial connected molecule is a tree
with at most one degree-three atom. -/
theorem toyUp_countThirtyThree_zero_iff (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    M.toyUpCount M.PieceIsThirtyThree steps = 0 ↔
      (M.bondSimpleGraph Finset.univ).IsTree ∧ M.toyInitialThreeAtoms.card ≤ 1 := by
  have hcount := M.toyUp_four_count hpath hacyclic hC htop hbottom hconn hne
    hnoTop hrun hfin
  have hfull := M.toy_full_iff_initialThree_card_zero hpath hacyclic hC htop
    hbottom hnoTop hnoTwo
  have hfourIff : M.toyUpCount M.PieceIsFour steps = 1 ↔
      M.toyInitialThreeAtoms.card = 0 := hcount.2.trans hfull
  have hgraph := M.toy_bond_count_tree_criterion hpath hacyclic hC h104 hconn hne
  have hsigma := M.toyUp_complete_sigma_identity hpath hacyclic hC htop hbottom
    h104 hnoTop hrun hfin
  rw [M.toySigma_initial hpath hacyclic hC htop hbottom hnoTop hnoTwo] at hsigma
  constructor
  · intro hzero
    have htwo := M.toyUp_countTwo_zero_of_countThirtyThree_zero hpath hacyclic
      hC htop hbottom h104 hconn hnoTop hnoTwo hrun hzero
    by_cases hk : M.toyInitialThreeAtoms.card = 0
    · have hfour := hfourIff.mpr hk
      have heq : M.bondEdges.card + 1 = Fintype.card M.Atom := by omega
      exact ⟨hgraph.2.mpr heq, by omega⟩
    · have hfour : M.toyUpCount M.PieceIsFour steps = 0 := by
        have := hcount.1
        have := mt hfourIff.mp hk
        omega
      have heq : M.bondEdges.card + 1 = Fintype.card M.Atom := by
        have := hgraph.1
        omega
      exact ⟨hgraph.2.mpr heq, by have := hgraph.1; omega⟩
  · rintro ⟨htree, hk⟩
    have htreeCard := hgraph.2.mp htree
    by_cases hkzero : M.toyInitialThreeAtoms.card = 0
    · have hfour := hfourIff.mpr hkzero
      omega
    · have hfour : M.toyUpCount M.PieceIsFour steps = 0 := by
        have := hcount.1
        have := mt hfourIff.mp hkzero
        omega
      omega

/-- Proposition 11.12(3): a cycle or two initial degree-three atoms forces
at least one actual `{33}` output. -/
theorem toyUp_thirtyThree_pos_of_cycle_or_two_degreeThree (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅)
    (hgain : ¬ (M.bondSimpleGraph Finset.univ).IsAcyclic ∨
      2 ≤ M.toyInitialThreeAtoms.card) :
    1 ≤ M.toyUpCount M.PieceIsThirtyThree steps := by
  by_contra hnot
  have hzero : M.toyUpCount M.PieceIsThirtyThree steps = 0 := by omega
  obtain ⟨htree, hcard⟩ := (M.toyUp_countThirtyThree_zero_iff hpath hacyclic hC
    htop hbottom h104 hconn hne hnoTop hnoTwo hrun hfin).mp hzero
  rcases hgain with hcycle | htwo
  · exact hcycle htree.isAcyclic
  · omega

/-- The other case of Proposition 11.12(3): the actual outputs are `{3}`
with at most one exception, a `{4}`. -/
theorem toyUp_tree_outputs_three_or_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (h104 : M.NoTwoOvSegments)
    (hconn : M.IsOvConnected Finset.univ)
    (hne : (Finset.univ : Finset M.Atom).Nonempty) (hnoTop : M.NoCTopFixedEnd)
    (hnoTwo : ∀ a : M.Atom, M.degreeIn Finset.univ a ≠ 2)
    (htree : (M.bondSimpleGraph Finset.univ).IsTree)
    (hthree : M.toyInitialThreeAtoms.card ≤ 1)
    {fin : UpState M} {steps : List (UpState M × Finset M.Atom)}
    (hrun : M.ToyUpRun M.initialUpState steps fin) (hfin : fin.remaining = ∅) :
    (∀ entry ∈ steps, entry.2.Nonempty →
      M.PieceIsThree entry.1.remaining entry.2 ∨
        M.PieceIsFour entry.1.remaining entry.2) ∧
      M.toyUpCount M.PieceIsFour steps ≤ 1 := by
  have hzero := (M.toyUp_countThirtyThree_zero_iff hpath hacyclic hC htop hbottom
    h104 hconn hne hnoTop hnoTwo hrun hfin).mpr ⟨htree, hthree⟩
  exact ⟨hrun.three_or_four_of_no_thirtyThree M hpath hacyclic hC htop hbottom
    h104 hconn (M.toyUp_initial_invariant) (M.monoProperty_initialUpState hnoTop)
    (fun a _ => hnoTwo a) hzero,
    (M.toyUp_four_count hpath hacyclic hC htop hbottom hconn hne hnoTop
      hrun hfin).1⟩

end Boltzmann.Molecule.RawIncidence
