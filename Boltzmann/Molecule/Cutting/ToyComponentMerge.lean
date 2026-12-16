module

public import Boltzmann.Molecule.Cutting.ToyComponentCount

/-!
# Section 11: the component cost of a newly degree-three atom

Locked source: arXiv:2408.07818v3, printed page 118, the local graph argument
in equation (11.14). Adding one atom can join at most as many old components
as it has actual neighbors in the old induced carrier. The proof constructs
component maps and bounds their fibers before taking cardinalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- Existing components that meet a bond from the inserted atom. -/
noncomputable def toyTouchingComponents (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) : Finset (M.BondComponent T) := by
  classical
  exact (Finset.univ.filter fun n : M.AtomIn T => M.BondAdjacent q n.1).image
    (M.atomBondComponent T)

/-- Inclusion of the old degree-three atom carrier into the new carrier
induces its canonical map on connected components. -/
noncomputable def toyInsertComponentMap (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) :
    M.BondComponent T → M.BondComponent (insert q T) :=
  Quotient.map (fun n => ⟨n.1, Finset.mem_insert_of_mem n.2⟩)
    (fun _ _ h => toy_sameBondComponent_mono (Finset.subset_insert q T) h)

/-- Inserting an atom does not change the identity of the old component of
an atom unless that old component meets the inserted atom. -/
theorem toy_untouched_component_closed (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) (c : M.BondComponent T)
    (hc : c ∉ M.toyTouchingComponents T q) :
    ∀ n ∈ M.toySelectedComponentAtoms T {c}, ∀ m ∈ insert q T,
      M.BondAdjacent n m → m ∈ M.toySelectedComponentAtoms T {c} := by
  classical
  intro n hn m hm hnm
  have hnT := M.toySelectedComponentAtoms_subset T {c} hn
  have hnc : M.atomBondComponent T ⟨n, hnT⟩ = c := by
    simpa only [Finset.mem_singleton] using
      (M.mem_toySelectedComponentAtoms T {c} ⟨n, hnT⟩).mp hn
  rcases Finset.mem_insert.mp hm with rfl | hmT
  · exact False.elim (hc (Finset.mem_image.mpr
      ⟨⟨n, hnT⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, M.bondAdjacent_symm hnm⟩, hnc⟩))
  · exact M.toySelectedComponentAtoms_closed T {c} hn hmT hnm

/-- An untouched component cannot map to the new atom's component. -/
theorem toyInsertComponentMap_ne_inserted (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) (hq : q ∉ T)
    {c : M.BondComponent T} (hc : c ∉ M.toyTouchingComponents T q) :
    M.toyInsertComponentMap T q c ≠
      M.atomBondComponent (insert q T) ⟨q, Finset.mem_insert_self q T⟩ := by
  classical
  induction c using Quotient.inductionOn with
  | _ c =>
      intro heq
      have hsame := (M.bondComponentMk_eq_iff (insert q T) _ _).mp heq
      have hconn := (M.bondSimpleGraph_reachable_iff (insert q T) _ _).mpr hsame
      rw [SimpleGraph.reachable_iff_reflTransGen] at hconn
      have hclosed := M.toy_untouched_component_closed T q (M.atomBondComponent T c) hc
      have hcR : c.1 ∈ M.toySelectedComponentAtoms T {M.atomBondComponent T c} := by
        rw [M.mem_toySelectedComponentAtoms T _ c]
        exact Finset.mem_singleton.mpr rfl
      have hmem : ∀ {a b : M.AtomIn (insert q T)},
          Relation.ReflTransGen (M.bondSimpleGraph (insert q T)).Adj a b →
          a.1 ∈ M.toySelectedComponentAtoms T {M.atomBondComponent T c} →
          b.1 ∈ M.toySelectedComponentAtoms T {M.atomBondComponent T c} := by
        intro a b hab ha
        induction hab with
        | refl => exact ha
        | @tail b d _ hbd ih =>
            exact hclosed b.1 ih d.1 d.2
              (((M.bondSimpleGraph_adj (insert q T) b d).mp hbd).2)
      have hqR := hmem hconn hcR
      exact hq (M.toySelectedComponentAtoms_subset T _ hqR)

/-- The inclusion map is injective on all untouched old components. -/
theorem toyInsertComponentMap_injOn_untouched (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) :
    Set.InjOn (M.toyInsertComponentMap T q)
      {c : M.BondComponent T | c ∉ M.toyTouchingComponents T q} := by
  classical
  intro c hc d _ heq
  induction c using Quotient.inductionOn with
  | _ c =>
      induction d using Quotient.inductionOn with
      | _ d =>
          have hsame := (M.bondComponentMk_eq_iff (insert q T) _ _).mp heq
          have hconn := (M.bondSimpleGraph_reachable_iff (insert q T) _ _).mpr hsame
          rw [SimpleGraph.reachable_iff_reflTransGen] at hconn
          have hclosed := M.toy_untouched_component_closed T q
            (M.atomBondComponent T c) hc
          have hcR : c.1 ∈ M.toySelectedComponentAtoms T {M.atomBondComponent T c} := by
            rw [M.mem_toySelectedComponentAtoms T _ c]
            exact Finset.mem_singleton.mpr rfl
          have hmem : ∀ {a b : M.AtomIn (insert q T)},
              Relation.ReflTransGen (M.bondSimpleGraph (insert q T)).Adj a b →
              a.1 ∈ M.toySelectedComponentAtoms T {M.atomBondComponent T c} →
              b.1 ∈ M.toySelectedComponentAtoms T {M.atomBondComponent T c} := by
            intro a b hab ha
            induction hab with
            | refl => exact ha
            | @tail b e _ hbe ih =>
                exact hclosed b.1 ih e.1 e.2
                  (((M.bondSimpleGraph_adj (insert q T) b e).mp hbe).2)
          have hdR := hmem hconn hcR
          exact (Finset.mem_singleton.mp
            ((M.mem_toySelectedComponentAtoms T _ d).mp hdR)).symm

/-- Old touching components are covered by actual adjacent old atoms, so
there cannot be more touching components than neighbors. -/
theorem toyTouchingComponents_card_le (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) :
    (M.toyTouchingComponents T q).card ≤
      (T.filter fun n => M.BondAdjacent q n).card := by
  classical
  have h := Finset.card_image_le
    (s := Finset.univ.filter fun n : M.AtomIn T => M.BondAdjacent q n.1)
    (f := M.atomBondComponent T)
  have hcard : (Finset.univ.filter fun n : M.AtomIn T => M.BondAdjacent q n.1).card =
      (T.filter fun n => M.BondAdjacent q n).card := by
    apply Finset.card_bij (fun n _ => n.1)
    · intro n hn
      exact Finset.mem_filter.mpr ⟨n.2, (Finset.mem_filter.mp hn).2⟩
    · intro n _ m _ hnm
      exact Subtype.ext hnm
    · intro n hn
      exact ⟨⟨n, (Finset.mem_filter.mp hn).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hn).2⟩, rfl⟩
  exact hcard ▸ h

/-- The exact universal bound before the source substitutes the three-neighbor
capacity. This concerns the actual old and new induced component quotients. -/
theorem toy_componentNumber_insert_bound (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) (hq : q ∉ T) :
    M.bondComponentNumber T + 1 ≤ M.bondComponentNumber (insert q T) +
      (T.filter fun n => M.BondAdjacent q n).card := by
  classical
  let untouched := Finset.univ \ M.toyTouchingComponents T q
  let qcomp := M.atomBondComponent (insert q T) ⟨q, Finset.mem_insert_self q T⟩
  have hu : untouched.card ≤
      ((Finset.univ : Finset (M.BondComponent (insert q T))).erase qcomp).card := by
    apply Finset.card_le_card_of_injOn (M.toyInsertComponentMap T q)
    · intro c hc
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      exact M.toyInsertComponentMap_ne_inserted T q hq (Finset.mem_sdiff.mp hc).2
    · intro c hc d hd heq
      exact M.toyInsertComponentMap_injOn_untouched T q
        (Finset.mem_sdiff.mp hc).2 (Finset.mem_sdiff.mp hd).2 heq
  have hpartition := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (M.toyTouchingComponents T q))
  have hnew := Finset.card_erase_add_one (Finset.mem_univ qcomp)
  have htouch := M.toyTouchingComponents_card_le T q
  change (Finset.univ : Finset (M.BondComponent T)).card + 1 ≤
    (Finset.univ : Finset (M.BondComponent (insert q T))).card + _
  change (Finset.univ \ M.toyTouchingComponents T q).card ≤ _ at hu
  omega

/-- The local bound in (11.14): one new atom with at most three old
neighbors decreases the number of degree-three components by at most two. -/
theorem toy_componentNumber_insert_drop_le_two (M : RawIncidence)
    (T : Finset M.Atom) (q : M.Atom) (hq : q ∉ T)
    (hdegree : (T.filter fun n => M.BondAdjacent q n).card ≤ 3) :
    (M.bondComponentNumber T : ℤ) - M.bondComponentNumber (insert q T) ≤ 2 := by
  have h := M.toy_componentNumber_insert_bound T q hq
  omega

/-- With no O-atoms a port sees at most one other atom. Both incidences
are on the same original edge and the same opposite side. -/
theorem toy_seesAtom_unique (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {p : M.Port} {a b : M.Atom} (ha : M.SeesAtom p a) (hb : M.SeesAtom p b) : a = b := by
  rcases ha with ⟨hsideA, e, hea, hchainA⟩ | ⟨hsideA, e, hea, hchainA⟩
  · rcases hb with ⟨_, f, hfb, hchainB⟩ | ⟨hsideB, _, _, _⟩
    · have heqA := M.toy_oSerialChain_eq hC hchainA
      have heqB := M.toy_oSerialChain_eq hC hchainB
      rw [heqA] at hea
      rw [heqB] at hfb
      exact hpath.eq_atom_of_edgeAtAtomOnSide hea hfb
    · exact False.elim (Side.noConfusion (hsideA.symm.trans hsideB))
  · rcases hb with ⟨hsideB, _, _, _⟩ | ⟨_, f, hfb, hchainB⟩
    · exact False.elim (Side.noConfusion (hsideA.symm.trans hsideB))
    · have heqA := M.toy_oSerialChain_eq hC hchainA
      have heqB := M.toy_oSerialChain_eq hC hchainB
      rw [← heqA] at hea
      rw [← heqB] at hfb
      exact hpath.eq_atom_of_edgeAtAtomOnSide hea hfb

/-- Every actual surviving neighbor occupies a non-fixed port that sees it. -/
theorem toy_neighbor_nonFixed_port (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {q n : M.Atom}
    (hq : q ∈ S) (hn : n ∈ S) (hadj : M.BondAdjacent q n) :
    ∃ p : M.Port, p ∈ M.nonFixedPortsIn S q ∧ M.SeesAtom p n := by
  have hreg := M.isRegular_of_isCMolecule hC
  have hne : n ≠ q := by
    intro heq
    subst n
    rcases hadj with h | h <;> exact hacyclic q (Relation.TransGen.single h)
  rcases hadj with hparent | hparent
  · obtain ⟨p, hpatom, _, hintact, _, hsees⟩ :=
      (M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hq, hn, hparent⟩
    refine ⟨p, (M.mem_nonFixedPortsIn S q p).mpr ⟨hpatom, ?_⟩, hsees⟩
    exact M.portForm_ne_fixed_of_livePortIn hpath hreg
      ⟨hintact, n, M.mem_segmentAtoms_of_seesAtom hsees, hpatom ▸ hne⟩
  · obtain ⟨r, hratom, hrside, hrintact, _, hrsees⟩ :=
      (M.toy_ovParentIn_iff hpath hacyclic hC).mpr ⟨hn, hq, hparent⟩
    obtain ⟨p, hpatom, _, hsame, hsees⟩ :=
      M.exists_top_port_of_seesAtom_bottom hrside hrsees
    have hpsees : M.SeesAtom p n := hratom ▸ hsees
    refine ⟨p, (M.mem_nonFixedPortsIn S q p).mpr ⟨hpatom, ?_⟩, hpsees⟩
    exact M.portForm_ne_fixed_of_livePortIn hpath hreg
      ⟨(M.segmentIntact_congr S hsame).mp hrintact,
        n, M.mem_segmentAtoms_of_seesAtom hpsees, hpatom ▸ hne⟩

/-- The number of surviving neighbors is bounded by actual degree. The map
sends each neighbor to a live port and is injective by its opposite endpoint,
so no parallel-edge collapse is used for the count. -/
theorem toy_neighbor_card_le_degreeIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S : Finset M.Atom} {q : M.Atom} (hq : q ∈ S) :
    (S.filter fun n => M.BondAdjacent q n).card ≤ M.degreeIn S q := by
  classical
  let neighbors := S.filter fun n => M.BondAdjacent q n
  have hex (n : ↥neighbors) : ∃ p : M.Port,
      p ∈ M.nonFixedPortsIn S q ∧ M.SeesAtom p n.1 :=
    M.toy_neighbor_nonFixed_port hpath hacyclic hC hq
      (Finset.mem_filter.mp n.2).1 (Finset.mem_filter.mp n.2).2
  let f (n : ↥neighbors) : ↥(M.nonFixedPortsIn S q) :=
    ⟨Classical.choose (hex n), (Classical.choose_spec (hex n)).1⟩
  have hinj : Function.Injective f := by
    intro n m hnm
    apply Subtype.ext
    have hseesN := (Classical.choose_spec (hex n)).2
    have hseesM := (Classical.choose_spec (hex m)).2
    have heq : Classical.choose (hex n) = Classical.choose (hex m) :=
      congrArg Subtype.val hnm
    rw [← heq] at hseesM
    exact M.toy_seesAtom_unique hpath hC hseesN hseesM
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, degreeIn] using hcard

/-- Equation (11.14)'s per-component estimate after a boundary atom becomes
degree three. Its three-neighbor bound is derived from actual cut-state
ports; it is not an independent graph-degree hypothesis. -/
theorem toy_degreeThree_insertion_component_drop (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) {S T : Finset M.Atom} {q : M.Atom}
    (hTS : T ⊆ S) (hq : q ∈ S) (hqT : q ∉ T) (hdegree : M.degreeIn S q = 3) :
    (M.bondComponentNumber T : ℤ) - M.bondComponentNumber (insert q T) ≤ 2 := by
  apply M.toy_componentNumber_insert_drop_le_two T q hqT
  have hsub : (T.filter fun n => M.BondAdjacent q n) ⊆
      S.filter fun n => M.BondAdjacent q n := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hTS (Finset.mem_filter.mp hn).1,
      (Finset.mem_filter.mp hn).2⟩
  exact (Finset.card_le_card hsub).trans
    ((M.toy_neighbor_card_le_degreeIn hpath hacyclic hC hq).trans_eq hdegree)

end Boltzmann.Molecule.RawIncidence
