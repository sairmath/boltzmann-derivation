module

public import Boltzmann.Molecule.Cutting.ToyForest
public import Boltzmann.Molecule.Cutting.ToyModels

/-!
# Section 11: induced component counts after a connected cut

Locked source: arXiv:2408.07818v3, printed pages 117–118,
Proposition 11.19 and equation (11.13).

The attachment equivalence is obtained from actual boundary atoms and induced
paths. Cardinality conclusions are derived only after the maps and their
injectivity and surjectivity have been proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A path from inside a cut to outside has a last boundary crossing, whose
outside endpoint reaches the final atom using only the complement. -/
theorem toy_last_boundary_on_path (M : RawIncidence)
    {S A : Finset M.Atom} {a r : M.AtomIn S}
    (hpath : Relation.ReflTransGen (M.bondSimpleGraph S).Adj a r)
    (ha : a.1 ∈ A) (hr : r.1 ∉ A) :
    ∃ q : M.AtomIn (S \ A),
      (∃ b ∈ A, M.BondAdjacent b q.1) ∧
      M.SameBondComponentWithin (S \ A) q ⟨r.1, Finset.mem_sdiff.mpr ⟨r.2, hr⟩⟩ := by
  induction hpath with
  | refl => exact False.elim (hr ha)
  | @tail c d _ hcd ih =>
      have hbond := ((M.bondSimpleGraph_adj S c d).mp hcd).2
      by_cases hc : c.1 ∈ A
      · exact ⟨⟨d.1, Finset.mem_sdiff.mpr ⟨d.2, hr⟩⟩,
          ⟨c.1, hc, hbond⟩, Relation.EqvGen.refl _⟩
      · obtain ⟨q, hq, hqc⟩ := ih hc
        exact ⟨q, hq, Relation.EqvGen.trans _ _ _ hqc
          (Relation.EqvGen.rel _ _ hbond)⟩

/-- In a connected molecule, every component remaining after a nonempty cut
has an actual boundary atom. -/
theorem toyBoundaryComponent_surjective (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hconn : (M.bondSimpleGraph S).Preconnected) :
    Function.Surjective (M.toyBoundaryComponent S A) := by
  classical
  intro component
  obtain ⟨a, ha⟩ := hA
  let r : M.AtomIn (S \ A) := Quotient.out component
  let aS : M.AtomIn S := ⟨a, hAS ha⟩
  let rS : M.AtomIn S := ⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩
  have hpath := hconn aS rS
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  obtain ⟨q, hqboundary, hqr⟩ := M.toy_last_boundary_on_path hpath ha
    (Finset.mem_sdiff.mp r.2).2
  let qB : ↥(M.toyBoundaryAtoms S A) :=
    ⟨q.1, Finset.mem_filter.mpr ⟨q.2, hqboundary⟩⟩
  refine ⟨qB, ?_⟩
  have heq : M.atomBondComponent (S \ A) q = M.atomBondComponent (S \ A) r :=
    (M.bondComponentMk_eq_iff (S \ A) q r).mpr hqr
  exact heq.trans (Quotient.out_eq component)

/-- Lemma 11.6 for a connected initial carrier: the canonical boundary map
is a bijection onto every component of the remaining molecule. -/
noncomputable def toyBoundaryAllComponentsEquiv (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hconn : (M.bondSimpleGraph S).Preconnected) :
    ↥(M.toyBoundaryAtoms S A) ≃ M.BondComponent (S \ A) :=
  Equiv.ofBijective (M.toyBoundaryComponent S A)
    ⟨M.toyBoundaryComponent_injective hAS hforest hAconn,
      M.toyBoundaryComponent_surjective hAS hA hconn⟩

/-- The exact complement component count underlying (11.13), obtained from
the already-proved attachment bijection. -/
theorem toy_componentNumber_sdiff_eq_boundary_card (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hconn : (M.bondSimpleGraph S).Preconnected) :
    M.bondComponentNumber (S \ A) = (M.toyBoundaryAtoms S A).card := by
  classical
  have h := Fintype.card_congr
    (M.toyBoundaryAllComponentsEquiv hAS hA hforest hAconn hconn)
  simpa only [Fintype.card_coe, bondComponentNumber] using h.symm

/-- Every pair of atoms in a connected induced carrier gives the same
existing component quotient value. -/
theorem toy_atomBondComponent_eq_of_preconnected (M : RawIncidence)
    {S : Finset M.Atom} (hconn : (M.bondSimpleGraph S).Preconnected)
    (a b : M.AtomIn S) : M.atomBondComponent S a = M.atomBondComponent S b :=
  (M.bondComponentMk_eq_iff S a b).mpr
    ((M.bondSimpleGraph_reachable_iff S a b).mp (hconn a b))

/-- A nonempty connected induced carrier has exactly one component. -/
theorem toy_bondComponentNumber_eq_one (M : RawIncidence)
    {S : Finset M.Atom} (hS : S.Nonempty)
    (hconn : (M.bondSimpleGraph S).Preconnected) : M.bondComponentNumber S = 1 := by
  classical
  obtain ⟨a, ha⟩ := hS
  letI : Nonempty (M.BondComponent S) := ⟨M.atomBondComponent S ⟨a, ha⟩⟩
  letI : Subsingleton (M.BondComponent S) := ⟨by
    intro c d
    induction c using Quotient.inductionOn with
    | _ c =>
        induction d using Quotient.inductionOn with
        | _ d => exact M.toy_atomBondComponent_eq_of_preconnected hconn c d⟩
  exact Fintype.card_eq_one_iff.mpr ⟨M.atomBondComponent S ⟨a, ha⟩,
    fun c => Subsingleton.elim _ _⟩

/-- Equation (11.13) before discarding the one-mark components: `μ` here is
the actual boundary cardinality, not a count postulated for the result. -/
theorem toy_component_difference_after_connected_cut (M : RawIncidence)
    {S A : Finset M.Atom} (hAS : A ⊆ S) (hA : A.Nonempty)
    (hforest : (M.bondSimpleGraph S).IsAcyclic)
    (hAconn : (M.bondSimpleGraph A).Preconnected)
    (hconn : (M.bondSimpleGraph S).Preconnected) :
    (M.bondComponentNumber S : ℤ) - M.bondComponentNumber (S \ A) =
      1 - (M.toyBoundaryAtoms S A).card := by
  rw [M.toy_bondComponentNumber_eq_one (hA.mono hAS) hconn,
    M.toy_componentNumber_sdiff_eq_boundary_card hAS hA hforest hAconn hconn]
  norm_num

/-- Restricting to a union of full components preserves every induced path
between its atoms. The closure hypothesis refers to actual adjacent atoms. -/
theorem toy_sameBondComponent_restrict_closed (M : RawIncidence)
    {S R : Finset M.Atom}
    (hclosed : ∀ n ∈ R, ∀ m ∈ S, M.BondAdjacent n m → m ∈ R)
    {a b : M.AtomIn S} (hab : M.SameBondComponentWithin S a b)
    (ha : a.1 ∈ R) (hb : b.1 ∈ R) :
    M.SameBondComponentWithin R ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  have hmem : ∀ {a b : M.AtomIn S}, M.SameBondComponentWithin S a b →
      (a.1 ∈ R ↔ b.1 ∈ R) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
        exact ⟨fun ha => hclosed a.1 ha b.1 b.2 hab,
          fun hb => hclosed b.1 hb a.1 a.2 (M.bondAdjacent_symm hab)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  induction hab with
  | rel a b hab => exact Relation.EqvGen.rel _ _ hab
  | refl => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ (ih hb ha)
  | trans a b c hab _ ih₁ ih₂ =>
      have hb' := (hmem hab).mp ha
      exact Relation.EqvGen.trans _ _ _ (ih₁ ha hb') (ih₂ hb' hb)

/-- The union of a specified finite family of the existing induced components.
The selected quotient identities are retained explicitly. -/
noncomputable def toySelectedComponentAtoms (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) : Finset M.Atom := by
  classical
  exact S.filter fun n => ∃ hn : n ∈ S, M.atomBondComponent S ⟨n, hn⟩ ∈ C

/-- Membership in the selected union is membership of the actual component
of the displayed atom. -/
theorem mem_toySelectedComponentAtoms (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) (n : M.AtomIn S) :
    n.1 ∈ M.toySelectedComponentAtoms S C ↔ M.atomBondComponent S n ∈ C := by
  classical
  simp [toySelectedComponentAtoms, n.2]

/-- A selected component union is a subset of its original surviving carrier. -/
theorem toySelectedComponentAtoms_subset (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) :
    M.toySelectedComponentAtoms S C ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- All neighbors in the original carrier stay in the same selected component
union. This is the path closure needed before comparing quotient counts. -/
theorem toySelectedComponentAtoms_closed (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S))
    {n m : M.Atom} (hn : n ∈ M.toySelectedComponentAtoms S C)
    (hm : m ∈ S) (hnm : M.BondAdjacent n m) :
    m ∈ M.toySelectedComponentAtoms S C := by
  have hnS := M.toySelectedComponentAtoms_subset S C hn
  rw [M.mem_toySelectedComponentAtoms S C ⟨m, hm⟩]
  have heq : M.atomBondComponent S ⟨n, hnS⟩ = M.atomBondComponent S ⟨m, hm⟩ :=
    (M.bondComponentMk_eq_iff S _ _).mpr (Relation.EqvGen.rel _ _ hnm)
  exact heq ▸ (M.mem_toySelectedComponentAtoms S C ⟨n, hnS⟩).mp hn

/-- Inclusion of a selected component union induces an actual quotient map
back to the displayed selected component identities. -/
noncomputable def toySelectedComponentMap (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) :
    M.BondComponent (M.toySelectedComponentAtoms S C) → ↥C :=
  Quotient.lift (fun n =>
    ⟨M.atomBondComponent S ⟨n.1, M.toySelectedComponentAtoms_subset S C n.2⟩,
      (M.mem_toySelectedComponentAtoms S C
        ⟨n.1, M.toySelectedComponentAtoms_subset S C n.2⟩).mp n.2⟩)
    (fun _ _ hab => Subtype.ext
      ((M.bondComponentMk_eq_iff S _ _).mpr
        (toy_sameBondComponent_mono (M.toySelectedComponentAtoms_subset S C) hab)))

/-- No components are merged by including a union of full components. -/
theorem toySelectedComponentMap_injective (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) :
    Function.Injective (M.toySelectedComponentMap S C) := by
  intro c d
  induction c using Quotient.inductionOn with
  | _ c =>
      induction d using Quotient.inductionOn with
      | _ d =>
          intro heq
          apply (M.bondComponentMk_eq_iff _ _ _).mpr
          have heq' := congrArg Subtype.val heq
          have hsame := (M.bondComponentMk_eq_iff S _ _).mp heq'
          exact M.toy_sameBondComponent_restrict_closed
            (fun _ hn _ hm hnm => M.toySelectedComponentAtoms_closed S C hn hm hnm)
            hsame c.2 d.2

/-- Every selected component has its own original representative in the
selected union, giving surjectivity without any cardinality assumption. -/
theorem toySelectedComponentMap_surjective (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) :
    Function.Surjective (M.toySelectedComponentMap S C) := by
  intro c
  let n : M.AtomIn S := Quotient.out c.1
  have hn : n.1 ∈ M.toySelectedComponentAtoms S C := by
    rw [M.mem_toySelectedComponentAtoms S C n]
    change Quotient.mk (M.bondComponentSetoid S) (Quotient.out c.1) ∈ C
    rw [Quotient.out_eq]
    exact c.2
  refine ⟨M.atomBondComponent _ ⟨n.1, hn⟩, Subtype.ext ?_⟩
  exact Quotient.out_eq c.1

/-- The component count of a union of selected whole components equals the
number of selected identities, derived from the inclusion map's bijectivity. -/
theorem toy_componentNumber_selected_eq (M : RawIncidence)
    (S : Finset M.Atom) (C : Finset (M.BondComponent S)) :
    M.bondComponentNumber (M.toySelectedComponentAtoms S C) = C.card := by
  classical
  let e := Equiv.ofBijective (M.toySelectedComponentMap S C)
    ⟨M.toySelectedComponentMap_injective S C, M.toySelectedComponentMap_surjective S C⟩
  simpa only [bondComponentNumber, Fintype.card_coe] using Fintype.card_congr e

/-- Equation (11.13) with `μ` the number of retained components after cleanup.
`C` may, in particular, select exactly those complement components containing
at least two degree-three atoms. Each retained atom is specified by its
original component identity. -/
theorem toy_component_difference_retaining_components (M : RawIncidence)
    {S B : Finset M.Atom} (hS : S.Nonempty)
    (hconn : (M.bondSimpleGraph S).Preconnected)
    (C : Finset (M.BondComponent (S \ B))) :
    (M.bondComponentNumber S : ℤ) -
        M.bondComponentNumber (M.toySelectedComponentAtoms (S \ B) C) =
      1 - C.card := by
  rw [M.toy_bondComponentNumber_eq_one hS hconn,
    M.toy_componentNumber_selected_eq]
  norm_num

end Boltzmann.Molecule.RawIncidence
