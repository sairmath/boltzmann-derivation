module

public import Boltzmann.Molecule.Cutting.ToyChildBound
public import Boltzmann.Molecule.Cutting.ToyProper

/-!
# The lowest atoms used in Propositions 11.7 and 11.14

Locked source: arXiv:2408.07818v3, printed pages 106--107 and 113.
A component of the original induced carrier `X` has at most one atom without
an `X` child, provided each `X` atom has at most one `X` child. The injection
below sends each such atom to its actual induced component class.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- The Figure 27 path argument: in a carrier with at most one child per
atom, two childless atoms in the same actual induced component coincide. -/
theorem toy_childless_eq_of_same_component (M : RawIncidence)
    {X : Finset M.Atom}
    (hchild : ∀ n ∈ X, ∀ a ∈ X, ∀ b ∈ X,
      M.Parent n a → M.Parent n b → a = b)
    (a b : M.AtomIn X) (hconn : M.SameBondComponentWithin X a b)
    (ha : ∀ c ∈ X, ¬ M.Parent a.1 c)
    (hb : ∀ c ∈ X, ¬ M.Parent b.1 c) : a = b := by
  let R : M.AtomIn X → M.AtomIn X → Prop := fun n c => M.Parent n.1 c.1
  have step (n m : M.AtomIn X) (hnm : M.BondAdjacent n.1 m.1)
      (hn : Relation.ReflTransGen R n a) : Relation.ReflTransGen R m a := by
    rcases hnm with hnm | hmn
    · rcases hn.cases_head with heq | ⟨c, hnc, hca⟩
      · subst n
        exact False.elim (ha m.1 m.2 hnm)
      · have heq : m = c := Subtype.ext (hchild n.1 n.2 m.1 m.2 c.1 c.2 hnm hnc)
        exact heq ▸ hca
    · exact hn.head hmn
  have flow_iff : ∀ n m : M.AtomIn X, M.SameBondComponentWithin X n m →
      (Relation.ReflTransGen R n a ↔ Relation.ReflTransGen R m a) := by
    intro n m hnm
    induction hnm with
    | rel n m hnm => exact ⟨step n m hnm, step m n hnm.symm⟩
    | refl => exact Iff.rfl
    | symm n m _ ih => exact ih.symm
    | trans n m q _ _ ihnm ihmq => exact ihnm.trans ihmq
  have hba := (flow_iff a b hconn).mp Relation.ReflTransGen.refl
  exact (Relation.reflTransGen_iff_eq (fun c => hb c.1 c.2)).mp hba

/-- The original childless atoms inject into the original induced components
of `X`. No equivalence is inferred from the cardinality conclusion. -/
theorem toy_childless_card_le_components (M : RawIncidence)
    (X : Finset M.Atom)
    (hchild : ∀ n ∈ X, ∀ a ∈ X, ∀ b ∈ X,
      M.Parent n a → M.Parent n b → a = b) :
    (X.filter fun n => ∀ c ∈ X, ¬ M.Parent n c).card ≤ M.bondComponentNumber X := by
  let K := X.filter fun n => ∀ c ∈ X, ¬ M.Parent n c
  let f (n : ↥K) : M.BondComponent X :=
    M.atomBondComponent X ⟨n.1, (Finset.mem_filter.mp n.2).1⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hc := (M.bondComponentMk_eq_iff X _ _).mp hab
    have heq := M.toy_childless_eq_of_same_component hchild _ _ hc
      (Finset.mem_filter.mp a.2).2 (Finset.mem_filter.mp b.2).2
    exact Subtype.ext (congrArg (fun z : M.AtomIn X => z.1) heq)
  simpa only [K, Fintype.card_coe, bondComponentNumber] using Fintype.card_le_of_injective f hf


/-- Two bottom ports support at most two distinct child atoms. The map is
an actual live port at each child bond, with injectivity from path uniqueness. -/
theorem toy_children_card_le_two (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts) (n : M.Atom) :
    (M.toyChildren n).card ≤ 2 := by
  have ports (c : ↥(M.toyChildren n)) := M.toy_child_live_bottom_port hpath hacyclic hC
    (Finset.mem_univ n) (Finset.mem_univ c.1) (Finset.mem_filter.mp c.2).2
  let f (c : ↥(M.toyChildren n)) : M.Port := Classical.choose (ports c)
  have hf (c : ↥(M.toyChildren n)) := Classical.choose_spec (ports c)
  have hmem (c : ↥(M.toyChildren n)) : f c ∈ M.bottomPortsAt n :=
    (M.mem_bottomPortsAt n (f c)).mpr ⟨(hf c).1, (hf c).2.1⟩
  have hinj : Function.Injective f := by
    intro c d heq
    have hc : M.EdgeAtAtomOnSide c.1 .top (M.portEdge (f c)) := (hf c).2.2.2
    have hd : M.EdgeAtAtomOnSide d.1 .top (M.portEdge (f d)) := (hf d).2.2.2
    rw [← heq] at hd
    exact Subtype.ext (hpath.eq_atom_of_edgeAtAtomOnSide hc hd)
  have hcard := Fintype.card_le_of_injective
    (fun c : ↥(M.toyChildren n) => (⟨f c, hmem c⟩ : ↥(M.bottomPortsAt n)))
    (fun _ _ heq => hinj (congrArg Subtype.val heq))
  simpa only [Fintype.card_coe, M.card_bottomPortsAt hbottom n] using hcard

/-- An upper atom with a cross bond has at most one child in the original
`X`. The second bottom port is occupied by its actual lower child. -/
theorem toyX_child_unique (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hdis : Disjoint U D) {n a b : M.Atom}
    (hn : n ∈ M.toyX orientation U D)
    (ha : a ∈ M.toyX orientation U D) (hb : b ∈ M.toyX orientation U D)
    (hna : M.Parent n a) (hnb : M.Parent n b) : a = b := by
  obtain ⟨_, e, he⟩ := (M.mem_toyX orientation U D n).mp hn
  obtain ⟨hecross, hen⟩ := (M.mem_toyCrossAt orientation U D n e).mp he
  have heD := ((M.mem_toyCrossBonds orientation U D e).mp hecross).2
  let d := orientation.childAtom e
  have hnd : M.Parent n d := hen ▸ ⟨e.1, orientation.parentVia_endpoints e⟩
  have haU := ((M.mem_toyX orientation U D a).mp ha).1
  have hbU := ((M.mem_toyX orientation U D b).mp hb).1
  have had : a ≠ d := fun heq => Finset.disjoint_left.mp hdis haU (heq ▸ heD)
  have hbd : b ≠ d := fun heq => Finset.disjoint_left.mp hdis hbU (heq ▸ heD)
  by_contra hab
  have hsub : {a, b, d} ⊆ M.toyChildren n := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hc with rfl | rfl | rfl
    · exact hna
    · exact hnb
    · exact hnd
  have hcard := (Finset.card_le_card hsub).trans
    (M.toy_children_card_le_two hpath hacyclic hC hbottom n)
  have hthree : ({a, b, d} : Finset M.Atom).card = 3 := by simp [hab, had, hbd]
  omega

/-- The Figure 27 component bound for the actual fixed `X`, with the
one-child premise discharged from the original cross-bond carriers. -/
theorem toyX_childless_card_le_components (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {U D : Finset M.Atom}
    (hdis : Disjoint U D) :
    ((M.toyX orientation U D).filter fun n =>
      ∀ c ∈ M.toyX orientation U D, ¬ M.Parent n c).card ≤
      M.bondComponentNumber (M.toyX orientation U D) := by
  apply M.toy_childless_card_le_components
  intro n hn a ha b hb hna hnb
  exact M.toyX_child_unique hpath hacyclic hC hbottom orientation hdis hn ha hb hna hnb


/-- Every surviving atom adjacent to an already cut atom has degree at most
three. The proof identifies an actual newly fixed port in the original cut. -/
theorem toy_degree_le_three_of_cut_neighbor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {n c : M.Atom}
    (hn : n ∈ S) (hc : c ∉ S) (hadj : M.BondAdjacent c n) : M.degreeIn S n ≤ 3 := by
  have hnew := M.toy_boundary_newlyFixed_nonempty hpath hacyclic hC
    (Finset.subset_univ (Finset.univ \ S))
    (show c ∈ Finset.univ \ S by simp [hc])
    (show n ∈ Finset.univ \ (Finset.univ \ S) by simpa using hn) hadj
  have heq : Finset.univ \ (Finset.univ \ S) = S := by ext x; simp
  rw [heq] at hnew
  have hpos := Finset.card_pos.mpr hnew
  have hdrop := M.degreeIn_add_card_newlyFixedPortsAt hpath
    (M.isRegular_of_isCMolecule hC) (Finset.subset_univ S) hn
  have hfour := M.degreeIn_add_card_fixedPortsIn htop hbottom Finset.univ n
  omega

/-- A degree-four atom selected lowest among the surviving part of `X` had
no `X` child even before cutting began. -/
theorem toy_lowest_four_childless (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S X : Finset M.Atom} {n : M.Atom}
    (hlow : M.IsLowestIn (S ∩ X) n) (h4 : M.degreeIn S n = 4) :
    ∀ c ∈ X, ¬ M.Parent n c := by
  intro c hc hparent
  by_cases hcS : c ∈ S
  · exact hlow.2 c (Finset.mem_inter.mpr ⟨hcS, hc⟩) (M.precedes_of_parent hparent)
  · have hle := M.toy_degree_le_three_of_cut_neighbor hpath hacyclic hC htop hbottom
      (Finset.mem_inter.mp hlow.1).1 hcS (Or.inr hparent)
    omega

end Boltzmann.Molecule.RawIncidence
