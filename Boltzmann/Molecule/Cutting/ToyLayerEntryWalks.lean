module

public import Boltzmann.Molecule.Cutting.ToyLayerEntryPaths

/-!
# Actual first entry along a path without repeated vertices

Deleting repeated vertices is used only to select a path. Every step is then
given an original bond identity. Its first departure from the middle region
has a continuation avoiding that very entry bond.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

variable {M : RawIncidence}

/-- Connectivity in a literal edge subgraph gives a directed sequence of
its actual undirected bonds. The kept-edge condition proves avoidance. -/
theorem toy_avoiding_walk_of_kept_connected
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (entry : M.BondEdge) (kept : Finset (M.BondIn orientation A))
    (hkept : ∀ edge ∈ kept, edge.1 ≠ entry)
    {first last : M.AtomIn A}
    (hconn : ((M.inducedBondMultigraph orientation A).edgeSubgraph kept).SameComponent first last) :
    Relation.ReflTransGen
      (fun a b : M.AtomIn A => ∃ bond : M.BondIn orientation A,
        bond.1 ≠ entry ∧ M.BondConnectsWithin orientation A bond a b) first last := by
  let R := fun a b : M.AtomIn A => ∃ bond : M.BondIn orientation A,
    bond.1 ≠ entry ∧ M.BondConnectsWithin orientation A bond a b
  letI : Std.Symm R := ⟨by
    intro a b hab
    obtain ⟨bond, hne, hconnect⟩ := hab
    refine ⟨bond, hne, ?_⟩
    exact hconnect.elim Or.inr Or.inl⟩
  change Relation.ReflTransGen R first last
  rw [← Relation.EqvGen.eqvGen_eq_reflTransGen]
  induction hconn with
  | rel a b hab =>
      obtain ⟨bond, hconnect⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨bond.1, hkept bond.1 bond.2,
        (M.inducedBondMultigraph_connects_iff orientation A bond.1 a b).mp hconnect⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A bond absent from an induced carrier is avoided by every constructed
component path inside that carrier. -/
theorem toy_avoiding_walk_of_noninternal
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (entry : M.BondEdge) (hentry : entry ∉ M.bondsWithin orientation A)
    {first last : M.AtomIn A} (hconn : M.SameBondComponentWithin A first last) :
    Relation.ReflTransGen
      (fun a b : M.AtomIn A => ∃ bond : M.BondIn orientation A,
        bond.1 ≠ entry ∧ M.BondConnectsWithin orientation A bond a b) first last := by
  apply M.toy_avoiding_walk_of_kept_connected orientation A entry Finset.univ
    (fun edge _ heq => hentry (heq ▸ edge.2))
  induction hconn with
  | rel a b hab =>
      obtain ⟨bond, hconnect⟩ := (M.bondAdjacent_iff_exists_bondIn_connects orientation A a b).mp hab
      exact Relation.EqvGen.rel _ _ ⟨⟨bond, Finset.mem_univ _⟩,
        (M.inducedBondMultigraph_connects_iff orientation A bond a b).mpr hconnect⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- An actual graph path that avoids an endpoint of a bond avoids that bond
identity at every step. -/
theorem toy_avoiding_walk_of_nonincident_support
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    (entry : M.BondEdge) (hparent : orientation.parentAtom entry ∈ A)
    {first last : M.AtomIn A} (walk : (M.bondSimpleGraph A).Walk first last)
    (havoid : (⟨orientation.parentAtom entry, hparent⟩ : M.AtomIn A) ∉ walk.support) :
    Relation.ReflTransGen
      (fun a b : M.AtomIn A => ∃ bond : M.BondIn orientation A,
        bond.1 ≠ entry ∧ M.BondConnectsWithin orientation A bond a b) first last := by
  induction walk with
  | nil => exact Relation.ReflTransGen.refl
  | @cons first next last hadj tail ih =>
      have hfirst : (⟨orientation.parentAtom entry, hparent⟩ : M.AtomIn A) ≠ first := by
        intro heq
        exact havoid (by simp [heq])
      have htail : (⟨orientation.parentAtom entry, hparent⟩ : M.AtomIn A) ∉ tail.support := by
        intro hmem
        exact havoid (List.mem_cons_of_mem _ hmem)
      obtain ⟨bond, hbond⟩ := (M.bondAdjacent_iff_exists_bondIn_connects orientation A first next).mp
        ((M.bondSimpleGraph_adj A first next).mp hadj).2
      have hne : bond.1 ≠ entry := by
        intro heq
        have hconnect := hbond
        change (orientation.parentAtom bond.1 = first.1 ∧ orientation.childAtom bond.1 = next.1) ∨
          (orientation.parentAtom bond.1 = next.1 ∧ orientation.childAtom bond.1 = first.1) at hconnect
        rw [heq] at hconnect
        rcases hconnect with hforward | hbackward
        · exact hfirst (Subtype.ext hforward.1)
        · exact htail ((Subtype.ext hbackward.1 :
            (⟨orientation.parentAtom entry, hparent⟩ : M.AtomIn A) = next) ▸ tail.start_mem_support)
      exact Relation.ReflTransGen.head ⟨bond, hne, hbond⟩ (ih htail)

/-- Enlarge only the atom carrier of an edge-avoiding walk. Each original
bond and its orientation are retained. -/
theorem toy_avoiding_walk_mono
    (orientation : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (hsubset : A ⊆ S) (entry : M.BondEdge) {first last : M.AtomIn A}
    (walk : Relation.ReflTransGen
      (fun a b : M.AtomIn A => ∃ bond : M.BondIn orientation A,
        bond.1 ≠ entry ∧ M.BondConnectsWithin orientation A bond a b) first last) :
    Relation.ReflTransGen
      (fun a b : M.AtomIn S => ∃ bond : M.BondIn orientation S,
        bond.1 ≠ entry ∧ M.BondConnectsWithin orientation S bond a b)
      ⟨first.1, hsubset first.2⟩ ⟨last.1, hsubset last.2⟩ := by
  induction walk with
  | refl => exact Relation.ReflTransGen.refl
  | @tail last next hprefix step ih =>
      obtain ⟨bond, hne, hconnect⟩ := step
      have hendpoints := (M.mem_bondsWithin orientation A bond.1).mp bond.2
      let actual : M.BondIn orientation S := ⟨bond.1,
        (M.mem_bondsWithin orientation S bond.1).mpr ⟨hsubset hendpoints.1, hsubset hendpoints.2⟩⟩
      exact Relation.ReflTransGen.tail ih ⟨actual, hne, hconnect⟩

/-- The first departure from the middle region along a path with no
repeated vertices gives an entry and an actual continuation that avoids it.
The pre-entry component remains inside the middle atom carrier. -/
theorem toy_first_entry_of_path
    (orientation : M.BondOrientationWellFormed) (middle lower : Finset M.Atom)
    (hdisjoint : Disjoint middle lower)
    (hdirection : ∀ parent ∈ lower, ∀ child ∈ middle, ¬ M.Parent parent child)
    (first last : M.AtomIn (middle ∪ lower)) (hfirst : first.1 ∈ middle)
    (walk : (M.bondSimpleGraph (middle ∪ lower)).Walk first last) (hpath : walk.IsPath)
    (hseparate : ∀ hlast : last.1 ∈ middle,
      ¬ M.SameBondComponentWithin middle ⟨first.1, hfirst⟩ ⟨last.1, hlast⟩) :
    ∃ entry : M.BondEdge, ∃ hparent : orientation.parentAtom entry ∈ middle,
      ∃ hchild : orientation.childAtom entry ∈ lower,
      M.SameBondComponentWithin middle ⟨first.1, hfirst⟩ ⟨orientation.parentAtom entry, hparent⟩ ∧
      Relation.ReflTransGen
        (fun a b : M.AtomIn (middle ∪ lower) => ∃ bond : M.BondIn orientation (middle ∪ lower),
          bond.1 ≠ entry ∧ M.BondConnectsWithin orientation (middle ∪ lower) bond a b)
        ⟨orientation.childAtom entry, Finset.mem_union_right middle hchild⟩ last := by
  induction walk with
  | nil => exact False.elim (hseparate hfirst (Relation.EqvGen.refl _))
  | @cons first next last hadj tail ih =>
      have htailPath := (SimpleGraph.Walk.cons_isPath_iff hadj tail).mp hpath
      have hbondAdj := ((M.bondSimpleGraph_adj (middle ∪ lower) first next).mp hadj).2
      rcases Finset.mem_union.mp next.2 with hnextMiddle | hnextLower
      · have hstep : M.SameBondComponentWithin middle ⟨first.1, hfirst⟩ ⟨next.1, hnextMiddle⟩ :=
          Relation.EqvGen.rel _ _ hbondAdj
        obtain ⟨entry, hp, hc, hsame, hwalk⟩ := ih hnextMiddle htailPath.1
          (fun hlast hconn => hseparate hlast (Relation.EqvGen.trans _ _ _ hstep hconn))
        exact ⟨entry, hp, hc, Relation.EqvGen.trans _ _ _ hstep hsame, hwalk⟩
      · obtain ⟨bond, hconnect⟩ :=
          (M.bondAdjacent_iff_exists_bondIn_connects orientation (middle ∪ lower) first next).mp hbondAdj
        have hp : orientation.parentAtom bond.1 = first.1 := by
          rcases hconnect with hforward | hbackward
          · exact hforward.1
          · exact False.elim (hdirection _ (hbackward.1 ▸ hnextLower) _ (hbackward.2 ▸ hfirst)
              ⟨bond.1.1, orientation.parentVia_endpoints bond.1⟩)
        have hc : orientation.childAtom bond.1 = next.1 := by
          rcases hconnect with hforward | hbackward
          · exact hforward.2
          · exact False.elim (Finset.disjoint_left.mp hdisjoint
              (hp ▸ hfirst) (hbackward.1 ▸ hnextLower))
        have hparent : orientation.parentAtom bond.1 ∈ middle := hp ▸ hfirst
        have hchild : orientation.childAtom bond.1 ∈ lower := hc ▸ hnextLower
        have havoids := M.toy_avoiding_walk_of_nonincident_support orientation (middle ∪ lower) bond.1
          (Finset.mem_union_left lower hparent) tail
          (by simpa only [show (⟨orientation.parentAtom bond.1,
            Finset.mem_union_left lower hparent⟩ : M.AtomIn (middle ∪ lower)) = first from Subtype.ext hp]
            using htailPath.2)
        refine ⟨bond.1, hparent, hchild, ?_, ?_⟩
        · have heq : (⟨orientation.parentAtom bond.1, hparent⟩ : M.AtomIn middle) =
              ⟨first.1, hfirst⟩ := Subtype.ext hp
          rw [heq]
          exact Relation.EqvGen.refl _
        · simpa only [show (⟨orientation.childAtom bond.1,
            Finset.mem_union_right middle hchild⟩ : M.AtomIn (middle ∪ lower)) = next from Subtype.ext hc]
            using havoids

end
end Boltzmann.Molecule.RawIncidence
