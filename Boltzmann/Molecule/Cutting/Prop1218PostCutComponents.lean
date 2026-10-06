module

public import Boltzmann.Molecule.Cutting.PostCutAdjacency
public import Boltzmann.Molecule.Cutting.Prop1218GoodConnections

/-!
# Section 13: good UD connections through surviving bonds

Source: arXiv:2408.07818v3, printed pages 151 and 166--167, and
Explanation.pdf, item 2. The ambient and post-cut components need not agree
on a nonfull component. The needed statement is instead that the good-UD
predicate agrees with its surviving-bond interpretation when every lower
atom has degree at least three. A nonfull *post-cut* component then supplies
a degree-three witness reachable through surviving bonds. A full post-cut
component equals its ambient component, so an existing companion connection
can be used in that case.

The old predicate and consumers are unchanged. The equivalence below is a
proved bridge, not an input certificate. It closes the component-semantics
gap for the degree regime used in the preceding retention theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A full component defined using surviving bonds is also an ambient
component on the same carrier. Fullness prevents a deleted boundary bond. -/
theorem p1218_postCutComponent_eq_of_postCutFull
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S A : Finset M.Atom}
    {a : M.AtomIn A}
    (hfull : M.r106IsFullIn S (M.postCutComponentOfAtomIn S A a)) :
    M.postCutComponentOfAtomIn S A a = M.componentOfAtomIn A a := by
  classical
  have closed {x y : M.AtomIn A}
      (hx : x.1 ∈ M.postCutComponentOfAtomIn S A a)
      (hxy : M.BondAdjacent x.1 y.1) :
      y.1 ∈ M.postCutComponentOfAtomIn S A a := by
    have hadj := M.postCutBondAdjacent_of_bondAdjacent_of_degreeIn
      hpath htop hbottom (hfull x.1 hx) hxy
    obtain ⟨_, hxa⟩ := (M.mem_postCutComponentOfAtomIn S A a x.1).mp hx
    exact (M.mem_postCutComponentOfAtomIn S A a y.1).mpr ⟨y.2,
      M.postCutSameComponentWithin_trans
        (M.postCutSameComponentWithin_rel y x (M.postCutBondAdjacent_symm hadj)) hxa⟩
  have stable {x y : M.AtomIn A} (h : M.SameBondComponentWithin A x y) :
      (x.1 ∈ M.postCutComponentOfAtomIn S A a ↔
        y.1 ∈ M.postCutComponentOfAtomIn S A a) := by
    induction h with
    | rel x y hxy => exact ⟨fun hx => closed hx hxy,
        fun hy => closed hy (M.bondAdjacent_symm hxy)⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  apply Finset.Subset.antisymm (M.postCutComponentOfAtomIn_subset_componentOfAtomIn S A a)
  intro b hb
  obtain ⟨hbA, hba⟩ := (M.mem_componentOfAtomIn A a b).mp hb
  exact (stable hba).mpr (M.mem_postCutComponentOfAtomIn_self S A a)

/-- A nonfull surviving component contains a degree-three witness reachable
by surviving bonds, provided the local degree regime excludes zero, one, two. -/
theorem p1218_nonfull_postCutComponent_degreeThree
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S A : Finset M.Atom} (hdegree : ∀ a ∈ A, 3 ≤ M.degreeIn S a)
    {b : M.AtomIn A}
    (hnotfull : ¬ M.r106IsFullIn S (M.postCutComponentOfAtomIn S A b)) :
    ∃ a : M.AtomIn A, M.PostCutSameComponentWithin S A a b ∧
      M.degreeIn S a.1 = 3 := by
  classical
  unfold r106IsFullIn at hnotfull
  push Not at hnotfull
  obtain ⟨a, ha, hne⟩ := hnotfull
  obtain ⟨haA, hsame⟩ := (M.mem_postCutComponentOfAtomIn S A b a).mp ha
  have hlo := hdegree a haA
  have hhi := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  exact ⟨⟨a, haA⟩, hsame, by change M.degreeIn S a = 3; omega⟩

/-- Lower connectivity in the surviving molecule, with state and carrier
kept separate and every intermediate vertex restricted to the lower layer. -/
def proposition1218PostCutSameLowerComponent (M : RawIncidence)
    (U : M.proposition1217UD) (a b : M.Atom) : Prop :=
  ∃ ha : a ∈ U.lower, ∃ hb : b ∈ U.lower,
    M.PostCutSameComponentWithin U.state U.lower ⟨a, ha⟩ ⟨b, hb⟩

/-- The printed good-UD condition read with surviving-bond connectivity.
The endpoint and connection predicates retain their original exact meanings. -/
def proposition1218PostCutGoodUDConnection (M : RawIncidence)
    (U : M.proposition1217UD) (e : M.Edge) : Prop :=
  M.proposition1217IsUDConnection U e ∧
    ((∃ e' : M.Edge, e' ≠ e ∧ M.proposition1217IsUDConnection U e' ∧
        ∃ b b' : M.Atom, M.proposition1217LowerEndpoint U e b ∧
          M.proposition1217LowerEndpoint U e' b' ∧
          M.proposition1218PostCutSameLowerComponent U b b') ∨
      ∃ b : M.Atom, M.proposition1217LowerEndpoint U e b ∧
        ∃ a : M.Atom, M.proposition1218PostCutSameLowerComponent U a b ∧
          M.degreeIn U.state a = 3)

/-- Surviving lower connectivity always implies the old ambient relation. -/
theorem p1218_sameLowerComponent_of_postCut
    {U : M.proposition1217UD} {a b : M.Atom}
    (h : M.proposition1218PostCutSameLowerComponent U a b) :
    M.proposition1217SameLowerComponent U a b := by
  obtain ⟨ha, hb, hsame⟩ := h
  exact ⟨ha, hb, M.sameBondComponentWithin_of_postCutSameComponentWithin hsame⟩

/-- Every good connection in the surviving molecule satisfies the old
predicate, without any degree or regularity hypotheses. -/
theorem proposition1218_goodUDConnection_of_postCutGood
    {U : M.proposition1217UD} {e : M.Edge}
    (h : M.proposition1218PostCutGoodUDConnection U e) :
    M.proposition1217IsGoodUDConnection U e := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hpair | hthree
  · obtain ⟨e', hne, he', b, b', hb, hb', hsame⟩ := hpair
    exact Or.inl ⟨e', hne, he', b, b', hb, hb', p1218_sameLowerComponent_of_postCut hsame⟩
  · obtain ⟨b, hb, a, hsame, hdeg⟩ := hthree
    exact Or.inr ⟨b, hb, a, p1218_sameLowerComponent_of_postCut hsame, hdeg⟩

/-- The old predicate has its surviving-bond meaning in the degree-at-least-
three regime. The nonfull branch produces a new reachable witness; it does
not assert that all old paths survive. -/
theorem proposition1218_postCutGoodUDConnection_of_good
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    (hdegree : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a)
    {e : M.Edge} (hgood : M.proposition1217IsGoodUDConnection U e) :
    M.proposition1218PostCutGoodUDConnection U e := by
  classical
  obtain ⟨b, hb, hreason⟩ : ∃ b : M.Atom,
      M.proposition1217LowerEndpoint U e b ∧
        ((∃ e' : M.Edge, e' ≠ e ∧ M.proposition1217IsUDConnection U e' ∧
            ∃ b' : M.Atom, M.proposition1217LowerEndpoint U e' b' ∧
              M.proposition1217SameLowerComponent U b' b) ∨
          ∃ a : M.Atom, M.proposition1217SameLowerComponent U a b ∧
            M.degreeIn U.state a = 3) := by
    rcases hgood.2 with hpair | hthree
    · obtain ⟨e', hne, he', b, b', hb, hb', hsame⟩ := hpair
      exact ⟨b, hb, Or.inl ⟨e', hne, he', b', hb',
        proposition1217_sameLowerComponent_symm hsame⟩⟩
    · obtain ⟨b, hb, a, hsame, hdeg⟩ := hthree
      exact ⟨b, hb, Or.inr ⟨a, hsame, hdeg⟩⟩
  let C := M.postCutComponentOfAtomIn U.state U.lower ⟨b, hb.1⟩
  by_cases hfull : M.r106IsFullIn U.state C
  · have heq := p1218_postCutComponent_eq_of_postCutFull hpath htop hbottom hfull
    have transport {a : M.Atom} (hsame : M.proposition1217SameLowerComponent U a b) :
        M.proposition1218PostCutSameLowerComponent U a b := by
      have ha := (p1218_sameLowerComponent_iff_mem hb.1).mp hsame
      rw [← heq] at ha
      obtain ⟨haU, hpost⟩ := (M.mem_postCutComponentOfAtomIn U.state U.lower _ a).mp ha
      exact ⟨haU, hb.1, hpost⟩
    refine ⟨hgood.1, ?_⟩
    rcases hreason with hpair | hthree
    · obtain ⟨e', hne, he', b', hb', hsame⟩ := hpair
      obtain ⟨hb'U, hbU, hpost⟩ := transport hsame
      exact Or.inl ⟨e', hne, he', b, b', hb, hb', hbU, hb'U,
        M.postCutSameComponentWithin_symm hpost⟩
    · obtain ⟨a, hsame, hdeg⟩ := hthree
      exact Or.inr ⟨b, hb, a, transport hsame, hdeg⟩
  · obtain ⟨a, hsame, hdeg⟩ := p1218_nonfull_postCutComponent_degreeThree
      htop hbottom hdegree hfull
    exact ⟨hgood.1, Or.inr ⟨b, hb, a.1, ⟨a.2, hb.1, hsame⟩, hdeg⟩⟩

/-- Equivalence of the exact old interface and the post-cut interpretation;
no equivalence of arbitrary nonfull component relations is asserted. -/
theorem proposition1218_postCutGoodUDConnection_iff
    (hpath : M.LinePathWellFormed) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {U : M.proposition1217UD}
    (hdegree : ∀ a ∈ U.lower, 3 ≤ M.degreeIn U.state a) (e : M.Edge) :
    M.proposition1218PostCutGoodUDConnection U e ↔ M.proposition1217IsGoodUDConnection U e :=
  ⟨proposition1218_goodUDConnection_of_postCutGood,
    proposition1218_postCutGoodUDConnection_of_good hpath htop hbottom hdegree⟩

/-- The retained connection reaches its witness by actual surviving bonds.
This consumes the proved old-interface retention, then the degree bridge. -/
theorem proposition1218_postCutGoodUDConnection_of_intact_cut
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    (hdegree : ∀ a ∈ after.lower, 3 ≤ M.degreeIn after.state a)
    {e : M.Edge} (hgood : M.proposition1217IsGoodUDConnection before e)
    (hintact : M.SegmentIntact after.state e) :
    M.proposition1218PostCutGoodUDConnection after e :=
  proposition1218_postCutGoodUDConnection_of_good hpath htop hbottom hdegree
    (proposition1218_goodUDConnection_of_intact_cut hpath hreg htop hbottom
      hstate hupper hlower hdegree hgood hintact)

/-- Canonical UD structure internally supplies the degree condition needed
for the post-cut meaning of a retained good connection. -/
theorem proposition1218_postCutGoodUDConnection_of_canonical_cut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {before after : M.proposition1217UD}
    (hstate : after.state ⊆ before.state)
    (hupper : after.upper = before.upper ∩ after.state)
    (hlower : after.lower = before.lower ∩ after.state)
    (hcanonical : M.proposition1217IsCanonicalUD hbond after)
    {e : M.Edge} (hgood : M.proposition1217IsGoodUDConnection before e)
    (hintact : M.SegmentIntact after.state e) :
    M.proposition1218PostCutGoodUDConnection after e :=
  proposition1218_postCutGoodUDConnection_of_intact_cut hpath hreg htop hbottom
    hstate hupper hlower
    (fun _ ha => proposition1218_lower_degree_three_le_of_canonical
      hpath hacyclic hreg htop hbottom hcanonical ha) hgood hintact

end Boltzmann.Molecule.RawIncidence
