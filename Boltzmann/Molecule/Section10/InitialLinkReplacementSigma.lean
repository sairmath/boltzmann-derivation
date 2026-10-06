module

public import Boltzmann.Molecule.Section10.InitialLinkComponentGraph
public import Mathlib.Data.Fintype.Sigma

/-!
# Disjoint union of actual replacement components

Proposition 10.1, printed page 96: replacements on the original forest
components are joined without introducing links between components.
Every edge here is an actual unordered pair on the disjoint vertex carrier.
The edge equivalence preserves each new pair identity and gives exact
product factorization, including an empty family of components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.Combinatorics
open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq

variable {C : Type*} {V : C → Type*} [Fintype C] [∀ c, Fintype (V c)]

def initialLinkSigmaPairs (family : ∀ c, InitialLinkReplacement (V c)) :
    Finset (Sym2 (Sigma V)) :=
  Finset.univ.biUnion (fun c => (family c).pairs.image (Sym2.map (Sigma.mk c)))

theorem initialLinkSigmaNeighbors (family : ∀ c, InitialLinkReplacement (V c))
    (component : C) (vertex : V component) :
    initialLinkNeighbors (initialLinkSigmaPairs family) ⟨component, vertex⟩ =
      (initialLinkNeighbors (family component).pairs vertex).image (Sigma.mk component) := by
  ext target
  rw [mem_initialLinkNeighbors]
  constructor
  · intro belongs
    obtain ⟨otherComponent, _otherMember, imageMember⟩ := Finset.mem_biUnion.mp belongs
    obtain ⟨pair, pairMember, pairEqual⟩ := Finset.mem_image.mp imageMember
    have firstIncident : (⟨component, vertex⟩ : Sigma V) ∈
        Sym2.map (Sigma.mk otherComponent) pair :=
      pairEqual.symm ▸ Sym2.mem_mk_left _ _
    obtain ⟨sourceVertex, _sourceIncident, sourceEqual⟩ := Sym2.mem_map.mp firstIncident
    have componentEqual := congrArg Sigma.fst sourceEqual
    change otherComponent = component at componentEqual
    subst otherComponent
    have secondIncident : target ∈ Sym2.map (Sigma.mk component) pair :=
      pairEqual.symm ▸ Sym2.mem_mk_right _ _
    obtain ⟨neighbor, _neighborIncident, neighborEqual⟩ := Sym2.mem_map.mp secondIncident
    refine Finset.mem_image.mpr ⟨neighbor, ?_, neighborEqual⟩
    apply (mem_initialLinkNeighbors _ _ _).mpr
    have pairIdentification : pair = Sym2.mk vertex neighbor := by
      apply Sym2.map.injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
      simpa only [Sym2.map_mk, neighborEqual] using pairEqual
    exact pairIdentification ▸ pairMember
  · intro belongs
    obtain ⟨neighbor, sourceMember, rfl⟩ := Finset.mem_image.mp belongs
    apply Finset.mem_biUnion.mpr
    refine ⟨component, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr
      ⟨Sym2.mk vertex neighbor, (mem_initialLinkNeighbors _ _ _).mp sourceMember, rfl⟩

/-- Assemble independent replacement components on a disjoint carrier.
Every new edge remains inside its original component. -/
def initialLinkSigmaReplacement (family : ∀ c, InitialLinkReplacement (V c)) :
    InitialLinkReplacement (Sigma V) where
  pairs := initialLinkSigmaPairs family
  loopFree := by
    intro pair belongs diagonal
    obtain ⟨component, _mem, image⟩ := Finset.mem_biUnion.mp belongs
    obtain ⟨source, sourceMember, rfl⟩ := Finset.mem_image.mp image
    exact (family component).loopFree source sourceMember
      ((Sym2.isDiag_map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)).mp diagonal)
  degree := by
    rintro ⟨component, vertex⟩
    rw [initialLinkSigmaNeighbors,
      Finset.card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)]
    exact (family component).degree vertex


/-- The disjoint graph retains the new edge identities inside each component. -/
def initialLinkSigmaGraph (family : ∀ c, InitialLinkReplacement (V c)) :
    FiniteUndirectedMultigraph (Sigma V)
      (Σ c, {pair : Sym2 (V c) // pair ∈ (family c).pairs}) where
  endpoints edge := Sym2.map (Sigma.mk edge.1) edge.2.1

omit [Fintype C] [∀ c, Fintype (V c)] in
private theorem sigmaMap_pair_injective :
    Function.Injective (fun edge : Σ c, Sym2 (V c) =>
      Sym2.map (Sigma.mk edge.1) edge.2) := by
  rintro ⟨firstComponent, first⟩ ⟨secondComponent, second⟩ equal
  have map_fst (c : C) (pair : Sym2 (V c)) :
      Sym2.map Sigma.fst (Sym2.map (Sigma.mk c) pair) = Sym2.mk c c := by
    induction pair using Sym2.inductionOn with
    | _ a b => rfl
  have same := congrArg (Sym2.map Sigma.fst) equal
  rw [map_fst, map_fst] at same
  have components : firstComponent = secondComponent :=
    (Sym2.eq_iff.mp same).elim And.left And.left
  subst secondComponent
  have pairs : first = second :=
    Sym2.map.injective (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) equal
  subst second
  rfl

/-- Exact bijection from component pair identities to their literal union. -/
def initialLinkSigmaEdgeEquiv (family : ∀ c, InitialLinkReplacement (V c)) :
    (Σ c, {pair : Sym2 (V c) // pair ∈ (family c).pairs}) ≃
      {pair : Sym2 (Sigma V) // pair ∈ (initialLinkSigmaReplacement family).pairs} :=
  Equiv.ofBijective
    (fun edge => ⟨Sym2.map (Sigma.mk edge.1) edge.2.1,
      Finset.mem_biUnion.mpr ⟨edge.1, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨edge.2.1, edge.2.2, rfl⟩⟩⟩) (by
    constructor
    · rintro ⟨c, first⟩ ⟨d, second⟩ equal
      have pairEqual : (⟨c, first.1⟩ : Σ c, Sym2 (V c)) = ⟨d, second.1⟩ :=
        sigmaMap_pair_injective (congrArg Subtype.val equal)
      have components : c = d := congrArg Sigma.fst pairEqual
      subst d
      have pairs : first.1 = second.1 := eq_of_heq (Sigma.mk.inj pairEqual).2
      have same : first = second := Subtype.ext pairs
      subst second
      rfl
    · intro edge
      obtain ⟨c, _belongs, imageMember⟩ := Finset.mem_biUnion.mp edge.2
      obtain ⟨pair, belongs, equal⟩ := Finset.mem_image.mp imageMember
      exact ⟨⟨c, pair, belongs⟩, Subtype.ext equal⟩)

/-- Two presentations of the same NEW disjoint pair family. -/
def initialLinkSigmaGraphIso (family : ∀ c, InitialLinkReplacement (V c)) :
    FiniteUndirectedMultigraphIso (initialLinkSigmaGraph family)
      (initialLinkSigmaReplacement family).graph where
  vertexEquiv := Equiv.refl _
  edgeEquiv := initialLinkSigmaEdgeEquiv family
  endpoints_map := by intro edge; simp [InitialLinkReplacement.graph, initialLinkSigmaGraph, initialLinkSigmaEdgeEquiv]

/-- Forest certificates on separate components combine on the disjoint carrier. -/
theorem initialLinkSigmaGraph_isForest (family : ∀ c, InitialLinkReplacement (V c))
    (forests : ∀ c, (family c).graph.IsForest) :
    (initialLinkSigmaGraph family).IsForest := by
  let certificate := fun c => (family c).graph.rankedForestCertificateOfForest (forests c)
  apply FiniteUndirectedMultigraph.isForest_of_rankedCertificate
  refine {
    rank := fun vertex => (certificate vertex.1).rank vertex.2
    edgeParent := fun edge => ⟨edge.1, (certificate edge.1).edgeParent edge.2⟩
    edgeChild := fun edge => ⟨edge.1, (certificate edge.1).edgeChild edge.2⟩
    connects := ?_
    rank_decreases := fun edge => (certificate edge.1).rank_decreases edge.2
    edgeChild_injective := ?_ }
  · intro edge
    change Sym2.map (Sigma.mk edge.1) edge.2.1 = _
    have pair := (certificate edge.1).connects edge.2
    change edge.2.1 = _ at pair
    rw [pair, Sym2.map_mk]
  · rintro ⟨c, first⟩ ⟨d, second⟩ equal
    have components : c = d := congrArg Sigma.fst equal
    subst d
    have children : (certificate c).edgeChild first =
        (certificate c).edgeChild second := eq_of_heq (Sigma.mk.inj equal).2
    have edges := (certificate c).edgeChild_injective children
    subst second
    rfl

/-- The actual union pair graph is a forest when each component graph is. -/
theorem initialLinkSigmaReplacement_isForest (family : ∀ c, InitialLinkReplacement (V c))
    (forests : ∀ c, (family c).graph.IsForest) :
    (initialLinkSigmaReplacement family).graph.IsForest :=
  FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    (initialLinkSigmaGraph family) (initialLinkSigmaReplacement family).graph
    (Function.Embedding.refl _) (initialLinkSigmaEdgeEquiv family)
    (initialLinkSigmaGraphIso family).endpoints_map
    (initialLinkSigmaGraph_isForest family forests)

private theorem initialLinkSigmaGraph_map_sameComponent
    (family : ∀ c, InitialLinkReplacement (V c)) (c : C)
    {first second : V c} (same : (family c).graph.SameComponent first second) :
    (initialLinkSigmaGraph family).SameComponent ⟨c, first⟩ ⟨c, second⟩ := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨edge, connects⟩ := adjacent
      apply Relation.EqvGen.rel
      refine ⟨⟨c, edge⟩, ?_⟩
      change Sym2.map (Sigma.mk c) edge.1 = _
      change edge.1 = _ at connects
      rw [connects, Sym2.map_mk]
  | refl vertex => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first middle last _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem initialLinkSigmaGraph_sameComponent_fst
    (family : ∀ c, InitialLinkReplacement (V c))
    {first second : Sigma V} (same : (initialLinkSigmaGraph family).SameComponent first second) :
    first.1 = second.1 := by
  induction same with
  | rel first second adjacent =>
      obtain ⟨edge, connects⟩ := adjacent
      change Sym2.map (Sigma.mk edge.1) edge.2.1 = Sym2.mk first second at connects
      have firstMem : first ∈ Sym2.map (Sigma.mk edge.1) edge.2.1 :=
        connects.symm ▸ Sym2.mem_mk_left _ _
      have secondMem : second ∈ Sym2.map (Sigma.mk edge.1) edge.2.1 :=
        connects.symm ▸ Sym2.mem_mk_right _ _
      obtain ⟨_, _, firstEqual⟩ := Sym2.mem_map.mp firstMem
      obtain ⟨_, _, secondEqual⟩ := Sym2.mem_map.mp secondMem
      have firstComponent : edge.1 = first.1 := congrArg Sigma.fst firstEqual
      have secondComponent : edge.1 = second.1 := congrArg Sigma.fst secondEqual
      exact firstComponent.symm.trans secondComponent
  | refl vertex => rfl
  | symm first second _ ih => exact ih.symm
  | trans first middle last _ _ ih1 ih2 => exact ih1.trans ih2

/-- Exactly the original component labels determine connectedness of the new union. -/
theorem initialLinkSigmaReplacement_sameComponent_iff
    (family : ∀ c, InitialLinkReplacement (V c))
    (connected : ∀ c (first second : V c), (family c).graph.SameComponent first second)
    (first second : Sigma V) :
    (initialLinkSigmaReplacement family).graph.SameComponent first second ↔
      first.1 = second.1 := by
  constructor
  · intro same
    exact initialLinkSigmaGraph_sameComponent_fst family
      ((initialLinkSigmaGraphIso family).sameComponent_iff first second |>.mp same)
  · intro equal
    rcases first with ⟨c, first⟩
    rcases second with ⟨d, second⟩
    change c = d at equal
    subst d
    exact (initialLinkSigmaGraphIso family).sameComponent_map
      (initialLinkSigmaGraph_map_sameComponent family c (connected c first second))

/-- Multiplication over all literal union pairs factors over original components. -/
theorem initialLinkSigmaReplacement_product {R : Type*} [CommMonoid R]
    (family : ∀ c, InitialLinkReplacement (V c)) (contribution : Sym2 (Sigma V) → R) :
    (∏ edge : {pair : Sym2 (Sigma V) // pair ∈ (initialLinkSigmaReplacement family).pairs},
      contribution edge.1) =
    ∏ c, ∏ edge : {pair : Sym2 (V c) // pair ∈ (family c).pairs},
      contribution (Sym2.map (Sigma.mk c) edge.1) := by
  rw [← Fintype.prod_sigma']
  symm
  exact Fintype.prod_equiv (initialLinkSigmaEdgeEquiv family) _ _ (fun _ => rfl)

end
end Boltzmann.Molecule.Section10
