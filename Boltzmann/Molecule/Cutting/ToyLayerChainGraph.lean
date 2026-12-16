module

public import Boltzmann.Molecule.Cutting.ToyLayerChainCore

/-!
# Literal layer forests and cross-bond counts in the chain family

Each same-layer bond is an actual spine edge. Ranking the atoms by their
original indices gives an injective child assignment and hence a forest in
the literal multigraph, retaining edge identities. Cross bonds are exactly
the central spine bond together with the explicitly indexed side bonds.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

attribute [local instance] Classical.propDecidable

theorem mem_bottom (n : ℕ) (a : (raw n).Atom) :
    a ∈ (layers n).atomsAt bounds.bottom ↔ a.val.val < n ∨ a.val.val = 2 * n := by
  rw [LayerData.mem_atomsAt]
  change (if _ then bounds.bottom else bounds.top) = bounds.bottom ↔ _
  by_cases h : a.val.val < n ∨ a.val.val = 2 * n
  · simp [h]
  · rw [ite_eq_right h]
    constructor
    · intro heq
      have hv := congrArg (fun l : AtomLayer bounds => l.val) heq
      norm_num [bounds, LayerBounds.bottom, LayerBounds.top] at hv
    · exact fun ha => False.elim (h ha)

theorem mem_upper (n : ℕ) (a : (raw n).Atom) :
    a ∈ (layers n).toyUpperAtoms bounds.bottom bounds.top ↔
      n ≤ a.val.val ∧ a.val.val < 2 * n := by
  rw [LayerData.mem_toyUpperAtoms]
  change bounds.bottom.val < (if _ then bounds.bottom else bounds.top).val ∧
    (if _ then bounds.bottom else bounds.top).val ≤ bounds.top.val ↔ _
  have ha := a.val.isLt
  change a.val.val < 2 * n + 1 at ha
  split_ifs <;> simp_all [bounds, LayerBounds.bottom, LayerBounds.top] <;> omega

/-- Every literal bond whose two endpoints have the same layer is a
spine bond, with its actual consecutive endpoint indices. -/
theorem same_layer_bond_spine (n : ℕ) (layer : AtomLayer bounds)
    (edge : (raw n).BondIn (orientation n) ((layers n).atomsAt layer)) :
    0 < edge.1.1.val.val ∧ edge.1.1.val.val < 2 * n ∧
      ((orientation n).parentAtom edge.1).val.val = edge.1.1.val.val ∧
      ((orientation n).childAtom edge.1).val.val + 1 = edge.1.1.val.val := by
  have hend := (raw n).mem_bondsWithin (orientation n) ((layers n).atomsAt layer) edge.1
    |>.mp edge.2
  have heq := ((layers n).mem_atomsAt layer _).mp hend.1 |>.trans
    (((layers n).mem_atomsAt layer _).mp hend.2).symm
  rcases bond_endpoints n edge.1 with hspine | ⟨i, hi, _, hp, hc⟩
  · exact hspine
  · change (if _ then bounds.bottom else bounds.top) =
      (if _ then bounds.bottom else bounds.top) at heq
    rw [hp, hc] at heq
    have hpnot : ¬ (n + i < n ∨ n + i = 2 * n) := by omega
    have hcpos : i < n ∨ i = 2 * n := Or.inl hi
    simp only [ite_eq_right hpnot, ite_eq_left hcpos] at heq
    have hval := congrArg (fun l : AtomLayer bounds => l.val) heq
    norm_num [bounds, LayerBounds.bottom, LayerBounds.top] at hval

/-- The literal induced multigraph of each physical layer is a forest.
The certificate sends an edge to its actual higher-index endpoint. -/
theorem layer_forest (n : ℕ) (layer : AtomLayer bounds) :
    ((raw n).inducedBondMultigraph (orientation n) ((layers n).atomsAt layer)).IsForest := by
  let A := (layers n).atomsAt layer
  have hmem (e : (raw n).BondIn (orientation n) A) :=
    ((raw n).mem_bondsWithin (orientation n) A e.1).mp e.2
  apply ((raw n).inducedBondMultigraph (orientation n) A).isForest_of_rankedCertificate
  refine {
    rank := fun a => a.1.val.val
    edgeParent := fun e => ⟨(orientation n).childAtom e.1, (hmem e).2⟩
    edgeChild := fun e => ⟨(orientation n).parentAtom e.1, (hmem e).1⟩
    connects := ?_
    rank_decreases := ?_
    edgeChild_injective := ?_ }
  · intro e
    apply ((raw n).inducedBondMultigraph_connects_iff (orientation n) A e _ _).mpr
    exact Or.inr ⟨rfl, rfl⟩
  · intro e
    have h := same_layer_bond_spine n layer e
    dsimp
    omega
  · intro e f heq
    have he := same_layer_bond_spine n layer e
    have hf := same_layer_bond_spine n layer f
    have hp := congrArg (fun a : (raw n).AtomIn A => a.1.val.val) heq
    apply Subtype.ext
    apply Subtype.ext
    apply Identity.equivFin.injective
    apply Fin.ext
    change e.1.1.val.val = f.1.1.val.val
    dsimp at hp
    omega

/-- Exact original edge-index description of crossing bonds. -/
theorem cross_mem_iff (n : ℕ) (edge : (raw n).BondEdge) :
    edge ∈ (raw n).toyCrossBonds (orientation n)
      ((layers n).toyUpperAtoms bounds.bottom bounds.top) ((layers n).atomsAt bounds.bottom) ↔
      edge.1.val.val = n ∨ ∃ i < n, edge.1.val.val = 2 * n + 2 + 3 * i := by
  rw [(raw n).mem_toyCrossBonds, mem_upper, mem_bottom]
  rcases bond_endpoints n edge with ⟨hepos, helt, hp, hc⟩ | ⟨i, hi, he, hp, hc⟩
  · constructor
    · intro h
      exact Or.inl (by omega)
    · rintro (he | ⟨i, hi, he⟩)
      · constructor
        · constructor <;> omega
        · exact Or.inl (by omega)
      · omega
  · constructor
    · intro _
      exact Or.inr ⟨i, hi, he⟩
    · intro _
      rw [hp, hc]
      exact ⟨⟨by omega, by omega⟩, Or.inl hi⟩

/-- The actual central spine bond crossing the two layers. -/
def crossSpine (n : ℕ) (hn : 0 < n) : (raw n).BondEdge :=
  ⟨⟨⟨n, by dsimp [raw]; omega⟩⟩, (spine_parentVia n hn (by omega)).1⟩

/-- The actual side bond at the displayed original side-line index. -/
def crossSide (n : ℕ) (i : Fin n) : (raw n).BondEdge :=
  ⟨⟨⟨2 * n + 2 + 3 * i.val, by dsimp [raw]; omega⟩⟩, (side_parentVia n i.isLt).1⟩

theorem crossSide_injective (n : ℕ) : Function.Injective (crossSide n) := by
  intro i j hij
  have hv := congrArg (fun e : (raw n).BondEdge => e.1.val.val) hij
  apply Fin.ext
  dsimp [crossSide] at hv
  omega

/-- Pointwise equality with an explicit disjoint collection of original
bond identities; it precedes the numerical cardinality calculation. -/
theorem cross_eq (n : ℕ) (hn : 0 < n) :
    (raw n).toyCrossBonds (orientation n)
      ((layers n).toyUpperAtoms bounds.bottom bounds.top) ((layers n).atomsAt bounds.bottom) =
      insert (crossSpine n hn) (Finset.univ.image (crossSide n)) := by
  ext e
  rw [cross_mem_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (he | ⟨i, hi, he⟩)
    · left
      apply Subtype.ext
      exact Identity.equivFin.injective (Fin.ext he)
    · right
      refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      apply Identity.equivFin.injective
      exact Fin.ext he.symm
  · rintro (rfl | ⟨i, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i.val, i.isLt, rfl⟩

/-- The exact number of original cross bonds is `n + 1`. -/
theorem cross_card (n : ℕ) (hn : 0 < n) :
    ((raw n).toyCrossBonds (orientation n)
      ((layers n).toyUpperAtoms bounds.bottom bounds.top) ((layers n).atomsAt bounds.bottom)).card =
      n + 1 := by
  rw [cross_eq n hn]
  have hnot : crossSpine n hn ∉ Finset.univ.image (crossSide n) := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hv := congrArg (fun e : (raw n).BondEdge => e.1.val.val) hi
    dsimp [crossSide, crossSpine] at hv
    omega
  rw [Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (crossSide_injective n), Finset.card_univ,
    Fintype.card_fin]

end Boltzmann.Molecule.ToyLayerChainFixture
