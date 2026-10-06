module

public import Boltzmann.Molecule.Section15FeedbackVertexForest
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.Molecule.Cutting.Section15Select2RankEmbedding

/-!
# Section 15: construction of the feedback-vertex seed

Locked source: arXiv:2408.07818v3, Definition 15.9, page 184. The set `Y₀`
is obtained by choosing an actual endpoint of each bond omitted from a
proved spanning forest of the induced bond multigraph. Its cardinality is
at most the original Definition-3.13 recollision number. Every surviving
bond embeds in the constructed forest, so removing `Y₀` really leaves an
acyclic induced multigraph. No forest or feedback-set certificate is input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
open Boltzmann.Combinatorics

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Definition 15.9's `Y₀`: one original atom endpoint of every omitted
literal edge of the canonical induced spanning forest. -/
def section15FeedbackVertexSet (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    Finset M.Atom :=
  (M.inducedBondMultigraph orientation A).section15FeedbackEdges.image
    (fun e => ((M.inducedBondMultigraph orientation A).edgeVertex e).val)

theorem section15FeedbackVertexSet_subset (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.section15FeedbackVertexSet orientation A ⊆ A := by
  intro a ha
  obtain ⟨e, _, equal⟩ := Finset.mem_image.mp ha
  exact equal ▸ ((M.inducedBondMultigraph orientation A).edgeVertex e).property

/-- The source cardinality bound uses the actual integer-valued rank and
the actual atom carrier. Endpoint coincidences only reduce this count. -/
theorem section15FeedbackVertexSet_card_le (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    ((M.section15FeedbackVertexSet orientation A).card : ℤ) ≤
      M.recollisionNumber orientation A := by
  have count := Finset.card_image_le
    (s := (M.inducedBondMultigraph orientation A).section15FeedbackEdges)
    (f := fun e => ((M.inducedBondMultigraph orientation A).edgeVertex e).val)
  have countZ : ((M.section15FeedbackVertexSet orientation A).card : ℤ) ≤
      (M.inducedBondMultigraph orientation A).section15FeedbackEdges.card := by
    exact_mod_cast count
  rw [(M.inducedBondMultigraph orientation A).section15FeedbackEdges_card,
    M.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at countZ
  exact countZ

/-- Deleting the constructed original atom endpoints leaves an actual
induced multigraph forest. In particular, parallel bonds are not collapsed
to a simple graph when proving acyclicity. -/
theorem section15FeedbackVertexSet_isForest (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    (M.inducedBondMultigraph orientation
      (A \ M.section15FeedbackVertexSet orientation A)).IsForest := by
  let Y := M.section15FeedbackVertexSet orientation A
  let G := M.inducedBondMultigraph orientation A
  let remaining := M.inducedBondMultigraph orientation (A \ Y)
  let forest := G.edgeSubgraph G.section15SpanningForestEdges
  let vertices : M.AtomIn (A \ Y) ↪ M.AtomIn A := {
    toFun := fun a => ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
    inj' := fun _ _ equal => Subtype.ext
      (congrArg (fun a : M.AtomIn A => a.val) equal) }
  let oldEdges : M.BondIn orientation (A \ Y) ↪ M.BondIn orientation A := {
    toFun := fun e => ⟨e.val, (M.mem_bondsWithin orientation A e.val).mpr
      ⟨(Finset.mem_sdiff.mp ((M.mem_bondsWithin orientation (A \ Y) e.val).mp
          e.property).1).1,
        (Finset.mem_sdiff.mp ((M.mem_bondsWithin orientation (A \ Y) e.val).mp
          e.property).2).1⟩⟩
    inj' := fun _ _ equal => Subtype.ext
      (congrArg (fun e : M.BondIn orientation A => e.val) equal) }
  have retained : ∀ e : M.BondIn orientation (A \ Y),
      oldEdges e ∈ G.section15SpanningForestEdges := by
    intro e
    by_contra omitted
    have bad : oldEdges e ∈ G.section15FeedbackEdges := by
      simpa only [FiniteUndirectedMultigraph.section15FeedbackEdges,
        Finset.mem_sdiff, Finset.mem_univ, true_and] using omitted
    have chosen : (G.edgeVertex (oldEdges e)).val ∈ Y :=
      Finset.mem_image.mpr ⟨oldEdges e, bad, rfl⟩
    have endpoint := G.edgeVertex_mem (oldEdges e)
    change G.edgeVertex (oldEdges e) ∈ Sym2.mk _ _ at endpoint
    rw [Sym2.mem_iff] at endpoint
    have excluded : (G.edgeVertex (oldEdges e)).val ∉ Y := by
      rcases endpoint with first | second
      · have same := congrArg Subtype.val first
        rw [same]
        exact (Finset.mem_sdiff.mp
          ((M.mem_bondsWithin orientation (A \ Y) e.val).mp e.property).1).2
      · have same := congrArg Subtype.val second
        rw [same]
        exact (Finset.mem_sdiff.mp
          ((M.mem_bondsWithin orientation (A \ Y) e.val).mp e.property).2).2
    exact excluded chosen
  let edges : M.BondIn orientation (A \ Y) ↪ ↥G.section15SpanningForestEdges := {
    toFun := fun e => ⟨oldEdges e, retained e⟩
    inj' := fun _ _ equal => oldEdges.injective (congrArg Subtype.val equal) }
  have rank := remaining.section15_circuitRank_le_of_embeddings forest vertices edges
    (by intro e; rfl)
  have zero : forest.circuitRank = 0 :=
    forest.circuitRank_eq_zero_iff_isForest.mpr G.section15SpanningForestEdges_isForest
  rw [zero] at rank
  exact remaining.circuitRank_eq_zero_iff_isForest.mp
    (le_antisymm rank remaining.circuitRank_nonneg)

/-- The constructed forest has zero original recollision number. -/
theorem section15FeedbackVertexSet_recollisionNumber_eq_zero (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.recollisionNumber orientation
      (A \ M.section15FeedbackVertexSet orientation A) = 0 := by
  rw [← M.inducedBondMultigraph_circuitRank_eq_recollisionNumber]
  exact (M.inducedBondMultigraph orientation
    (A \ M.section15FeedbackVertexSet orientation A)).circuitRank_eq_zero_iff_isForest.mpr
    (M.section15FeedbackVertexSet_isForest orientation A)

/-- Definition 15.9's feedback-set choice is available for every actual
finite induced bond multigraph, with no replacement carrier or rank. -/
theorem section15_exists_feedbackVertexSet (M : RawIncidence)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    ∃ Y₀ : Finset M.Atom, Y₀ ⊆ A ∧
      (Y₀.card : ℤ) ≤ M.recollisionNumber orientation A ∧
      (M.inducedBondMultigraph orientation (A \ Y₀)).IsForest :=
  ⟨M.section15FeedbackVertexSet orientation A,
    M.section15FeedbackVertexSet_subset orientation A,
    M.section15FeedbackVertexSet_card_le orientation A,
    M.section15FeedbackVertexSet_isForest orientation A⟩

end

end Boltzmann.Molecule.RawIncidence
