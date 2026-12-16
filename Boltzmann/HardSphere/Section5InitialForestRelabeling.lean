module

public import Boltzmann.HardSphere.Section5MarkedCoordinateRelabeling

/-!
# Actual initial forest and boundary factors under a vertex equivalence

The new forest consists of the mapped ORIGINAL unordered pairs, with its
forest and full-support conditions derived. Its edge bijection transports
each supplied near/far boundary convention and the complete H0 tensor.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialForestRelabeling
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open Section5GeometricCSourceWeight
open scoped BigOperators
noncomputable section

variable {oldH newH : Finset ℕ}

private def pairEdgeEquiv (pairs : Finset (Sym2 (Equation571InitialVertex oldH)))
    (names : Equation571InitialVertex oldH ≃ Equation571InitialVertex newH) :
    {pair // pair ∈ pairs} ≃ {pair // pair ∈ pairs.image (Sym2.map names)} :=
  Equiv.ofBijective
    (fun edge => ⟨Sym2.map names edge.1, Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩⟩) (by
      constructor
      · intro first second equal
        exact Subtype.ext (Sym2.map.injective names.injective (congrArg Subtype.val equal))
      · intro edge
        obtain ⟨pair, belongs, equal⟩ := Finset.mem_image.mp edge.2
        exact ⟨⟨pair, belongs⟩, Subtype.ext equal⟩)

/-- Rename the actual original forest pairs, preserving every edge. -/
def relabelForest (forest : Equation571InitialForestSummand oldH)
    (names : Equation571InitialVertex oldH ≃ Equation571InitialVertex newH) :
    Equation571InitialForestSummand newH where
  pairs := forest.pairs.image (Sym2.map names)
  forest := FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    (equation571InitialPairGraph forest.pairs)
    (equation571InitialPairGraph (forest.pairs.image (Sym2.map names)))
    names.toEmbedding (pairEdgeEquiv forest.pairs names) (fun _ => rfl) forest.forest
  fullSupport := by
    intro vertex
    obtain ⟨pair, belongs, incident⟩ := forest.fullSupport (names.symm vertex)
    exact ⟨Sym2.map names pair, Finset.mem_image.mpr ⟨pair, belongs, rfl⟩,
      Sym2.mem_map.mpr ⟨names.symm vertex, incident, names.apply_symm_apply vertex⟩⟩

/-- Actual old-to-new edge equivalence, including the entire unordered pair. -/
def relabelEdgeEquiv (forest : Equation571InitialForestSummand oldH)
    (names : Equation571InitialVertex oldH ≃ Equation571InitialVertex newH) :
    forest.Edge ≃ (relabelForest forest names).Edge := pairEdgeEquiv forest.pairs names

/-- Keep the original boundary convention attached to each actual edge. -/
def relabelBoundary (forest : Equation571InitialForestSummand oldH)
    (names : Equation571InitialVertex oldH ≃ Equation571InitialVertex newH)
    (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    (relabelForest forest names).Edge → InitialLinkBoundaryConvention :=
  boundary ∘ (relabelEdgeEquiv forest names).symm

private theorem distance_map
    (names : Equation571InitialVertex oldH ≃ Equation571InitialVertex newH)
    {d : ℕ} (phases : LabelConfiguration d newH) (pair : Sym2 (Equation571InitialVertex oldH)) :
    Section5Equation588.literalInitialForestDistance phases (Sym2.map names pair) =
      Section5Equation588.literalInitialForestDistance (phases ∘ names) pair := by
  obtain ⟨⟨first, second⟩, rfl⟩ := Sym2.mk_surjective pair
  rfl

/-- The full initial forest input, including every H0 density factor and
the original edgewise boundary convention, agrees pointwise after renaming. -/
theorem initialForestInput_relabel (forest : Equation571InitialForestSummand oldH)
    (names : Equation571InitialVertex oldH ≃ Equation571InitialVertex newH)
    {d : ℕ} (epsilon : ℝ) (fA : ApproximateOneParticleDensity d)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d newH) :
    initialForestInput (relabelForest forest names) epsilon fA
        (relabelBoundary forest names boundary) phases =
      initialForestInput forest epsilon fA boundary (phases ∘ names) := by
  unfold initialForestInput
  apply congrArg₂ (fun first second : ℝ => first * second)
  · symm
    exact Fintype.prod_equiv names _ _ (fun _ => rfl)
  · symm
    apply Fintype.prod_equiv (relabelEdgeEquiv forest names)
    intro edge
    have convention : relabelBoundary forest names boundary (relabelEdgeEquiv forest names edge) =
        boundary edge := congrArg boundary ((relabelEdgeEquiv forest names).symm_apply_apply edge)
    rw [convention]
    exact congrArg (initialLinkDistanceFactor (boundary edge) d epsilon) (distance_map names phases edge.1).symm

/-- A forest realizing the original molecule realizes its genuinely
renamed molecule after the actual selected-line vertex equivalence.
The complete unordered link pairs, not just their support, are transported. -/
theorem relabelForest_realizes
    (M : LabeledMolecule) (names : LineLabeling M.data.incidence ℕ)
    (oldIncluded : oldH ⊆ M.labels.labelSet) (newIncluded : newH ⊆ names.labelSet)
    (sameLines : names.linesLabeledBy newH = M.labels.linesLabeledBy oldH)
    (forest : Equation571InitialForestSummand oldH) (realizes : forest.Realizes M) :
    (relabelForest forest
      (Section5MarkedCoordinateRelabeling.previousLabelEquiv M names oldH newH oldIncluded newIncluded sameLines)).Realizes
        (Section5MarkedCoordinateRelabeling.relabel M names) := by
  let index := Section5MarkedCoordinateRelabeling.previousLabelEquiv M names oldH newH
    oldIncluded newIncluded sameLines
  let selected := fun vertex : Equation571InitialVertex oldH =>
    ((M.labels.linesLabeledByEquiv oldH oldIncluded).symm vertex).1
  have selectedLabel (vertex : Equation571InitialVertex oldH) : M.labels (selected vertex) = vertex.1 :=
    M.labels.linesLabeledByEquiv_symm_label oldH oldIncluded vertex
  have originalPair (edge : forest.Edge) :
      M.data.links.linkLines M.wellFormed.lineEndWellFormed (forest.linkEquivOfRealizes M realizes edge) =
        Sym2.map selected edge.1 := by
    apply Sym2.map.injective M.labels.injective
    change equation571InitialLinkLabelPair M (forest.linkEquivOfRealizes M realizes edge) = _
    rw [forest.linkEquivOfRealizes_labelPair, Sym2.map_map]
    apply Sym2.map_congr
    intro vertex _
    exact (selectedLabel vertex).symm
  have mappedPair (edge : forest.Edge) :
      equation571InitialLinkLabelPair (Section5MarkedCoordinateRelabeling.relabel M names)
          (forest.linkEquivOfRealizes M realizes edge) =
        Sym2.map Subtype.val (Sym2.map index edge.1) := by
    change Sym2.map names
      (M.data.links.linkLines M.wellFormed.lineEndWellFormed
        (forest.linkEquivOfRealizes M realizes edge)) = _
    rw [originalPair, Sym2.map_map, Sym2.map_map]
    rfl
  unfold Equation571InitialForestSummand.Realizes equation571InitialLinkLabelPairs
    Equation571InitialForestSummand.labelPairs
  change M.data.incidence.linkFinset.image
    (equation571InitialLinkLabelPair (Section5MarkedCoordinateRelabeling.relabel M names)) =
      (forest.pairs.image (Sym2.map index)).image (Sym2.map Subtype.val)
  ext pair
  constructor
  · intro belongs
    obtain ⟨link, _mem, rfl⟩ := Finset.mem_image.mp belongs
    obtain ⟨edge, rfl⟩ := (forest.linkEquivOfRealizes M realizes).surjective link
    exact Finset.mem_image.mpr ⟨Sym2.map index edge.1,
      Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩, (mappedPair edge).symm⟩
  · intro belongs
    obtain ⟨mapped, mappedMem, mappedEq⟩ := Finset.mem_image.mp belongs
    obtain ⟨edge, edgeMem, edgeEq⟩ := Finset.mem_image.mp mappedMem
    exact Finset.mem_image.mpr ⟨forest.linkEquivOfRealizes M realizes ⟨edge, edgeMem⟩,
      M.data.incidence.mem_linkFinset _, (mappedPair ⟨edge, edgeMem⟩).trans
        ((congrArg (Sym2.map Subtype.val) edgeEq).trans mappedEq)⟩

end
end Boltzmann.HardSphere.Section5InitialForestRelabeling
