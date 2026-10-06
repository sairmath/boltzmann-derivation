module

public import Boltzmann.HardSphere.Equation571InitialGainLinkForest
public import Boltzmann.HardSphere.Equation587OriginalChoiceNaturality

/-!
# Relabeling the complete corrected initial forest

The original pairs and the full previous-label carrier move together.
Isolated vertices are consequently retained, rather than reconstructed from
link support. The realization reader uses the same physical-line map as
the original representative change.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainForestRelabeling

open Classical Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

variable {H K : Finset ℕ}

private def edgeMap (forest : Equation571InitialGainForest H)
    (names : Equation571InitialVertex H ≃ Equation571InitialVertex K) :
    forest.Edge ≃ {pair // pair ∈ forest.pairs.image (Sym2.map names)} :=
  Equiv.ofBijective
    (fun edge => ⟨Sym2.map names edge.1, Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩⟩) (by
      constructor
      · intro first second equal
        exact Subtype.ext (Sym2.map.injective names.injective (congrArg Subtype.val equal))
      · intro edge
        obtain ⟨pair, member, equal⟩ := Finset.mem_image.mp edge.2
        exact ⟨⟨pair, member⟩, Subtype.ext equal⟩)

/-- Rename all original pairs on the entire previous-label carrier. -/
def relabelForest (forest : Equation571InitialGainForest H)
    (names : Equation571InitialVertex H ≃ Equation571InitialVertex K) :
    Equation571InitialGainForest K where
  pairs := forest.pairs.image (Sym2.map names)
  forest := FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    (equation571InitialPairGraph forest.pairs)
    (equation571InitialPairGraph (forest.pairs.image (Sym2.map names)))
    names.toEmbedding (edgeMap forest names) (fun _ => rfl) forest.forest

/-- Every original edge is retained with its actual renamed endpoints. -/
def relabelEdgeEquiv (forest : Equation571InitialGainForest H)
    (names : Equation571InitialVertex H ≃ Equation571InitialVertex K) :
    forest.Edge ≃ (relabelForest forest names).Edge := edgeMap forest names

/-- Removing isolated vertices leaves the natural-label pair set unchanged. -/
theorem linkForest_labelPairs (forest : Equation571InitialGainForest H) :
    forest.linkForest.labelPairs = forest.pairs.image (Sym2.map Subtype.val) := by
  ext pair
  constructor
  · intro member
    obtain ⟨edge, selected, naming⟩ := Finset.mem_image.mp member
    let original := forest.linkEdgeEquiv.symm ⟨edge, selected⟩
    refine Finset.mem_image.mpr ⟨original.1, original.2, ?_⟩
    have read := forest.linkEdgeEquiv_labelPair original
    rw [Equiv.apply_symm_apply] at read
    exact read.symm.trans naming
  · intro member
    obtain ⟨edge, selected, naming⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨(forest.linkEdgeEquiv ⟨edge, selected⟩).1,
      (forest.linkEdgeEquiv ⟨edge, selected⟩).2,
      (forest.linkEdgeEquiv_labelPair ⟨edge, selected⟩).trans naming⟩

private theorem pairSet_image (forest : Equation571InitialGainForest H)
    (names : Equation571InitialVertex H ≃ Equation571InitialVertex K)
    (sigma : Equiv.Perm ℕ) (compatible : ∀ label, (names label).1 = sigma label.1) :
    (relabelForest forest names).linkForest.labelPairs =
      forest.linkForest.labelPairs.image (Sym2.map sigma) := by
  rw [linkForest_labelPairs, linkForest_labelPairs]
  change (forest.pairs.image (Sym2.map names)).image (Sym2.map Subtype.val) = _
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro pair _
  simp only [Function.comp_apply, Sym2.map_map]
  apply Sym2.map_congr
  intro label _
  exact compatible label

private theorem moleculePairSet_image (source target : LabeledMolecule)
    (iso : MoleculeDataIso source.data target.data) (sigma : Equiv.Perm ℕ)
    (labelMap : ∀ line, target.labels (iso.incidenceIso.lineEquiv line) = sigma (source.labels line)) :
    equation571InitialLinkLabelPairs target =
      (equation571InitialLinkLabelPairs source).image (Sym2.map sigma) := by
  let physical : PhysicalLabeledMoleculeIso (source.postcomposeLabels sigma) target :=
    ⟨iso, labelMap⟩
  rw [equation571InitialLinkLabelPairs_eq_of_physicalIso physical]
  unfold equation571InitialLinkLabelPairs
  rw [Finset.image_image]
  apply Finset.image_congr
  intro link _
  exact (Sym2.map_map (f := source.labels) (g := sigma)
    (source.data.links.linkLines source.wellFormed.lineEndWellFormed link)).symm

/-- The same complete physical isomorphism and previous-label map preserve
the actual first-piece link realization. Gains remain in the full carrier. -/
theorem relabelForest_realizes_iff (forest : Equation571InitialGainForest H)
    (names : Equation571InitialVertex H ≃ Equation571InitialVertex K)
    (source target : LabeledMolecule) (iso : MoleculeDataIso source.data target.data)
    (sigma : Equiv.Perm ℕ) (compatible : ∀ label, (names label).1 = sigma label.1)
    (labelMap : ∀ line, target.labels (iso.incidenceIso.lineEquiv line) = sigma (source.labels line)) :
    (relabelForest forest names).linkForest.Realizes target ↔ forest.linkForest.Realizes source := by
  unfold Equation571InitialForestSummand.Realizes
  rw [moleculePairSet_image source target iso sigma labelMap, pairSet_image forest names sigma compatible]
  exact (Finset.image_injective (Sym2.map.injective sigma.injective)).eq_iff

end
end Boltzmann.HardSphere.Section5InitialGainForestRelabeling
