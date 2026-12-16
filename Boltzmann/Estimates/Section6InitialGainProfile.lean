module

public import Boltzmann.Molecule.InitialGainDecoration
public import Boltzmann.Molecule.Definition71IsomorphismInvariance
public import Boltzmann.Molecule.Section10.InitialLinkRho

/-!
# The original H0 and rho on the corrected actual source

The author correction keeps H0 equal to the vertices of the selected initial
forest. Its vertices are partitioned into real link ends and isolated gain
ends. Thus Definition 7.1 still counts this SAME H0, and equation (7.1) still
adds its cardinality to the unchanged crossing and recollision counts.

The linked-only readers on the underlying physical molecule are auxiliary
quantities, not the corrected s0 or rho. Their relation to the original
corrected counts is proved here from actual disjoint bottom-end ownership.
These identities are needed by the gain-preserving code count in Chapter 6.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.InitialGainMolecule
open Classical
open scoped BigOperators
noncomputable section

/-- Definition 7.1's s0 on the corrected source: every line in the original
H0, whether it has a real link or is an isolated forest vertex. -/
def initialSupportParticleNumber (source : InitialGainMolecule) : ℕ :=
  (source.molecule.data.incidence.lineFinset.filter fun line =>
    source.gain.LineHasInitialSupport source.molecule.wellFormed line).card

/-- Equation (7.1) on the same corrected physical object and original H0. -/
def definition71Rho (source : InitialGainMolecule) : ℕ :=
  source.initialSupportParticleNumber +
    ∑ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.layerCrossingNumber layer +
    ∑ layer : AtomLayer source.molecule.data.layers.bounds,
      (source.molecule.layerRecollisionNumber layer).toNat

private theorem gainLines_eq_map (source : InitialGainMolecule) :
    (source.molecule.data.incidence.lineFinset.filter fun line =>
      source.gain.LineHasGain source.molecule.wellFormed line) =
    source.gain.ends.map
      source.molecule.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.toEmbedding := by
  ext line
  simp only [Finset.mem_filter, RawIncidence.mem_lineFinset, true_and,
    InitialGainSet.LineHasGain, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro member
    exact ⟨source.molecule.wellFormed.lineEndWellFormed.bottomEndOf line,
      member, source.molecule.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf line⟩
  · rintro ⟨edge, member, rfl⟩
    change source.molecule.wellFormed.lineEndWellFormed.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge edge.1) ∈ source.gain.ends
    rwa [RawIncidence.LineEndWellFormed.bottomEndOf_lineOfEdge]

/-- The physical H0 partition proves the accounting identity; the gain
number is not an independently substituted rho contribution. -/
theorem initialSupportParticleNumber_eq (source : InitialGainMolecule) :
    source.initialSupportParticleNumber =
      source.molecule.initialLinkParticleNumber + source.gain.ends.card := by
  have split : (source.molecule.data.incidence.lineFinset.filter fun line =>
      source.gain.LineHasInitialSupport source.molecule.wellFormed line) =
      (source.molecule.data.incidence.lineFinset.filter fun line =>
        source.molecule.data.LineHasInitialLink source.molecule.wellFormed line) ∪
      (source.molecule.data.incidence.lineFinset.filter fun line =>
        source.gain.LineHasGain source.molecule.wellFormed line) := by
    ext line
    simp only [Finset.mem_filter, Finset.mem_union, RawIncidence.mem_lineFinset,
      true_and, InitialGainSet.LineHasInitialSupport]
  unfold initialSupportParticleNumber
  rw [split, Finset.card_union_of_disjoint]
  · rw [gainLines_eq_map, Finset.card_map]
    rfl
  · apply Finset.disjoint_left.mpr
    intro line linked marked
    exact source.gain.not_linked_of_gain source.molecule.wellFormed line
      (Finset.mem_filter.mp marked).2 (Finset.mem_filter.mp linked).2

/-- The count is exactly the cardinality of the corrected literal label
support H0, on the original labeled molecule. -/
theorem supportLabelSet_card (source : InitialGainMolecule) :
    (source.gain.supportLabelSet source.molecule).card =
      source.initialSupportParticleNumber := by
  have labels : source.gain.supportLabelSet source.molecule =
      (source.molecule.data.incidence.lineFinset.filter fun line =>
        source.gain.LineHasInitialSupport source.molecule.wellFormed line).image
          source.molecule.labels := by
    ext label
    simp only [InitialGainSet.supportLabelSet, Finset.mem_union,
      mem_initialLinkLabelSet, InitialGainSet.labelSet, Finset.mem_image,
      Finset.mem_filter, RawIncidence.mem_lineFinset, true_and,
      InitialGainSet.LineHasInitialSupport, InitialGainSet.LineHasGain]
    constructor
    · rintro (⟨line, linked, named⟩ | ⟨edge, member, named⟩)
      · exact ⟨line, Or.inl linked, named⟩
      · exact ⟨source.molecule.data.incidence.lineOfEdge edge.1,
          Or.inr (by rwa [RawIncidence.LineEndWellFormed.bottomEndOf_lineOfEdge]), named⟩
    · rintro ⟨line, linked | marked, named⟩
      · exact Or.inl ⟨line, linked, named⟩
      · exact Or.inr ⟨source.molecule.wellFormed.lineEndWellFormed.bottomEndOf line,
          marked, by rwa [RawIncidence.LineEndWellFormed.lineOfEdge_bottomEndOf]⟩
  rw [labels, Finset.card_image_of_injective _ source.molecule.labels.injective]
  rfl

/-- The original H0 is a subset of the actual complete line carrier. -/
theorem initialSupportParticleNumber_le_lineCount (source : InitialGainMolecule) :
    source.initialSupportParticleNumber ≤ source.molecule.data.incidence.lineCount := by
  unfold initialSupportParticleNumber
  rw [← source.molecule.data.incidence.card_lineFinset]
  exact Finset.card_filter_le _ _

/-- The same equation (7.1), compared with the linked-only auxiliary
reader on the underlying molecule. -/
theorem definition71Rho_eq (source : InitialGainMolecule) :
    source.definition71Rho = source.molecule.definition71Rho + source.gain.ends.card := by
  unfold definition71Rho LabeledMolecule.definition71Rho
  rw [source.initialSupportParticleNumber_eq]
  omega

/-- Source isomorphisms preserve the original corrected rho, including
the actual isolated bottom ends. -/
theorem definition71Rho_iso {source target : InitialGainMolecule}
    (iso : InitialGainMoleculeIso source target) :
    source.definition71Rho = target.definition71Rho := by
  rw [source.definition71Rho_eq, target.definition71Rho_eq,
    iso.moleculeIso.definition71Rho_eq, iso.gain_card]

/-- The same original-carrier bound holds: the corrected initial support
is still at most the line count. No extra rho budget is introduced. -/
theorem definition71Rho_le_original_counts (source : InitialGainMolecule) :
    source.definition71Rho ≤ source.molecule.data.incidence.lineCount +
      Fintype.card (AtomLayer source.molecule.data.layers.bounds) *
        (4 * source.molecule.data.incidence.atomCount +
          2 * source.molecule.data.incidence.lineCount) := by
  have crossing : (∑ layer, source.molecule.layerCrossingNumber layer) ≤
      Fintype.card (AtomLayer source.molecule.data.layers.bounds) *
        source.molecule.data.incidence.lineCount := by
    calc
      _ ≤ ∑ _layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.incidence.lineCount :=
        Finset.sum_le_sum (fun layer _ =>
          Section10.layerCrossingNumber_le_lineCount source.molecule layer)
      _ = _ := by simp
  have recollision : (∑ layer, (source.molecule.layerRecollisionNumber layer).toNat) ≤
      Fintype.card (AtomLayer source.molecule.data.layers.bounds) *
        (4 * source.molecule.data.incidence.atomCount +
          source.molecule.data.incidence.lineCount) := by
    calc
      _ ≤ ∑ _layer : AtomLayer source.molecule.data.layers.bounds,
          (4 * source.molecule.data.incidence.atomCount +
            source.molecule.data.incidence.lineCount) :=
        Finset.sum_le_sum (fun layer _ =>
          (source.molecule.layerRecollisionNumber_toNat_le_edgeCount layer).trans
            (Section10.edgeCount_le_four_atomCount_add_lineCount source.molecule))
      _ = _ := by simp
  have initial := source.initialSupportParticleNumber_le_lineCount
  unfold definition71Rho
  nlinarith

end
end Boltzmann.Molecule.InitialGainMolecule
