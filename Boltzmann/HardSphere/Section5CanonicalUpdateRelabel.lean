module

public import Boltzmann.HardSphere.Section5CanonicalUpdatePhysical
public import Boltzmann.HardSphere.Definition537BaseMoleculeRelabelBridge

/-!
# Exact ambient relabeling of the molecule's own geometric update

Use the existing physical label action and the same genuine O-deletion.
The underlying molecule data and selected geometric path are unchanged;
only the ambient input and output names move. This supplies the flow part
of the nonroot normalization step without any supplied covariance premise.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
  (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

/-- The existing physical label action on the same one-layer molecule data. -/
def canonicalRelabeledOneLayer : Definition57OneLayerMolecule ell :=
  ⟨M.molecule.postcomposeLabels sigma, M.layer_positive, M.lowestLayer_eq, M.highestLayer_eq⟩

include admissible bounds in
/-- Original ambient label bounds are preserved by the admissible permutation. -/
theorem canonicalRelabeled_labelBounds (line : M.molecule.data.incidence.Line) :
    (canonicalRelabeledOneLayer M sigma).molecule.labels line ∈ Finset.Icc 1 N :=
  admissible.maps_bound _ (bounds line)

/-- Both physical input charts read precisely the same particle phases. -/
theorem canonicalPhysicalInput_relabel {d : ℕ} (initial : Definition51FullConfiguration d N) :
    canonicalPhysicalInput (canonicalRelabeledOneLayer M sigma)
        (canonicalRelabeled_labelBounds M sigma admissible bounds) initial =
      canonicalPhysicalInput M bounds (fun label => initial (admissible.toParticleLabelPerm label)) :=
  rfl

/-- At every time and every input, the actual geometric update commutes
with the original ambient relabeling; absent particles remain frozen. -/
theorem canonicalGeometricUpdate_relabel
    (deleted : AllODeletedCMolecule M.molecule.data)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (query : ℝ≥0) (initial : Definition51FullConfiguration d N)
    (label : Definition46ParticleLabel N) :
    canonicalGeometricUpdate (canonicalRelabeledOneLayer M sigma) deleted
        (canonicalRelabeled_labelBounds M sigma admissible bounds) hd positive tau query initial
        (admissible.toParticleLabelPerm label) =
      canonicalGeometricUpdate M deleted bounds hd positive tau query
        (fun current => initial (admissible.toParticleLabelPerm current)) label := by
  by_cases member : label.1 ∈ M.molecule.labels.labelSet
  · obtain ⟨line, equal⟩ := (M.molecule.labels.mem_labelSet label.1).mp member
    have labelEq : (⟨M.molecule.labels line, bounds line⟩ : Definition46ParticleLabel N) = label := Subtype.ext equal
    rw [← labelEq]
    change canonicalGeometricUpdate (canonicalRelabeledOneLayer M sigma) deleted _ hd positive tau query initial
      ⟨(canonicalRelabeledOneLayer M sigma).molecule.labels line, _⟩ = _
    rw [canonicalGeometricUpdate_line, canonicalGeometricUpdate_line,
      canonicalPhysicalInput_relabel M sigma admissible bounds]
    rfl
  · have absent : (admissible.toParticleLabelPerm label).1 ∉
        (canonicalRelabeledOneLayer M sigma).molecule.labels.labelSet := by
      change sigma label.1 ∉ (M.molecule.postcomposeLabels sigma).labels.labelSet
      rw [LabeledMolecule.postcomposeLabels_labelSet]
      intro renamed
      obtain ⟨original, present, equal⟩ := Finset.mem_image.mp renamed
      exact member (sigma.injective equal ▸ present)
    rw [canonicalGeometricUpdate_outside _ _ _ hd positive tau query initial _ absent,
      canonicalGeometricUpdate_outside M deleted bounds hd positive tau query _ label member]

/-- The literal selected ambient particle subset is the image of the
original subset under the same physical label permutation. -/
theorem canonicalParticleSubset_relabel :
    definition510Equation517LabeledMoleculeParticleSubset N (canonicalRelabeledOneLayer M sigma).molecule =
      (definition510Equation517LabeledMoleculeParticleSubset N M.molecule).image admissible.toParticleLabelPerm := by
  ext label
  obtain ⟨original, rfl⟩ := admissible.toParticleLabelPerm.surjective label
  rw [mem_definition510Equation517LabeledMoleculeParticleSubset_iff]
  change sigma original.1 ∈ (M.molecule.postcomposeLabels sigma).labels.labelSet ↔ _
  rw [LabeledMolecule.postcomposeLabels_labelSet]
  constructor
  · intro member
    obtain ⟨source, present, equal⟩ := Finset.mem_image.mp member
    have originalPresent : original.1 ∈ M.molecule.labels.labelSet := sigma.injective equal ▸ present
    exact Finset.mem_image.mpr ⟨original,
      (mem_definition510Equation517LabeledMoleculeParticleSubset_iff M.molecule original).mpr originalPresent, rfl⟩
  · intro member
    obtain ⟨source, present, equal⟩ := Finset.mem_image.mp member
    have originalPresent : original ∈ definition510Equation517LabeledMoleculeParticleSubset N M.molecule :=
      admissible.toParticleLabelPerm.injective equal ▸ present
    exact Finset.mem_image.mpr ⟨original.1,
      (mem_definition510Equation517LabeledMoleculeParticleSubset_iff M.molecule original).mp originalPresent, rfl⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
