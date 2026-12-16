module

public import Boltzmann.HardSphere.Section5ActualSubsetNullImages
public import Boltzmann.HardSphere.Section5EmptyCComplement

/-!
# Actual forward null images on every literal particle subset

The established frozen-complement null-image theorem needs only a physical
C carrier for its coordinate chart. The existing empty-word molecule gives
that chart on every subset, including the empty subset; no dynamics are
changed and no new flow or collision construction is introduced.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N : ℕ} (lambda : Definition51ParticleSubset N)

private def nullChartOneLayer : Definition57OneLayerMolecule 1 :=
  emptyCComplement (by decide) (lambda.image Subtype.val)

private theorem nullChartLabels :
    (nullChartOneLayer lambda).molecule.labels.labelSet = lambda.image Subtype.val :=
  (emptyCComplement_conditions (by decide) (lambda.image Subtype.val) ⟨2, 0⟩ (by decide)).1

private theorem nullChartBounds (line : (nullChartOneLayer lambda).molecule.data.incidence.Line) :
    (nullChartOneLayer lambda).molecule.labels line ∈ Finset.Icc 1 N := by
  have member := ((nullChartOneLayer lambda).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
  rw [nullChartLabels] at member
  obtain ⟨label, _, same⟩ := Finset.mem_image.mp member
  exact same ▸ label.2

private def nullChartMolecule : Definition53OneLayerCMolecule N 1 :=
  let M := nullChartOneLayer lambda
  let ambient := definition57ExactCanonicalAmbientRealization M (nullChartBounds lambda) M.molecule.labels.injective
  { data := M.molecule.data
    wellFormed := M.molecule.wellFormed
    isCMolecule := (emptyCComplement_conditions (by decide) (lambda.image Subtype.val) ⟨2, 0⟩ (by decide)).2.1
    layer_positive := M.layer_positive
    lowestLayer_eq := M.lowestLayer_eq
    highestLayer_eq := M.highestLayer_eq
    particleSet := ambient.particleSet
    lineLabelEquiv := ambient.lineLabelEquiv }

private theorem nullChartMolecule_particles : (nullChartMolecule lambda).particleSet = lambda := by
  ext label
  change label ∈ Finset.image
    (fun line => (⟨(nullChartOneLayer lambda).molecule.labels line, nullChartBounds lambda line⟩ : Definition46ParticleLabel N))
    Finset.univ ↔ label ∈ lambda
  constructor
  · intro member
    obtain ⟨line, _, same⟩ := Finset.mem_image.mp member
    have named := ((nullChartOneLayer lambda).molecule.labels.mem_labelSet _).mpr ⟨line, rfl⟩
    rw [nullChartLabels] at named
    obtain ⟨original, present, originalEq⟩ := Finset.mem_image.mp named
    have equal : original = label := Subtype.ext (originalEq.trans (congrArg Subtype.val same))
    exact equal ▸ present
  · intro member
    have named : label.1 ∈ (nullChartOneLayer lambda).molecule.labels.labelSet := by
      rw [nullChartLabels]
      exact Finset.mem_image_of_mem _ member
    obtain ⟨line, same⟩ := ((nullChartOneLayer lambda).molecule.labels.mem_labelSet _).mp named
    exact Finset.mem_image.mpr ⟨line, Finset.mem_univ _, Subtype.ext same⟩

/-- The original actual subset representative has outer-null forward
images on any literal subset, with every complementary label frozen. -/
theorem actualSubsetExtendedFlow_null_image_of_subset
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (query : ℝ≥0) (bad : Set (Definition51FullConfiguration d N)) (null : volume bad = 0) :
    volume (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query '' bad) = 0 := by
  have result := actualSubsetExtendedFlow_null_image (nullChartMolecule lambda) hd positive Lambda Gamma query bad null
  rwa [nullChartMolecule_particles] at result

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
