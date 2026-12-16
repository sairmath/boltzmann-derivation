module

public import Boltzmann.HardSphere.Section5ActualAECanonicalReduction
public import Boltzmann.HardSphere.Section5ActualAETopologicalCaps
public import Boltzmann.HardSphere.ExactPenrosePhysicalOneLayerCarriers

/-!
# The constructed physical source in the original bounded carrier

Existence and original component bounds are combined on one initial conull
set. The constructed source is full, has no initial links and retains all
original root labels. This does not assert uniqueness on the older decorated
carrier or an equation-(5.2) sum before the indexing convention is resolved.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- One full-input conull set supplies an original bounded physical
full-label C-molecule for every positive physical layer. The body event,
free ends and all-root lifespan are actually constructed, not premises. -/
theorem ae_exists_boundedFullPhysical_topologicalMolecule
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (capPositive : 1 ≤ Lambda) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ), 1 ≤ ell →
        ∃ M : Definition55BoundedFullPhysicalOneLayerCMolecule N ell Lambda Gamma,
          M.1.1.1.data.IsFull ∧ (∀ line, M.1.1.1.data.layers.IsRootLine line) ∧
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 M.1.1.1 initial := by
  filter_upwards [ae_allSubset_exists_topologicalMolecule (N := N) hd positive Lambda Gamma tau,
    ae_allTopologicalMolecules_originalComponentBounds (N := N) hd positive Lambda Gamma capPositive]
      with initial existsM bounded
  intro ell ellPositive
  obtain ⟨M, fullSet, noLinks, full, roots, event⟩ :=
    existsM (definition51FullParticleSubset N) ell ellPositive
  let physical : Definition55FullPhysicalOneLayerCMolecule N ell := ⟨⟨M, noLinks⟩, fullSet⟩
  have caps : Definition55AllComponentsBounded (Lambda := Lambda) (Gamma := Gamma)
      physical.toFullOneLayerCMolecule := bounded ell M tau.1 event
  exact ⟨⟨physical, caps⟩, full, roots, event⟩

end
end Boltzmann.HardSphere.Section5ActualAE
