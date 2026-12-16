module

public import Boltzmann.Molecule.ExactDefinition320

/-!
# Finite numerical caps in the exact source family

This auxiliary source-interface lemma separates Definition 3.20's finite
numerical upper bounds from its structural clauses. It uses maxima of the
existing actual layer, component and cluster functions, including every
line-based cluster. It does not assert any structural clause or a toy
cutting conclusion from those numerical caps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

noncomputable section

private theorem toy_finite_uniform_bound {Index : Type*} [Fintype Index]
    (f : Index → ℕ) : ∃ bound : ℕ, ∀ i, f i ≤ bound := by
  classical
  exact ⟨Finset.univ.sup f, fun i => Finset.le_sup (Finset.mem_univ i)⟩

/-- Finite original layer data admit explicit natural caps for the exact
clause A. The selected parameter has the same physical top layer. -/
theorem toy_exists_exact_clauseA_parameters (M : LabeledMolecule)
    (hpositive : 1 ≤ M.data.layers.bounds.ellHi) :
    ∃ parameters : Definition320Parameters,
      parameters.ell = M.data.layers.bounds.ellHi ∧
      ∀ layer, ExactDefinition320ClauseAAt parameters M.data M.wellFormed layer := by
  classical
  obtain ⟨particleBound, hparticle⟩ := toy_finite_uniform_bound
    (fun layer : AtomLayer M.data.layers.bounds => (M.data.layers.linesCrossingAt layer).card)
  obtain ⟨componentBound, hcomponent⟩ := toy_finite_uniform_bound
    (fun pair : (layer : AtomLayer M.data.layers.bounds) × M.data.ExactLayerComponent layer =>
      M.data.exactLayerComponentClusterNumber pair.1 pair.2)
  obtain ⟨clusterBound, hcluster⟩ := toy_finite_uniform_bound
    (fun pair : (layer : AtomLayer M.data.layers.bounds) × M.data.ExactLayerCluster layer =>
      M.data.exactLayerClusterParticleNumber pair.1 pair.2)
  obtain ⟨recollisionBound, hrecollision⟩ := toy_finite_uniform_bound
    (fun pair : (layer : AtomLayer M.data.layers.bounds) × M.data.ExactLayerCluster layer =>
      (M.data.exactLayerClusterRecollisionNumber M.wellFormed pair.1 pair.2).toNat)
  let parameters : Definition320Parameters := {
    ell := M.data.layers.bounds.ellHi
    ell_positive := hpositive
    L := M.data.layers.bounds.ellHi
    ell_le_L := le_rfl
    particleCap := fun _ => particleBound
    clusterCap := fun _ => componentBound + clusterBound + 1
    recollisionCap := recollisionBound }
  refine ⟨parameters, rfl, ?_⟩
  intro layer
  refine ⟨hparticle layer, ?_, ?_⟩
  · intro component
    have hle := hcomponent ⟨layer, component⟩
    dsimp only at hle
    change M.data.exactLayerComponentClusterNumber layer component < componentBound + clusterBound + 1
    omega
  · intro cluster
    have hsize := hcluster ⟨layer, cluster⟩
    have hrank := hrecollision ⟨layer, cluster⟩
    dsimp only at hsize hrank
    change M.data.exactLayerClusterParticleNumber layer cluster ≤ componentBound + clusterBound + 1 ∧
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (recollisionBound : ℤ)
    constructor <;> omega

/-- Exact source-family membership for some finite numerical caps follows
from the original structural clauses, without omitting all-line coverage. -/
theorem toy_exists_exactF_parameters (M : LabeledMolecule)
    (hlow : M.data.layers.bounds.ellLo = 1)
    (hcoverage : M.data.layers.AllParticleLinesHaveNonemptyLifespan)
    (hB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (hC : M.data.ExactDefinition320ClauseC M.wellFormed)
    (hD : ∀ layer, M.data.Definition320ClauseDAt M.wellFormed layer) :
    ∃ parameters : Definition320Parameters, ExactIsFRepresentative parameters M := by
  have hpositive : 1 ≤ M.data.layers.bounds.ellHi := by
    rw [← hlow]
    exact M.data.layers.bounds.nonempty
  obtain ⟨parameters, htop, hA⟩ := toy_exists_exact_clauseA_parameters M hpositive
  exact ⟨parameters, hlow, htop.symm, hcoverage, hA, hB, hC, hD⟩

end
end Boltzmann.Molecule.MoleculeData
