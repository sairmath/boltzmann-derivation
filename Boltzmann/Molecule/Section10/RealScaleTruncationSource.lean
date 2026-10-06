module

public import Boltzmann.Molecule.Section10.RealScaleSource

/-!
# Original real-scale truncation-error source

Definition 3.20(4), equation (3.7), printed page 32, with the original
real recurrence (1.32). All lower-layer clauses, the complete lifespan
condition, initial forest, connected C-only top, its original 3 Lambda
and 2 Gamma bounds, and the ORIGINAL strict disjunctive trigger remain.
No carrier-size or coding conclusion is a field. Only lower layers enter
the old ceiling-cap interface; rounding the strict top trigger is neither
needed nor asserted.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
noncomputable section

/-- Literal real Definition-3.20(4) clauses on all original carriers. -/
structure RealScaleTruncationFClauses (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule) : Prop where
  lowest : M.data.layers.bounds.ellLo = 1
  highest : M.data.layers.bounds.ellHi = ell.1
  lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan
  crossings : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1
  componentClusters : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    ∀ component : M.data.ExactLayerComponent layer,
      (M.data.exactLayerComponentClusterNumber layer component : ℝ) < scales.Lambda layer.1
  clusterParticles : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    ∀ cluster : M.data.ExactLayerCluster layer,
      (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤ scales.Lambda layer.1
  clusterRecollisions : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (Gamma : ℤ)
  roots : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    M.data.Definition320ClauseBAt M.wellFormed layer
  forests : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    M.data.ExactLayerClusterGraphIsForest M.wellFormed layer
  initialForest : M.data.BottomInitialLinkGraphIsForest M.wellFormed
  previous : ∀ layer : AtomLayer M.data.layers.bounds, layer.1 < ell.1 →
    M.data.Definition320ClauseDAt M.wellFormed layer
  topConnected : M.data.TopLayerConnectedApartFromEmptyRootLines
  topOnlyC : M.data.incidence.IsCAtomSet (M.data.layers.atomsAt M.data.layers.bounds.top)
  topParticles : ((M.data.layers.linesOccurringAt M.data.layers.bounds.top).card : ℝ) ≤
    3 * scales.Lambda ell.1
  topRecollisions : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
    (M.data.layers.atomsAt M.data.layers.bounds.top) ≤ (2 * Gamma : ℕ)
  truncated :
    scales.Lambda ell.1 < ((M.data.layers.linesOccurringAt M.data.layers.bounds.top).card : ℝ) ∨
      (Gamma : ℤ) < M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt M.data.layers.bounds.top)

/-- Lower-layer membership in the existing complete carrier interface is
proved by one-way ceilings AFTER evaluating the original real scales.
No natural-cap replacement of the exceptional top or its trigger is made. -/
theorem RealScaleTruncationFClauses.lowerExactClauseA
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTruncationFClauses scales Gamma ell M)
    (layer : AtomLayer M.data.layers.bounds) (earlier : layer.1 < ell.1) :
    MoleculeData.ExactDefinition320ClauseAAt (scales.ceilParameters Gamma ell)
      M.data M.wellFormed layer := by
  refine ⟨?_, ?_, ?_⟩
  · have upper := (source.crossings layer earlier).trans (Nat.le_ceil (scales.A layer.1))
    exact_mod_cast upper
  · intro component
    exact Nat.lt_ceil.mpr (source.componentClusters layer earlier component)
  · intro cluster
    refine ⟨?_, source.clusterRecollisions layer earlier cluster⟩
    have upper := (source.clusterParticles layer earlier cluster).trans
      (Nat.le_ceil (scales.Lambda layer.1))
    exact_mod_cast upper

end
end Boltzmann.Molecule.Section10
