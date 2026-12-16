module

public import Boltzmann.Molecule.Section10.RealScaleBounds
public import Boltzmann.Molecule.CumulantFormula
public import Boltzmann.Molecule.ExactDefinition320

/-!
# Original real regular-F inequalities and a proved bounding inclusion

Locked source: Definitions 1.6(3) and 3.20(1), printed pages 14 and 31.
The source record states the original REAL cardinality comparisons on the
existing exact component/cluster carriers and retains the existing B,C,D
and all-line lifespan clauses. It contains no conclusion about global size,
rho, initial-link normalization, or enumeration.

The auxiliary natural caps are ceilings taken AFTER the real recurrence.
The theorem proves a one-way inclusion into the unchanged existing exact-F
predicate for those auxiliary parameters. It does not identify this family
with the earlier floor-before-power Proposition325Parameters model, and
does not change either existing core definition or the source inequalities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

/-- The literal regular-F source clauses with real-valued scales, on the
existing exact carriers. The established all-line convention is explicit. -/
structure RealScaleRegularFClauses (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule) : Prop where
  lowest : M.data.layers.bounds.ellLo = 1
  highest : M.data.layers.bounds.ellHi = ell.1
  lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan
  crossings : ∀ layer : AtomLayer M.data.layers.bounds,
    ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1
  componentClusters : ∀ layer : AtomLayer M.data.layers.bounds,
    ∀ component : M.data.ExactLayerComponent layer,
      (M.data.exactLayerComponentClusterNumber layer component : ℝ) < scales.Lambda layer.1
  clusterParticles : ∀ layer : AtomLayer M.data.layers.bounds,
    ∀ cluster : M.data.ExactLayerCluster layer,
      (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤ scales.Lambda layer.1
  clusterRecollisions : ∀ layer : AtomLayer M.data.layers.bounds,
    ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (Gamma : ℤ)
  roots : ∀ layer : AtomLayer M.data.layers.bounds,
    M.data.Definition320ClauseBAt M.wellFormed layer
  forests : M.data.ExactDefinition320ClauseC M.wellFormed
  previous : ∀ layer : AtomLayer M.data.layers.bounds,
    M.data.Definition320ClauseDAt M.wellFormed layer

/-- An auxiliary existing-parameter record used only for upper bounds.
No natural recurrence is imposed or asserted for these ceiling caps. -/
def RealScaleSequence.ceilParameters (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) : MoleculeData.Definition320Parameters where
  ell := ell.1
  ell_positive := (Finset.mem_Icc.mp ell.2).1
  L := scales.layers
  ell_le_L := (Finset.mem_Icc.mp ell.2).2
  particleCap k := ⌈scales.A k⌉₊
  clusterCap k := ⌈scales.Lambda k⌉₊
  recollisionCap := Gamma

/-- The original strict component inequality is transported exactly;
non-strict particle inequalities are weakened to proved auxiliary upper
caps. All carriers and all other membership clauses are unchanged. -/
theorem RealScaleRegularFClauses.toExactRepresentative
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    MoleculeData.ExactIsFRepresentative (scales.ceilParameters Gamma ell) M := by
  refine ⟨source.lowest, source.highest, source.lifespans, ?_,
    source.roots, source.forests, source.previous⟩
  intro layer
  refine ⟨?_, ?_, ?_⟩
  · have upper := (source.crossings layer).trans (Nat.le_ceil (scales.A layer.1))
    exact_mod_cast upper
  · intro component
    exact Nat.lt_ceil.mpr (source.componentClusters layer component)
  · intro cluster
    refine ⟨?_, source.clusterRecollisions layer cluster⟩
    have upper := (source.clusterParticles layer cluster).trans
      (Nat.le_ceil (scales.Lambda layer.1))
    exact_mod_cast upper

end
end Boltzmann.Molecule.Section10
