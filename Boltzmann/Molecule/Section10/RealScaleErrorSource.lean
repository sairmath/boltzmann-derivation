module

public import Boltzmann.Molecule.Section10.RealScaleSource
public import Boltzmann.HardSphere.ExactDefinition320FErrorRootFiberFinite

/-!
# Original real error-F source with the retained clause-(1a) bounds

Source: arXiv:2408.07818v3, Definition 3.20(2), pp.31-32, read with
Definition 5.7(3b), Remark 5.8 and Proposition 10.4. The contextual reading
accepted by the user on 2026-09-28 replaces only the top component cluster
count: less than Lambda becomes at most Lambda with a unique saturated
component. Crossings, per-cluster particles and recollisions retain their
original bounds. Clause (1d) is still required only BELOW the top layer.
This is an adopted contextual interpretation, not a new author corrigendum.

State those source conditions at the ORIGINAL real scales. The existing
bounded exact-error carrier and its proved carrier bounds are reused only
as an auxiliary upper-cap interface. Saturation forces the top real Lambda
to equal its actual integer cluster count, so taking its ceiling preserves
the unique saturated component EXACTLY. No modified recurrence or epsilon
is substituted; the earlier broad committed parse is left intact.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
noncomputable section

/-- Original real error-F conditions under the accepted narrow replacement
reading. All unchanged source bounds remain explicit, including the top. -/
structure RealScaleErrorFClauses (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule) : Prop where
  lowest : M.data.layers.bounds.ellLo = 1
  highest : M.data.layers.bounds.ellHi = ell.1
  lifespans : M.data.layers.AllParticleLinesHaveNonemptyLifespan
  crossings : ∀ layer : AtomLayer M.data.layers.bounds,
    ((M.data.layers.linesCrossingAt layer).card : ℝ) ≤ scales.A layer.1
  componentClustersBelow : ∀ layer : AtomLayer M.data.layers.bounds,
    layer.1 < ell.1 → ∀ component : M.data.ExactLayerComponent layer,
      (M.data.exactLayerComponentClusterNumber layer component : ℝ) < scales.Lambda layer.1
  topComponentClusters : ∀ component : M.data.ExactLayerComponent M.data.layers.bounds.top,
    (M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top component : ℝ) ≤
      scales.Lambda ell.1
  topSaturated : ∃! component : M.data.ExactLayerComponent M.data.layers.bounds.top,
    (M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top component : ℝ) =
      scales.Lambda ell.1
  clusterParticles : ∀ layer : AtomLayer M.data.layers.bounds,
    ∀ cluster : M.data.ExactLayerCluster layer,
      (M.data.exactLayerClusterParticleNumber layer cluster : ℝ) ≤ scales.Lambda layer.1
  clusterRecollisions : ∀ layer : AtomLayer M.data.layers.bounds,
    ∀ cluster : M.data.ExactLayerCluster layer,
      M.data.exactLayerClusterRecollisionNumber M.wellFormed layer cluster ≤ (Gamma : ℤ)
  roots : ∀ layer : AtomLayer M.data.layers.bounds,
    M.data.Definition320ClauseBAt M.wellFormed layer
  forests : M.data.ExactDefinition320ClauseC M.wellFormed
  previousBelow : ∀ layer : AtomLayer M.data.layers.bounds,
    layer.1 < ell.1 → M.data.Definition320ClauseDAt M.wellFormed layer

/-- Original saturation makes the top real scale an actual cluster count;
the auxiliary ceiling does not round this source equality. -/
theorem RealScaleErrorFClauses.exists_unique_top_ceil_saturated
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    ∃! component : M.data.ExactLayerComponent M.data.layers.bounds.top,
      M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top component =
        ⌈scales.Lambda ell.1⌉₊ := by
  obtain ⟨component, saturated, unique⟩ := source.topSaturated
  have ceilEq : ⌈scales.Lambda ell.1⌉₊ =
      M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top component := by
    rw [← saturated, Nat.ceil_natCast]
  refine ⟨component, ceilEq.symm, ?_⟩
  intro other equal
  apply unique other
  exact (congrArg (fun n : ℕ => (n : ℝ)) (equal.trans ceilEq)).trans saturated

/-- Original real error-F representatives enter the EXISTING bounded exact
error carrier. All retained caps are proved from the accepted source clauses;
the unique top saturation and all original structural clauses remain. -/
theorem RealScaleErrorFClauses.toExactBoundedRepresentative
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleErrorFClauses scales Gamma ell M) :
    MoleculeData.ExactIsFErrorRepresentativeBounded (scales.ceilParameters Gamma ell) M := by
  have topIndex : M.data.layers.bounds.top.1 = ell.1 := source.highest
  refine ⟨⟨source.lowest, source.highest, source.lifespans, ?_, ?_,
    source.roots, source.forests, source.previousBelow⟩, ?_⟩
  · intro layer below
    refine ⟨?_, ?_, ?_⟩
    · have upper := (source.crossings layer).trans (Nat.le_ceil (scales.A layer.1))
      exact_mod_cast upper
    · intro component
      exact Nat.lt_ceil.mpr (source.componentClustersBelow layer below component)
    · intro cluster
      refine ⟨?_, source.clusterRecollisions layer cluster⟩
      have upper := (source.clusterParticles layer cluster).trans
        (Nat.le_ceil (scales.Lambda layer.1))
      exact_mod_cast upper
  · refine ⟨?_, source.exists_unique_top_ceil_saturated⟩
    intro component
    have upper := (source.topComponentClusters component).trans
      (Nat.le_ceil (scales.Lambda ell.1))
    exact_mod_cast upper
  · refine ⟨?_, ?_⟩
    · have upper := source.crossings M.data.layers.bounds.top
      rw [topIndex] at upper
      have rounded := upper.trans (Nat.le_ceil (scales.A ell.1))
      exact_mod_cast rounded
    · intro cluster
      refine ⟨?_, source.clusterRecollisions M.data.layers.bounds.top cluster⟩
      have upper := source.clusterParticles M.data.layers.bounds.top cluster
      rw [topIndex] at upper
      have rounded := upper.trans (Nat.le_ceil (scales.Lambda ell.1))
      exact_mod_cast rounded

/-- Every layer of the unchanged source molecule has the existing shared
carrier bounds, reusing the accepted bounded-error proof including the top. -/
theorem RealScaleErrorFClauses.exactLayerCarrierBounded
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleErrorFClauses scales Gamma ell M)
    (layer : AtomLayer M.data.layers.bounds) :
    Boltzmann.HardSphere.ExactLayerCarrierBounded M.data M.wellFormed layer
      ⌈scales.A layer.1⌉₊ ⌈scales.Lambda layer.1⌉₊ Gamma :=
  source.toExactBoundedRepresentative.exactLayerCarrierBounded layer

end
end Boltzmann.Molecule.Section10
