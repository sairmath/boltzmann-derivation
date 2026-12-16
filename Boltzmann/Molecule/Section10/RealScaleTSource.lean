module

public import Boltzmann.Molecule.Section10.RealScaleSource

/-!
# The literal real-scale single-layer T source

Definition 3.20(3) retains its original singleton interval, absence of
initial links, unique root labeled one, exact component/cluster carriers
and real cardinality comparisons. The unchanged exact-T predicate receives
only a proved one-way ceiling inclusion, evaluated after the real scales.
No size, rho, coding, reconstruction or counting conclusion is a field.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

noncomputable section

/-- Original single-layer source clauses, with the literal real scales. -/
structure RealScaleTClauses (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule) : Prop where
  lowest : M.data.layers.bounds.ellLo = ell.1
  highest : M.data.layers.bounds.ellHi = ell.1
  noLinks : M.data.incidence.linkCount = 0
  uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M
  crossings : ((M.data.layers.linesCrossingAt M.data.layers.bounds.top).card : ℝ) ≤ scales.A ell.1
  componentClusters : ∀ component : M.data.ExactLayerComponent M.data.layers.bounds.top,
    (M.data.exactLayerComponentClusterNumber M.data.layers.bounds.top component : ℝ) < scales.Lambda ell.1
  clusterParticles : ∀ cluster : M.data.ExactLayerCluster M.data.layers.bounds.top,
    (M.data.exactLayerClusterParticleNumber M.data.layers.bounds.top cluster : ℝ) ≤ scales.Lambda ell.1
  clusterRecollisions : ∀ cluster : M.data.ExactLayerCluster M.data.layers.bounds.top,
    M.data.exactLayerClusterRecollisionNumber M.wellFormed M.data.layers.bounds.top cluster ≤ (Gamma : ℤ)
  roots : M.data.Definition320ClauseBAt M.wellFormed M.data.layers.bounds.top
  forest : M.data.ExactLayerClusterGraphIsForest M.wellFormed M.data.layers.bounds.top
  initialForest : M.data.BottomInitialLinkGraphIsForest M.wellFormed

/-- Auxiliary T caps are ceilings of the original real values. -/
def RealScaleSequence.ceilTParameters (scales : RealScaleSequence) (Gamma : ℕ)
    (ell : PositiveCumulantLayerIndex scales.layers) (large : 1 ≤ |Real.log scales.epsilon|) :
    MoleculeData.Definition320TParameters where
  ell := ell.1
  ell_positive := (Finset.mem_Icc.mp ell.2).1
  L := scales.layers
  ell_le_L := (Finset.mem_Icc.mp ell.2).2
  particleCap := ⌈scales.A ell.1⌉₊
  particleCap_positive := Nat.one_le_ceil_iff.mpr (by
    rw [scales.A_eq_log_pow (Finset.mem_Icc.mp ell.2).2]
    exact pow_pos (by linarith) _)
  clusterCap := ⌈scales.Lambda ell.1⌉₊
  recollisionCap := Gamma

/-- Source clauses imply the existing exact-T membership on the SAME original
molecule, singleton index, root label and complete cluster carriers. -/
theorem RealScaleTClauses.toExactRepresentative
    {scales : RealScaleSequence} {Gamma : ℕ}
    {ell : PositiveCumulantLayerIndex scales.layers} {M : LabeledMolecule}
    (source : RealScaleTClauses scales Gamma ell M)
    (large : 1 ≤ |Real.log scales.epsilon|) :
    MoleculeData.ExactIsTRepresentative (scales.ceilTParameters Gamma ell large) M := by
  refine ⟨source.lowest, source.highest, source.noLinks, source.uniqueRoot, ?_,
    source.roots, source.forest, source.initialForest⟩
  refine ⟨?_, ?_, ?_⟩
  · have bound := source.crossings.trans (Nat.le_ceil (scales.A ell.1))
    exact_mod_cast bound
  · intro component
    exact Nat.lt_ceil.mpr (source.componentClusters component)
  · intro cluster
    refine ⟨?_, source.clusterRecollisions cluster⟩
    have bound := (source.clusterParticles cluster).trans (Nat.le_ceil (scales.Lambda ell.1))
    exact_mod_cast bound

end
end Boltzmann.Molecule.Section10
