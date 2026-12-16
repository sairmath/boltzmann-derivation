module

public import Boltzmann.HardSphere.Section5PenroseSupportActualCreation
public import Boltzmann.HardSphere.RootedPenroseCanonicalDocking

/-!
# The original creation trace reads the paper cluster indicator exactly

At the trace's genuine all-O deletion the old canonical reconstruction is
literally the canonical base component. Reindex its complete cluster
product through the established cluster-component equivalence. This is the
first paper factor on the actual body events, at every physical input.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- The COMPLETE first factor of (5.10), at the trace's actual deletion,
is precisely the original base-component BODY indicator product. -/
theorem creationTrace_clusterSupport_eq_components
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (M : Definition57OneLayerMolecule ell)
    {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
    (trace : Definition510CreationTrace base G schedule M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (initial : Definition51FullConfiguration d N) :
    clusterSupportIndicator M (definition510CreationTrace_carrierBoundary M trace)
        hd positive Lambda Gamma tau.1 initial =
      actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial := by
  let indices := (definition510CreationTrace_clusterComponentEquiv M trace).trans
    (definition55AmbientComponentEnumeration base).symm
  unfold clusterSupportIndicator actualCanonicalComponentIndicatorProduct
  apply Fintype.prod_equiv indices
  intro cluster
  have molecules := definition510CreationTrace_reconstructionMolecule_eq M trace cluster
  change (if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
      (definition57ExactClusterReconstructionMolecule M trace.allODeletedCMolecule cluster
        (definition510CreationTrace_labelBounds M trace) (definition510CreationTrace_labelInjective M trace))
        initial then (1 : ℝ) else 0) = _
  rw [molecules]
  change (if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
      (definition55CanonicalComponentMolecule base
        (definition510CreationTrace_clusterComponentEquiv M trace cluster)) initial then (1 : ℝ) else 0) =
    if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
      (definition55CanonicalComponentMolecule base (definition55AmbientComponentEnumeration base
        ((definition55AmbientComponentEnumeration base).symm
          (definition510CreationTrace_clusterComponentEquiv M trace cluster)))) initial then 1 else 0
  rw [Equiv.apply_symm_apply]

/-- All component witnesses of the actual chronological construction make
the original paper cluster factor exactly one, without an AE premise. -/
theorem ActualChronologicalCreation.clusterSupport_eq_one
    {d N ell : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon} {Lambda Gamma : ℕ}
    {tau : PositiveLayerWidth} {initial : Definition51FullConfiguration d N}
    {witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial}
    {G : Finset (Definition510PossibleOverlap base)}
    (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G) :
    clusterSupportIndicator created.oneLayer (definition510CreationTrace_carrierBoundary created.oneLayer created.trace)
      hd positive Lambda Gamma tau.1 initial = 1 := by
  rw [creationTrace_clusterSupport_eq_components base created.oneLayer created.trace]
  apply Finset.prod_eq_one
  intro index _
  exact ite_eq_left ⟨witnesses index⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
