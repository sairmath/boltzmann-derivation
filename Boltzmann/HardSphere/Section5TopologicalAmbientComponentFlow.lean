module

public import Boltzmann.HardSphere.Section5TopologicalComponentNoCross

/-!
# Actual ambient body support implies the component flow factorization

The two forward implications of Lemma 5.6 are now derived on one original
input conull set: every actual component BODY event and every original
pair-UNION no-cross event follow from the ambient BODY event. Applying the
already proved actual component-flow comparison gives the full physical
flow factorization on the entire original closed interval. The reverse
BODY gluing and complete ambient raw-operator formula remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- All original component conditions in Lemma 5.6 follow from the actual
ambient body event. No component event or pair condition is a premise. -/
theorem ae_componentConditions_of_actualAmbientEvent
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell k : ℕ) (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k)
          (Definition55ExactComponentRealization N ell) ambient),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial →
        componentConditions hd positive Lambda Gamma family tau.1 initial := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_components (N := N) hd positive Lambda Gamma tau,
    ae_actualTopologicalMoleculeEvent_componentPairNoCross (N := N) hd positive Lambda Gamma tau.1]
    with initial components noCross
  intro ell k ambient family event
  exact ⟨components ell k ambient family event, noCross ell k ambient family event⟩

/-- The SAME actual full flow equals the actual partial component product
on the original ambient BODY support, throughout the CLOSED interval.
The exceptional set precedes all exact component families and queries. -/
theorem ae_actualAmbientFlow_eq_componentProduct
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell k : ℕ) (ambient : Definition55FullOneLayerCMolecule N ell)
        (family : Definition55IndexedComponentFamily (k := k)
          (Definition55ExactComponentRealization N ell) ambient),
        actualTopologicalMoleculeEvent hd positive Lambda Gamma tau ambient.1 initial →
        ∀ query ≤ tau,
          actualFullFlowMap hd positive Lambda Gamma query initial =
            ambientComposedPartialFlowMap hd positive Lambda Gamma family.particleSubsets query initial := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_componentPairNoCross (N := N) hd positive Lambda Gamma tau,
    ae_actualFullFlow_eq_componentProduct (N := N) hd positive Lambda Gamma]
    with initial noCross comparison
  intro ell k ambient family event query bounded
  exact comparison ell k (Definition55ExactComponentRealization N ell) ambient family tau
    (noCross ell k ambient family event) query bounded

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
