module

public import Boltzmann.HardSphere.Equation587OriginalTreeBoundaryWeight
public import Boltzmann.HardSphere.Section5GeometricSourceAEPropagation
public import Boltzmann.Statistical.ContactBoundary

/-!
# Contact-null boundary choices in the full original nested weight

The literal forest's near/far equality choices differ only at physical
pair contact. The original finite-label product volume makes these sets
null. Propagating that actual input AE equality through every genuine
mixed source step proves boundary-choice independence of the ENTIRE
original nested weight. Pointwise contact values remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Equation587OriginalBoundaryIndependence
open Classical Boltzmann.Molecule MeasureTheory
open Equation587OriginalClassSections Equation587OriginalRecursiveChoices
open Equation587OriginalTreeBoundaryWeight Section5GeometricCSourceWeight
open scoped NNReal BigOperators
noncomputable section

private theorem ae_pair_distance_ne {d : ℕ} {roots : Finset ℕ} {epsilon : ℝ}
    (positive : 0 < epsilon) (pair : Sym2 (Equation571InitialVertex roots)) :
    ∀ᵐ phases : LabelConfiguration d roots ∂volume,
      Section5Equation588.literalInitialForestDistance phases pair ≠ epsilon := by
  induction pair using Sym2.inductionOn with
  | _ first second =>
      let names := Fintype.equivFin (Equation571InitialVertex roots)
      let chart := MeasurableEquiv.arrowCongr' names (MeasurableEquiv.refl (PhasePoint d))
      have preserving : MeasurePreserving chart volume volume :=
        volume_preserving_arrowCongr' names (MeasurableEquiv.refl (PhasePoint d)) (MeasurePreserving.id _)
      have avoids := measure_eq_zero_iff_ae_notMem.mp
        (Statistical.configurationContactSet_volume_zero (d := d) positive (names first) (names second))
      filter_upwards [preserving.quasiMeasurePreserving.ae avoids] with phases outside
      change dist (position (phases (names.symm (names first))))
        (position (phases (names.symm (names second)))) ≠ epsilon at outside
      have separated : dist (position (phases first)) (position (phases second)) ≠ epsilon := by
        simpa only [Equiv.symm_apply_apply] using outside
      exact separated

/-- The actual initial H0 density and complete literal forest product are
AE independent of every edge's near/far equality value, for positive epsilon. -/
theorem ae_initialForestInput_boundary {d : ℕ} {roots : Finset ℕ}
    (forest : Equation571InitialForestSummand roots) {epsilon : ℝ} (positive : 0 < epsilon)
    (fA : ApproximateOneParticleDensity d)
    (first second : forest.Edge → InitialLinkBoundaryConvention) :
    initialForestInput forest epsilon fA first =ᵐ[volume]
      initialForestInput forest epsilon fA second := by
  have all := ae_all_iff.mpr (fun edge : forest.Edge => ae_pair_distance_ne (d := d) positive edge.1)
  filter_upwards [all] with phases separated
  unfold initialForestInput
  congr 1
  apply Finset.prod_congr rfl
  intro edge _
  exact initialLinkDistanceFactorRelation_unique_of_ne (separated edge)
    (initialLinkDistanceFactor_satisfies_printed_relation (first edge) d epsilon _)
    (initialLinkDistanceFactor_satisfies_printed_relation (second edge) d epsilon _)

variable {parameters : Proposition325Parameters} (selectors : Sections parameters)
  (deleted : ∀ layer roots (c : Definition511FAtRoot (layerCaps parameters layer) layer roots),
    AllODeletedCMolecule ((selectors layer roots).choose c).1.data)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)

/-- The complete prior AE equality is propagated through every actual
mixed step and nonroot integral. No boundary equality or integrability
premise replaces the original contact-null argument. -/
theorem ae_localWeight_boundary : ∀ (layer : ℕ) (roots : Finset ℕ) (tree : Tree selectors layer roots)
    (first second : (leafForest selectors tree).Edge → InitialLinkBoundaryConvention),
    localWeight selectors deleted hd positive tau fA layer roots tree first =ᵐ[volume]
      localWeight selectors deleted hd positive tau fA layer roots tree second
  | 0, _, forest, first, second => ae_initialForestInput_boundary forest positive fA first second
  | layer + 1, roots, tree, first, second => by
      let selected := (selectors (layer + 1) roots).choose tree.1.1
      let previous := (choiceLiteralEquiv (selectors (layer + 1) roots) tree.1).2
      have lower := ae_localWeight_boundary layer previous.1 tree.2 first second
      have propagated := Section5GeometricSourceAEPropagation.ae_sourceStep_prior
        selected.1 (deleted (layer + 1) roots tree.1.1) previous.1 roots previous.2.1
        (definition57ExactFAtRoot_rootLabelSet_eq selected) hd positive tau
        (localWeight selectors deleted hd positive tau fA layer previous.1 tree.2 first)
        (localWeight selectors deleted hd positive tau fA layer previous.1 tree.2 second) lower
      filter_upwards [propagated] with phases same
      exact same (fA ((layer : ℝ≥0) * tau.1))

/-- The EXISTING original weight is AE independent of two arbitrary total
edge-boundary families. Only their actual leaf values are queried. -/
theorem ae_weight_boundary
    (first second : ∀ roots (forest : Equation571InitialForestSummand roots),
      forest.Edge → InitialLinkBoundaryConvention)
    (layer : ℕ) (roots : Finset ℕ) (tree : Tree selectors layer roots) :
    weight selectors deleted hd positive tau fA first layer roots tree =ᵐ[volume]
      weight selectors deleted hd positive tau fA second layer roots tree := by
  rw [← localWeight_readback selectors deleted hd positive tau fA first layer roots tree,
    ← localWeight_readback selectors deleted hd positive tau fA second layer roots tree]
  exact ae_localWeight_boundary selectors deleted hd positive tau fA layer roots tree _ _

end
end Boltzmann.HardSphere.Equation587OriginalBoundaryIndependence
