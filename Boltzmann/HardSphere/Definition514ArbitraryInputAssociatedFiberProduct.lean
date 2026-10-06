module

public import Boltzmann.HardSphere.Definition514ArbitraryInputFlowFiberReindex
public import Boltzmann.HardSphere.Definition514LabeledAssociatedTransportFactorization

/-!
# One exact signed component-fiber sum for arbitrary ambient inputs

The original ambient associated transport is reindexed through the genuine
component-flow fiber equivalence. Its labeled associated-reduction indicator
is split by the existing actual-flow indicator theorem, and its overlap sign
is split by the actual component overlap-count identity. The input remains
an arbitrary function of the reconstructed complete ambient configuration.

The local realizations are exactly the context-derived restriction family
selected at the same ambient base, not independently supplied realizations.
All fibers use the ambient associated duration, which equals each component
associated duration by `definition514Ambient_component_associatedTransportTime_eq`.
Ambient raw summability of the constant input 1 supplies all convergence used
here. This retains the stronger raw-fiber hypothesis explicitly; it is not a
replacement for the paper-facing indicator-support injectivity condition.

Restriction closure and local uniqueness remain explicit. No factorization
of the arbitrary input, extra indicator-factorization premise, ordered
operator-composition equality, Penrose identity, or Proposition 5.16 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ}
    (layerWidth : PositiveLayerWidth)
    (context : CMoleculePrescriptionContext d M.1.data epsilon layerWidth.1)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth.1)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

/-- Constant-input raw summability makes the genuine ambient associated
transport summable on every arbitrary real-valued input. -/
theorem definition514LabeledAssociatedAmbientTransportSummable_of_ambientConstantSummable
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization
      (associatedTransportTime M.1.data layerWidth.1) (fun _ => (1 : ℝ)))
    (f : Configuration d M.1.data.incidence.lineCount → ℝ) :
    AssociatedTransportSummable
      (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
        ambientRealization)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels) layerWidth f := by
  intro output
  letI : Finite (ModifiedFlowPreimage ambientRealization
      (associatedTransportTime M.1.data layerWidth.1) output) :=
    Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
      (ambientConstantSummable output)
  change Summable (fun input : ModifiedFlowPreimage ambientRealization
    (associatedTransportTime M.1.data layerWidth.1) output => _)
  exact Summable.of_finite

private abbrev c1094ComponentAssociatedFlowFibers
    (z : Configuration d M.1.data.incidence.lineCount) :=
  (part : Option (Definition514SingleRoot M Hprev)) →
    ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part)
      (associatedTransportTime M.1.data layerWidth.1)
      (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels z part)

include hwellDefined

/-- The exact signed component-fiber summand is summable for arbitrary
ambient inputs, using only ambient constant-input raw summability and the
same explicit restriction and uniqueness hypotheses. -/
theorem definition514ArbitraryInputAssociatedComponentFiberSummable
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization
      (associatedTransportTime M.1.data layerWidth.1) (fun _ => (1 : ℝ)))
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    Summable (fun inputs : c1094ComponentAssociatedFlowFibers M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels base
        localContext hclosure z =>
      (∏ part,
        overlapAtomSign (definition514ComponentPart M Hprev part).data *
          moleculeReductionIndicator
            (definition514ComponentCertifiedPrescribedFlow M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                (fun p => hclosure p base) part)
            (reducesByLabeledAssociatedTopologicalReductionCertificate d
              (definition514ComponentPart M Hprev part).data epsilon layerWidth
                (componentLabels part)) (inputs part).1) *
        f ((definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels).symm (fun part => (inputs part).1))) := by
  letI : Finite (ModifiedFlowPreimage ambientRealization
      (associatedTransportTime M.1.data layerWidth.1) z) :=
    Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
      (ambientConstantSummable z)
  letI : Finite (c1094ComponentAssociatedFlowFibers M Hprev layerWidth context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure z) :=
    Finite.of_equiv _
      (definition514AmbientFlowPreimageEquivComponentFibers M Hprev context
        ambientLabels ambientRealization componentLabels base localContext
          (fun p => hclosure p base) hclosure hwellDefined
            (associatedTransportTime M.1.data layerWidth.1) z)
  exact Summable.of_finite

/-- The actual signed ambient associated transport of an arbitrary input is
one exact dependent-family sum over the genuine component raw flow fibers.
Every local labeled associated indicator and overlap sign is retained, and
the arbitrary input is evaluated on the actual reassembled configuration.
This does not yet identify that one sum with ordered component operators. -/
theorem definition514LabeledAssociatedTransport_eq_arbitraryInputComponentFiberTsum
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization
      (associatedTransportTime M.1.data layerWidth.1) (fun _ => (1 : ℝ)))
    (f : Configuration d M.1.data.incidence.lineCount → ℝ)
    (z : Configuration d M.1.data.incidence.lineCount) :
    associatedTransportOperator
      (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
        ambientRealization)
      (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
        epsilon layerWidth ambientLabels) layerWidth f
      (definition514LabeledAssociatedAmbientTransportSummable_of_ambientConstantSummable
        M layerWidth context ambientLabels ambientRealization
          ambientConstantSummable f) z =
      ∑' inputs : c1094ComponentAssociatedFlowFibers M Hprev layerWidth context
        ambientLabels ambientRealization componentLabels base localContext
          hclosure z,
        (∏ part,
          overlapAtomSign (definition514ComponentPart M Hprev part).data *
            moleculeReductionIndicator
              (definition514ComponentCertifiedPrescribedFlow M Hprev context
                ambientLabels ambientRealization componentLabels base localContext
                  (fun p => hclosure p base) part)
              (reducesByLabeledAssociatedTopologicalReductionCertificate d
                (definition514ComponentPart M Hprev part).data epsilon layerWidth
                  (componentLabels part)) (inputs part).1) *
          f ((definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels).symm (fun part => (inputs part).1)) := by
  let ambientIndicator := moleculeReductionIndicator
    (definition514AmbientCertifiedPrescribedFlow M context ambientLabels
      ambientRealization)
    (reducesByLabeledAssociatedTopologicalReductionCertificate d M.1.data
      epsilon layerWidth ambientLabels)
  let localIndicator := fun part => moleculeReductionIndicator
    (definition514ComponentCertifiedPrescribedFlow M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        (fun p => hclosure p base) part)
    (reducesByLabeledAssociatedTopologicalReductionCertificate d
      (definition514ComponentPart M Hprev part).data epsilon layerWidth
        (componentLabels part))
  let inverseInput := fun inputs : c1094ComponentAssociatedFlowFibers M Hprev
    layerWidth context ambientLabels ambientRealization componentLabels base
      localContext hclosure z =>
    (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
      componentLabels).symm (fun part => (inputs part).1)
  have hIndicators (inputs : c1094ComponentAssociatedFlowFibers M Hprev
      layerWidth context ambientLabels ambientRealization componentLabels base
        localContext hclosure z) :
      ambientIndicator (inverseInput inputs) =
        ∏ part, localIndicator part (inputs part).1 := by
    calc
      ambientIndicator (inverseInput inputs) =
          ∏ part, localIndicator part
            (definition514ReadNormalizedComponentConfiguration M Hprev
              ambientLabels part (componentLabels part) (inverseInput inputs)) :=
        (definition514MoleculeLabeledAssociatedReductionIndicator_product_eq_ambient
          M Hprev layerWidth context ambientLabels ambientRealization
            componentLabels base localContext hclosure hwellDefined
              (inverseInput inputs)).symm
      _ = ∏ part, localIndicator part (inputs part).1 := by
        apply Finset.prod_congr rfl
        intro part _
        apply congrArg (localIndicator part)
        exact congrFun
          ((definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels).apply_symm_apply (fun p => (inputs p).1)) part
  have hraw := definition514AmbientFlowFiberTsum_eq_componentFamilyTsum M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      hclosure hwellDefined (associatedTransportTime M.1.data layerWidth.1) z
        (fun input => ambientIndicator input * f input)
  change overlapAtomSign M.1.data *
      (∑' input : ModifiedFlowPreimage ambientRealization
        (associatedTransportTime M.1.data layerWidth.1) z,
        ambientIndicator input.1 * f input.1) =
    ∑' inputs : c1094ComponentAssociatedFlowFibers M Hprev layerWidth context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure z,
      (∏ part, overlapAtomSign (definition514ComponentPart M Hprev part).data *
        localIndicator part (inputs part).1) * f (inverseInput inputs)
  rw [hraw, definition514_overlapAtomSign_eq_componentParts_prod M Hprev,
    ← tsum_mul_left]
  apply tsum_congr
  intro inputs
  change (∏ part : Option (Definition514SingleRoot M Hprev),
      overlapAtomSign (definition514ComponentPart M Hprev part).data) *
      (ambientIndicator (inverseInput inputs) * f (inverseInput inputs)) = _
  rw [hIndicators inputs, Finset.prod_mul_distrib, mul_assoc]

end

end Boltzmann.HardSphere
