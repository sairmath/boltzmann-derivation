module

public import Boltzmann.HardSphere.Definition514ArbitraryInputTransportComposition
public import Boltzmann.HardSphere.Definition514ComponentFiberFinite
public import Boltzmann.HardSphere.Definition514LabeledAssociatedTransportFactorization

/-!
# Associated transports of the actual restriction-selected component flows

The actual component realization family already supplies certified dynamics
for the literal Definition-3.17 context and its specified normalized chart.
Ambient constant-input summability supplies universal local raw summability
through the genuine product-flow conjugacy. The exact one-layer duration
identity therefore fills the existing associated-transport realization
without choosing unrelated local flows or adding a local analytic premise.

The reduction predicate is the existing label-compatible associated-reduction
certificate used in the earlier component factorization. It is not silently
replaced by bare reduction or asserted equivalent to that weaker predicate.
All semantic restriction-closure and local well-definedness hypotheses remain.
This package makes the genuine local transports available to the arbitrary-
input two-lift theorem; it does not by itself prove the remaining full finite
ordered composition or identify a physical Penrose operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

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
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization
      layerWidth.1 (fun _ => (1 : ℝ)))

include hwellDefined

/-- The existing associated-transport realization for each actual component,
using exactly the restriction-selected flow, its Definition-3.17 prescription
context, and the existing labeled associated-reduction certificate. Universal
local raw summability is derived from the ambient constant-input hypothesis. -/
def definition514ActualComponentTransportRealization
    (part : Option (Definition514SingleRoot M Hprev)) :
    Definition57AssociatedTransportRealization d ell
      (definition514ActualComponentOneLayerMolecule M Hprev part)
      epsilon layerWidth where
  IsPrescribed := definition317MoleculePrescriptionPredicate (localContext part)
  flow := definition514ComponentCertifiedPrescribedFlow M Hprev context
    ambientLabels ambientRealization componentLabels base localContext
      (fun p => hclosure p base) part
  reducesToM := reducesByLabeledAssociatedTopologicalReductionCertificate d
    (definition514ComponentPart M Hprev part).data epsilon layerWidth
      (componentLabels part)
  rawSummable f := by
    change ModifiedFlowFiberSummable
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part)
      (associatedTransportTime
        (definition514ActualComponentOneLayerMolecule M Hprev part).molecule.data
        layerWidth.1) f
    rw [definition57AssociatedTransportTime_eq_tau]
    exact definition514ComponentFlowFiberSummable_of_ambientConstantSummable
      M Hprev context ambientLabels ambientRealization componentLabels base
        localContext hclosure hwellDefined layerWidth.1 ambientConstantSummable
          part f

/-- The entire certified local dynamics package is the existing actual one;
this retains its labels, governing property, realization and prescription. -/
theorem definition514ActualComponentTransportRealization_flow
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ActualComponentTransportRealization M Hprev layerWidth context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined ambientConstantSummable part).flow =
      definition514ComponentCertifiedPrescribedFlow M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part := rfl

/-- The reduction predicate is precisely the existing label-compatible
associated-reduction certificate, with the same positive layer width. -/
theorem definition514ActualComponentTransportRealization_reducesToM
    (part : Option (Definition514SingleRoot M Hprev)) :
    (definition514ActualComponentTransportRealization M Hprev layerWidth context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined ambientConstantSummable part).reducesToM =
      reducesByLabeledAssociatedTopologicalReductionCertificate d
        (definition514ComponentPart M Hprev part).data epsilon layerWidth
          (componentLabels part) := rfl

/-- The packaged signed operator evaluates as the existing signed associated
transport on the actual selected component flow and its unchanged labeled
reduction indicator. The sign and associated duration are not modified. -/
theorem definition514ActualComponentTransportRealization_signedOperator_apply
    (part : Option (Definition514SingleRoot M Hprev))
    (f : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (z : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    (definition514ActualComponentTransportRealization M Hprev layerWidth context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined ambientConstantSummable part).signedOperator f z =
      associatedTransportOperator
        (definition514ComponentCertifiedPrescribedFlow M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part)
        (reducesByLabeledAssociatedTopologicalReductionCertificate d
          (definition514ComponentPart M Hprev part).data epsilon layerWidth
            (componentLabels part))
        layerWidth f
        ((definition514ActualComponentTransportRealization M Hprev layerWidth context
          ambientLabels ambientRealization componentLabels base localContext
            hclosure hwellDefined ambientConstantSummable part).associatedSummable f) z := rfl

end

end Boltzmann.HardSphere
