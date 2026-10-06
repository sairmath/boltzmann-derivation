module

public import Boltzmann.HardSphere.Definition514ActualRawOperatorComposition
public import Boltzmann.HardSphere.ExactPenroseEquation529

/-!
# General-context associated realization on the original one-layer carrier

The last paragraph of Definition 3.17 prescribes the dynamics of a molecule
with O-atoms using an actual all-O deletion and the resulting C-molecule's
prescription. This construction uses `GeneralMoleculePrescriptionContext`,
including its supplied deletion and target C-context, and the existing
governing property with its proved line-count transport and inherited
normalized labeling. No C-molecule assumption is made on the source.

The associated realization remains indexed by the ORIGINAL source molecule,
and its reduction predicate is the exact labeled associated reduction for
that source. Its stronger universal raw summability is derived from the
explicit constant-input raw-summability hypothesis at the one-layer time.

For an existing retained boundary, a constructor replaces ONLY `associated`.
It uses `Identity.equivFin`, matching the unchanged physical retained chart.
The NEW equation-(5.29) operator is evaluated using the supplied actual raw
flow, the original truncated and AL-prime multipliers, the original sign,
and the original frozen complementary coordinates.

This does not construct the general context, its target reduction oracle,
the dynamics, or constant-input summability. It does not identify the
context's deletion with the retained carrier boundary's separate deletion,
or the prescribed governing property with the separate truncated rule. It
does not compare the new associated package with the old arbitrary one.
Compatibility of general-context deletion with component restriction is not
proved here, so no existing C-context component-composition theorem or full
equation (5.59) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

section GeneralContext

variable {d ell : ℕ} {epsilon : ℝ}
    (M : Definition57OneLayerMolecule ell) (tau : PositiveLayerWidth)
    (context : GeneralMoleculePrescriptionContext d M.molecule.data epsilon tau.1)
    (labels : NormalizedLineLabeling M.molecule.data.incidence)
    (dynamics : ModifiedDynamicsRealization epsilon
      (generalMoleculePrescribedGoverningProperty context labels))
    (constantSummable : ModifiedFlowFiberSummable dynamics tau.1
      (fun _ => (1 : ℝ)))

/-- Package the actual general-context prescribed flow on the original
source, with its exact labeled associated reduction. Universal raw
summability follows from the stated constant-input hypothesis. -/
def definition529GeneralContextAssociatedRealization :
    Definition57AssociatedTransportRealization d ell M epsilon tau where
  IsPrescribed := definition317GeneralMoleculePrescriptionPredicate context
  flow :=
    { dynamics :=
        { labels := labels
          governingProperty := generalMoleculePrescribedGoverningProperty context labels
          realization := dynamics }
      prescribed := rfl }
  reducesToM := reducesByLabeledAssociatedTopologicalReductionCertificate d
    M.molecule.data epsilon tau labels
  rawSummable f := by
    change ModifiedFlowFiberSummable dynamics
      (associatedTransportTime M.molecule.data tau.1) f
    rw [definition57AssociatedTransportTime_eq_tau]
    exact definition514RawFlowFiberSummable_of_constantSummable dynamics
      tau.1 constantSummable f

/-- The actual supplied source-carrier dynamics are unchanged. -/
@[simp]
theorem definition529GeneralContextAssociatedRealization_dynamics :
    (definition529GeneralContextAssociatedRealization M tau context labels
      dynamics constantSummable).flow.dynamics.realization = dynamics :=
  rfl

/-- The associated reduction still targets the original source molecule,
not the C-molecule reached by the context's all-O deletion. -/
@[simp]
theorem definition529GeneralContextAssociatedRealization_reducesToM :
    (definition529GeneralContextAssociatedRealization M tau context labels
      dynamics constantSummable).reducesToM =
      reducesByLabeledAssociatedTopologicalReductionCertificate d
        M.molecule.data epsilon tau labels :=
  rfl

/-- On every real-valued input, the package's raw transport is exactly the
actual general-context modified-flow operator at the printed time `tau`. -/
theorem definition529GeneralContextAssociatedRealization_transportOperator_apply
    (f : Configuration d M.molecule.data.incidence.lineCount → ℝ)
    (z : Configuration d M.molecule.data.incidence.lineCount) :
    (definition529GeneralContextAssociatedRealization M tau context labels
        dynamics constantSummable).transportOperator f z =
      modifiedFlowOperator dynamics tau.1 f
        (definition514RawFlowFiberSummable_of_constantSummable dynamics
          tau.1 constantSummable f) z := by
  change modifiedFlowOperator dynamics
    (associatedTransportTime M.molecule.data tau.1) f
    ((definition529GeneralContextAssociatedRealization M tau context labels
      dynamics constantSummable).rawSummable f) z = _
  simp only [definition57AssociatedTransportTime_eq_tau]

end GeneralContext

namespace Definition510Equation529RetainedBoundary

variable {d ell N s Lambda Gamma : ℕ} {epsilon : ℝ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {two_le_Lambda : 2 ≤ Lambda}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)

/-- A NEW retained boundary using the supplied general-context prescribed
flow. The source may contain O-atoms. Every physical, truncated-dynamics,
and original AL-prime field remains unchanged, and the normalized labels
are the exact labels used by `retainedPhaseEquiv`. -/
def withGeneralContextAssociated
    (context : GeneralMoleculePrescriptionContext d realization.retained.molecule.data
      epsilon tau.1)
    (dynamics : ModifiedDynamicsRealization epsilon
      (generalMoleculePrescribedGoverningProperty context Identity.equivFin))
    (constantSummable : ModifiedFlowFiberSummable dynamics tau.1
      (fun _ => (1 : ℝ))) :
    Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau :=
  { realization with
    associated := definition529GeneralContextAssociatedRealization
      realization.retained tau context Identity.equivFin dynamics constantSummable }

variable
    (context : GeneralMoleculePrescriptionContext d realization.retained.molecule.data
      epsilon tau.1)
    (dynamics : ModifiedDynamicsRealization epsilon
      (generalMoleculePrescribedGoverningProperty context Identity.equivFin))
    (constantSummable : ModifiedFlowFiberSummable dynamics tau.1
      (fun _ => (1 : ℝ)))

/-- The NEW boundary preserves the original physical carrier and cluster
boundary, truncated rule and dynamics, forest ancestry, AL-prime pairs,
and selected interaction contexts. It does not replace them by data from
the independent deletion inside the general prescription context. -/
theorem withGeneralContextAssociated_physicalData :
    let updated := realization.withGeneralContextAssociated
      context dynamics constantSummable
    updated.retained = realization.retained ∧
      updated.equation510Boundary = realization.equation510Boundary ∧
      updated.rule = realization.rule ∧
      updated.truncated = realization.truncated ∧
      updated.selectedOAtomEquiv = realization.selectedOAtomEquiv ∧
      updated.lineEmbedding = realization.lineEmbedding ∧
      updated.sourceDeletedEdge = realization.sourceDeletedEdge ∧
      updated.allowedPrimePair = realization.allowedPrimePair ∧
      updated.interactionContext = realization.interactionContext := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact raw transport for the NEW boundary on the original physical
carrier. The supplied general-context flow is conjugated through the
unchanged chart, with the original complementary coordinates frozen. -/
theorem withGeneralContextAssociated_transportOnPhase_apply
    (f : Definition51FullConfiguration d N → ℝ)
    (z0 : Definition51FullConfiguration d N) :
    let input := fun z : Configuration d
        realization.retained.molecule.data.incidence.lineCount =>
      f (definition51MergeConfiguration
        realization.equation510Boundary.ambient.particleSet
        (realization.retainedPhaseEquiv.symm z)
        (definition51RestrictComplementConfiguration
          realization.equation510Boundary.ambient.particleSet z0))
    (realization.withGeneralContextAssociated
        context dynamics constantSummable).transportOnPhase f z0 =
      modifiedFlowOperator dynamics tau.1 input
        (definition514RawFlowFiberSummable_of_constantSummable dynamics
          tau.1 constantSummable input)
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) := by
  exact definition529GeneralContextAssociatedRealization_transportOperator_apply
    realization.retained tau context Identity.equivFin dynamics constantSummable _ _

/-- Exact equation-(5.29) evaluation for the NEW general-context boundary.
The original sign and BOTH original multipliers act on the reconstructed
physical configuration before the supplied actual raw flow is evaluated. -/
theorem withGeneralContextAssociated_artificialPenroseOperator_apply
    (f : Definition51FullConfiguration d N → ℝ)
    (z0 : Definition51FullConfiguration d N) :
    let input := fun normalized : Configuration d
        realization.retained.molecule.data.incidence.lineCount =>
      let z := definition51MergeConfiguration
        realization.equation510Boundary.ambient.particleSet
        (realization.retainedPhaseEquiv.symm normalized)
        (definition51RestrictComplementConfiguration
          realization.equation510Boundary.ambient.particleSet z0)
      realization.truncatedIndicator z *
        (realization.allowedPrimeNoninteractionMultiplier z * f z)
    (realization.withGeneralContextAssociated
        context dynamics constantSummable).artificialPenroseOperator f z0 =
      (-1 : ℝ) ^ F.1.card *
        modifiedFlowOperator dynamics tau.1 input
          (definition514RawFlowFiberSummable_of_constantSummable dynamics
            tau.1 constantSummable input)
          (realization.retainedPhaseEquiv
            (definition51RestrictConfiguration
              realization.equation510Boundary.ambient.particleSet z0)) := by
  rw [(realization.withGeneralContextAssociated context dynamics constantSummable
    ).definition510Equation529AtRetainedBoundary f z0]
  exact congrArg (fun value : ℝ => (-1 : ℝ) ^ F.1.card * value)
    (realization.withGeneralContextAssociated_transportOnPhase_apply
      context dynamics constantSummable
      (fun z => realization.truncatedIndicator z *
        (realization.allowedPrimeNoninteractionMultiplier z * f z)) z0)

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
