module

public import Boltzmann.HardSphere.ExactPenroseEquation510
public import Boltzmann.HardSphere.ExactPenroseEquation517ComplementCarrier
public import Boltzmann.HardSphere.ExactPenroseEquation527
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517ExtensionalSeries
public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators

/-!
# The certified physical source operator in equation (5.25)

The last line of equation (5.25) replaces a physical source presentation
consisting of a base molecule, a selected forest, and its propositionally
realized target by the created molecule `M_F`.  This file constructs the
corresponding operator block on the literal one-based full configuration
carrier.  Chronological schedules remain witnesses of target realizability;
they are not extra coordinates of the paper's summation index.

Every realized target has one positive layer, the complete label set `[N]`,
and no initial links.  Its physical labels therefore give a canonical exact
ambient realization, with particle subset equal to the full subset.  After
supplying the genuinely geometric remainder of the equation-(5.10) carrier
boundary and a certified molecule-prescribed dynamics, the operator below is

`S_{M_F}(tau) o multiplication(1_{M_F}^{Lambda,Gamma})`.

The complete source term is obtained by composing this block on the right
with the existing concrete Definition-5.3 noninteraction multiplier over
`AL(F)`.  Thus the module distinguishes the created-molecule core from the
full equation-(5.25) summand instead of silently dropping the residual
product.

Here the multiplier is the existing boundary-certified equation-(5.10)
indicator.  Consequently this module inherits, without strengthening, the
two explicit limitations of that construction: the cluster reconstruction
boundary is not yet constructed canonically, and its certified order event
has not yet been proved equivalent to the literal paper `1_prec` event.

The source operator uses the printed sign `(-1)^|F|`.  The creation trace
proves that this equals the overlap-atom sign of `M_F`, so representative-level
source/created compatibility of the created-molecule core is a theorem rather
than an equality premise.  The complete summand descends to the extensional
source quotient under concrete naturality of its flow map, equation-(5.10)
indicator, and `AL(F)` multiplier.

Full source-to-created compatibility is not claimed.  Its remaining content
is to prove that the source-dependent `AL(F)` realization and multiplier are
determined by, and natural under reconstruction from, the created target.
That is the exact geometric gap behind the still-explicit equation-(5.25)
bijection boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

/-! ## The exact physical carrier of a created target -/

/-- A physical created target remains in the unique layer of its base. -/
theorem definition510Equation525PhysicalCreatedTarget_isSingleLayerAt
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition57IsSingleLayerAt ell target.1 := by
  rcases target.2 with ⟨base, F, realized⟩
  rcases realized with ⟨schedule, ⟨trace⟩⟩
  exact trace.target_isSingleLayerAt

/-- The physical layer of a created target is positive because it is the
layer of its bounded physical base. -/
theorem definition510Equation525PhysicalCreatedTarget_layerPositive
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    1 ≤ ell := by
  rcases target.2 with ⟨base, F, realized⟩
  exact (definition510Equation525PhysicalUnderlyingBase base).1.layer_positive

/-- Package a physical created target as the exact one-layer carrier used by
Definition 5.7 and equation (5.10). -/
def definition510Equation525PhysicalCreatedTargetOneLayerMolecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition57OneLayerMolecule ell where
  molecule := target.1
  layer_positive :=
    definition510Equation525PhysicalCreatedTarget_layerPositive target
  lowestLayer_eq :=
    (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).1
  highestLayer_eq :=
    (definition510Equation525PhysicalCreatedTarget_isSingleLayerAt target).2

@[simp]
theorem definition510Equation525PhysicalCreatedTargetOneLayerMolecule_molecule
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target).molecule =
      target.1 :=
  rfl

/-- Creation preserves the complete physical label set `[N]`. -/
theorem definition510Equation525PhysicalCreatedTarget_labelSet_eq_full
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    target.1.labels.labelSet = Finset.Icc 1 N := by
  rcases target.2 with ⟨base, F, realized⟩
  rcases realized with ⟨schedule, ⟨trace⟩⟩
  exact trace.target_labelSet_eq_full

/-- Every physical label of a created target belongs to the ambient interval
`[N]`. -/
theorem definition510Equation525PhysicalCreatedTarget_labels_subset
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    target.1.labels.labelSet ⊆ Finset.Icc 1 N := by
  rw [definition510Equation525PhysicalCreatedTarget_labelSet_eq_full target]

/-- The physical labeling of a created target supplies its exact ambient
realization without choosing an unrelated finite-carrier equivalence. -/
def definition510Equation525PhysicalCreatedTargetExactAmbientRealization
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition57ExactAmbientRealization N
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) where
  particleSet :=
    definition510Equation517LabeledMoleculeParticleSubset N target.1
  lineLabelEquiv :=
    definition510Equation517LabeledMoleculeLineLabelEquiv target.1
      (definition510Equation525PhysicalCreatedTarget_labels_subset target)
  label_eq _ := rfl

/-- The canonical ambient particle subset of a created target is literally
the full subset `[N]`. -/
@[simp]
theorem
    definition510Equation525PhysicalCreatedTargetExactAmbientRealization_particleSet
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
        target).particleSet = definition51FullParticleSubset N := by
  change
    definition510Equation517LabeledMoleculeParticleSubset N target.1 =
      definition51FullParticleSubset N
  ext label
  simp only [mem_definition510Equation517LabeledMoleculeParticleSubset_iff,
    definition51FullParticleSubset, Finset.mem_univ, iff_true]
  rw [definition510Equation525PhysicalCreatedTarget_labelSet_eq_full target]
  exact label.2

/-! ## A concrete molecule-prescribed flow on the full physical carrier -/

/-- Conjugate the molecule-prescribed flow through the created target's
canonical line/physical-label equivalence. -/
def definition510Equation525PhysicalCreatedMoleculeSubsetFlowMap
    {d N ell s : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    {IsPrescribed : MoleculePrescriptionPredicate d target.1.data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics
      d target.1.data epsilon IsPrescribed)
    (time : ℝ≥0) :
    Definition51PartialConfiguration d
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
          target).particleSet →
      Definition51PartialConfiguration d
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
          target).particleSet :=
  fun z0 ↦
    (definition51SubsetConfigurationEquiv d
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
          target).particleSet).symm
      ((finiteLabelConfigurationEquiv
          (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
            target).lineToSubsetIndexEquiv)
        (flow.flowMap time
          ((finiteLabelConfigurationEquiv
              (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
                target).lineToSubsetIndexEquiv).symm
            (definition51SubsetConfigurationEquiv d
              (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
                target).particleSet z0))))

/-- Extend the created molecule's prescribed flow to the common full
configuration carrier.  The complement is frozen by Definition 5.1's
extension convention; the preceding full-subset theorem shows that this
complement is empty for every physical equation-(5.25) target. -/
def definition510Equation525PhysicalCreatedMoleculeFullFlowMap
    {d N ell s : ℕ} {epsilon : ℝ}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    {IsPrescribed : MoleculePrescriptionPredicate d target.1.data epsilon}
    (flow : CertifiedMoleculePrescribedDynamics
      d target.1.data epsilon IsPrescribed)
    (time : ℝ≥0) :
    Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  fun z0 ↦
    definition51MergeConfiguration
      (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
        target).particleSet
      (definition510Equation525PhysicalCreatedMoleculeSubsetFlowMap
        target flow time
        (definition51RestrictConfiguration
          (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
            target).particleSet z0))
      (definition51RestrictComplementConfiguration
        (definition510Equation525PhysicalCreatedTargetExactAmbientRealization
          target).particleSet z0)

/-! ## Boundary-certified equation-(5.25) blocks -/

/-- The non-ambient part of the exact equation-(5.10) carrier boundary for a
physical created target.  The ambient realization is omitted from the input
because physical labels construct it canonically above. -/
structure Definition510Equation525PhysicalCreatedCarrierBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) where
  clusters : Definition57ExactClusterReconstructionFamily N ell
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
  joinedPair :
    (pair : Definition57ExactJoinedClusterEdgePair
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)) →
      Definition57ExactJoinedPairCarrierRealization
        (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
        clusters pair

/-- Add the canonical physical ambient realization to the supplied geometric
boundary data. -/
def Definition510Equation525PhysicalCreatedCarrierBoundary.toExactBoundary
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N}
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    Definition57ExactEquation510CarrierBoundary N ell
      (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target) where
  clusters := boundary.clusters
  ambient :=
    definition510Equation525PhysicalCreatedTargetExactAmbientRealization target
  joinedPair := boundary.joinedPair

@[simp]
theorem
    Definition510Equation525PhysicalCreatedCarrierBoundary.toExactBoundary_ambient
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    {target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N}
    (boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target) :
    boundary.toExactBoundary.ambient =
      definition510Equation525PhysicalCreatedTargetExactAmbientRealization
        target :=
  rfl

/-- Concrete semantic data for one created equation-(5.25) block.  Every
field is mathematical construction data: an equation-(5.10) carrier
boundary, an actual molecule prescription, its certified dynamics, and the
summability needed to form the real fiber-sum operator at `tau`. -/
structure Definition510Equation525PhysicalCreatedOperatorRealization
    {N ell s : ℕ} (d : ℕ) (epsilon : ℝ) (tau : ℝ≥0)
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) where
  boundary : Definition510Equation525PhysicalCreatedCarrierBoundary target
  IsPrescribed : MoleculePrescriptionPredicate d target.1.data epsilon
  flow : CertifiedMoleculePrescribedDynamics
    d target.1.data epsilon IsPrescribed
  flowSummable : Definition55FlowUniversallySummable
    (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
      target flow tau)

/-- The boundary-certified truncated indicator of the created molecule. -/
noncomputable def
    definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (realization : Definition510Equation525PhysicalCreatedOperatorRealization
      d epsilon tau target) :
    Definition57Function (Definition51FullConfiguration d N) :=
  definition57ExactTruncatedMoleculeIndicator truncated
    (definition510Equation525PhysicalCreatedTargetOneLayerMolecule target)
    realization.boundary.toExactBoundary

/-- The unsigned concrete created block
`S_{M_F}(tau) o multiplication(1_{M_F}^{Lambda,Gamma})`. -/
noncomputable def definition510Equation525PhysicalCreatedUnsignedOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (realization : Definition510Equation525PhysicalCreatedOperatorRealization
      d epsilon tau target) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57UnsignedAssociatedOperator
    (definition55FlowLinearOperator
      (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
        target realization.flow tau)
      realization.flowSummable)
    (definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
      truncated target realization)

/-- Pointwise form of the unsigned created block, exposing the exact
molecule-prescribed flow fiber sum and the equation-(5.10) multiplier. -/
@[simp]
theorem definition510Equation525PhysicalCreatedUnsignedOperator_apply
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (realization : Definition510Equation525PhysicalCreatedOperatorRealization
      d epsilon tau target)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (output : Definition51FullConfiguration d N) :
    definition510Equation525PhysicalCreatedUnsignedOperator
        truncated target realization f output =
      definition55FlowOperator
        (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
          target realization.flow tau)
        (fun z0 ↦
          definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
            truncated target realization z0 * f z0)
        (realization.flowSummable _) output :=
  rfl

/-- The signed created block, with the literal overlap-atom parity of `M_F`.
This is the Definition-5.11 form used in the last line of equation (5.25). -/
noncomputable def definition510Equation525PhysicalCreatedSignedOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (realization : Definition510Equation525PhysicalCreatedOperatorRealization
      d epsilon tau target) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition57SignedAssociatedOperator target.1
    (definition55FlowLinearOperator
      (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
        target realization.flow tau)
      realization.flowSummable)
    (definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
      truncated target realization)

/-! ## The printed forest sign and source/created compatibility -/

/-- A source creation trace inserts exactly one O-atom for every selected
forest edge. -/
theorem
    definition510Equation525PhysicalSourceTarget_overlapAtomNumber_eq_forestCard
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    (definition510Equation525PhysicalForget source).1.data.incidence.overlapAtomNumber =
      source.2.1.1.card := by
  rcases source with ⟨base, F, target⟩
  rcases target.2 with ⟨schedule, ⟨trace⟩⟩
  exact trace.target_overlapAtomNumber_eq_card

/-- The printed equation-(5.25) sign `(-1)^|F|` is exactly the signed
associated-operator parity of the created molecule. -/
theorem definition510Equation525PhysicalSourceTarget_overlapAtomSign_eq_forestSign
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    overlapAtomSign
        (definition510Equation525PhysicalForget source).1.data =
      (-1 : ℝ) ^ source.2.1.1.card := by
  rw [overlapAtomSign,
    definition510Equation525PhysicalSourceTarget_overlapAtomNumber_eq_forestCard]

/-- The raw source-side created-molecule core uses exactly the sign indexed
by the selected forest.  The full equation-(5.25) summand additionally
composes this core with the `AL(F)` multiplier constructed below. -/
noncomputable def definition510Equation525PhysicalCreatedCoreSourceOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  ((-1 : ℝ) ^ source.2.1.1.card) •
    definition510Equation525PhysicalCreatedUnsignedOperator truncated
      (definition510Equation525PhysicalForget source)
      (realizations (definition510Equation525PhysicalForget source))

/-- The corresponding raw created-target family uses the intrinsic
overlap-atom sign of the created molecule. -/
noncomputable def definition510Equation525PhysicalCreatedOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (target : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation525PhysicalCreatedSignedOperator truncated target
    (realizations target)

/-! ## Physical naturality of concrete realizations -/

/-- Physical molecule isomorphisms preserve the overlap-atom sign.  This is
proved from the induced equivalence of the exact O-atom carriers. -/
theorem definition510Equation525PhysicalCreatedTarget_overlapAtomSign_eq
    {N ell s : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N}
    (first second : Definition510Equation525PhysicalCreatedRepresentative
      N ell s parameters s_le_N)
    (equivalent : PhysicalLabeledMoleculeEquivalent first.1 second.1) :
    overlapAtomSign first.1.data = overlapAtomSign second.1.data := by
  rcases equivalent with ⟨iso⟩
  have overlapNumber_eq :
      first.1.data.incidence.overlapAtomNumber =
        second.1.data.incidence.overlapAtomNumber := by
    simp only [RawIncidence.overlapAtomNumber]
    rw [← first.1.data.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card,
      ← second.1.data.incidence.deletedClusterGraph_edge_card_eq_overlapAtoms_card]
    exact Fintype.card_congr iso.dataIso.incidenceIso.oAtomEquiv
  rw [overlapAtomSign, overlapAtomSign, overlapNumber_eq]

/-- Concrete physical naturality required of a family of created-target
realizations.  The two fields compare the actual ambient point maps and the
actual equation-(5.10) multipliers.  They do not assume equality of the
resulting operators. -/
structure Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target) : Prop where
  flowMap_eq : ∀ first second,
    PhysicalLabeledMoleculeEquivalent first.1 second.1 →
      definition510Equation525PhysicalCreatedMoleculeFullFlowMap
          first (realizations first).flow tau =
        definition510Equation525PhysicalCreatedMoleculeFullFlowMap
          second (realizations second).flow tau
  indicator_eq : ∀ first second,
    PhysicalLabeledMoleculeEquivalent first.1 second.1 →
      definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
          truncated first (realizations first) =
        definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
          truncated second (realizations second)

/-- Naturality of the concrete point maps and multipliers implies invariance
of the signed created-target operator family. -/
theorem definition510Equation525PhysicalCreatedOperator_invariant_of_natural
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (natural : Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
      truncated realizations) :
    Definition510Equation525PhysicalCreatedOperatorInvariant
      (definition510Equation525PhysicalCreatedOperator
        truncated realizations) := by
  intro first second equivalent
  have transport_eq :
      definition55FlowLinearOperator
          (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
            first (realizations first).flow tau)
          (realizations first).flowSummable =
        definition55FlowLinearOperator
          (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
            second (realizations second).flow tau)
          (realizations second).flowSummable :=
    definition55FlowLinearOperator_eq_of_flow_eq
      (natural.flowMap_eq first second equivalent)
      (realizations first).flowSummable
      (realizations second).flowSummable
  unfold definition510Equation525PhysicalCreatedOperator
  unfold definition510Equation525PhysicalCreatedSignedOperator
  unfold definition57SignedAssociatedOperator
  rw [definition510Equation525PhysicalCreatedTarget_overlapAtomSign_eq
      first second equivalent,
    transport_eq, natural.indicator_eq first second equivalent]

/-- Representative-level equation-(5.25) compatibility follows from the
proved creation-trace cardinality identity.  It is not an assumed equality
between two arbitrary operator families. -/
theorem definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target) :
    Definition510Equation525PhysicalRawOperatorCompatibility
      (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations)
      (definition510Equation525PhysicalCreatedOperator
        truncated realizations) := by
  intro source
  change
    ((-1 : ℝ) ^ source.2.1.1.card) •
        definition510Equation525PhysicalCreatedUnsignedOperator truncated
          (definition510Equation525PhysicalForget source)
          (realizations (definition510Equation525PhysicalForget source)) =
      overlapAtomSign
          (definition510Equation525PhysicalForget source).1.data •
        definition510Equation525PhysicalCreatedUnsignedOperator truncated
          (definition510Equation525PhysicalForget source)
          (realizations (definition510Equation525PhysicalForget source))
  exact congrArg
    (fun scalar : ℝ ↦ scalar •
      definition510Equation525PhysicalCreatedUnsignedOperator truncated
        (definition510Equation525PhysicalForget source)
        (realizations (definition510Equation525PhysicalForget source)))
    (definition510Equation525PhysicalSourceTarget_overlapAtomSign_eq_forestSign
      source).symm

/-! ## The complete equation-(5.25) source summand -/

/-- Concrete Definition-5.3 data for every possible-overlap factor of one
physical source presentation.  The component predicate and its finite exact
enumeration are part of the real equation-(5.27) interaction boundary; no
free edge-event function is accepted. -/
structure Definition510Equation525PhysicalSourceAllowedBoundary
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) where
  componentCount : ℕ
  IsComponent : Definition55ComponentRealizationPredicate N ell
  interaction : Definition510Equation527InteractionBoundary
    (k := componentCount) truncated IsComponent
      (definition510Equation525PhysicalUnderlyingBase source.1)

/-- The literal `AL(F)` product of totalized Definition-5.3 noninteraction
indicators for one physical equation-(5.25) source. -/
def definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (boundary : Definition510Equation525PhysicalSourceAllowedBoundary
      truncated source) :
    Definition57Function (Definition51FullConfiguration d N) :=
  boundary.interaction.allowedNoninteractionMultiplier
    parameters.Lambda two_le_Lambda source.2.1

/-- The complete physical summand printed in equation (5.25):

`(-1)^|F| (S_{M_F}(tau) o 1_{M_F}^{Lambda,Gamma})
  o multiplication(prod_{AL(F)} 1_noninteraction)`.

The lower bound on `Lambda` is exactly the hypothesis used by the rooted
Penrose definition of `AL(F)`. -/
noncomputable def definition510Equation525PhysicalFullSourceOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    Definition57LinearOperator (Definition51FullConfiguration d N) :=
  (definition510Equation525PhysicalCreatedCoreSourceOperator
      truncated createdRealizations source).comp
    (definition57MultiplicationOperator
      (definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
        truncated two_le_Lambda source (allowedBoundaries source)))

/-- Pointwise form of the complete equation-(5.25) summand.  Both the
created-molecule indicator and the residual `AL(F)` product act before the
molecule-prescribed flow. -/
@[simp]
theorem definition510Equation525PhysicalFullSourceOperator_apply
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N)
    (f : Definition57Function (Definition51FullConfiguration d N))
    (output : Definition51FullConfiguration d N) :
    definition510Equation525PhysicalFullSourceOperator truncated
        two_le_Lambda createdRealizations allowedBoundaries source f output =
      (-1 : ℝ) ^ source.2.1.1.card *
        definition55FlowOperator
          (definition510Equation525PhysicalCreatedMoleculeFullFlowMap
            (definition510Equation525PhysicalForget source)
            (createdRealizations
              (definition510Equation525PhysicalForget source)).flow tau)
          (fun z0 ↦
            definition510Equation525PhysicalCreatedTruncatedMoleculeIndicator
                truncated (definition510Equation525PhysicalForget source)
                (createdRealizations
                  (definition510Equation525PhysicalForget source)) z0 *
              (definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
                  truncated two_le_Lambda source (allowedBoundaries source) z0 *
                f z0))
          ((createdRealizations
            (definition510Equation525PhysicalForget source)).flowSummable _) output :=
  rfl

/-- Structural naturality data for complete equation-(5.25) summands.  The
created core is compared through its actual point map and indicator, while
the residual condition compares the concrete finite `AL(F)` multipliers.
No equality of full operators is stored. -/
structure Definition510Equation525PhysicalFullSourceDataNatural
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source) : Prop where
  createdNatural :
    Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
      truncated createdRealizations
  allowedMultiplier_eq : ∀ first second,
    Definition510Equation525PhysicalExtensionalSourceEquivalent first second →
      definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
          truncated two_le_Lambda first (allowedBoundaries first) =
        definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
          truncated two_le_Lambda second (allowedBoundaries second)

/-- Structural naturality implies paper-facing extensional invariance of the
complete equation-(5.25) source operator. -/
theorem
    definition510Equation525PhysicalFullSourceOperator_extensionalInvariant
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries) :
    Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
      (definition510Equation525PhysicalFullSourceOperator truncated
        two_le_Lambda createdRealizations allowedBoundaries) := by
  intro first second equivalent
  have createdInvariant :=
    definition510Equation525PhysicalCreatedOperator_invariant_of_natural
      truncated createdRealizations natural.createdNatural
  have core_eq :
      definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated createdRealizations first =
        definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated createdRealizations second := by
    calc
      definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated createdRealizations first =
          definition510Equation525PhysicalCreatedOperator
            truncated createdRealizations
              (definition510Equation525PhysicalForget first) :=
        definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
          truncated createdRealizations first
      _ = definition510Equation525PhysicalCreatedOperator
            truncated createdRealizations
              (definition510Equation525PhysicalForget second) :=
        createdInvariant _ _
          (definition510Equation525PhysicalExtensionalSourceEquivalent_forget
            equivalent)
      _ = definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated createdRealizations second :=
        (definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
          truncated createdRealizations second).symm
  have allowed_eq := natural.allowedMultiplier_eq first second equivalent
  change
    (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated createdRealizations first).comp
        (definition57MultiplicationOperator
          (definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
            truncated two_le_Lambda first (allowedBoundaries first))) =
      (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated createdRealizations second).comp
        (definition57MultiplicationOperator
          (definition510Equation525PhysicalSourceAllowedNoninteractionMultiplier
            truncated two_le_Lambda second (allowedBoundaries second)))
  rw [core_eq, allowed_eq]

/-- Descend the complete physical equation-(5.25) summand to the
paper-facing structural source quotient. -/
noncomputable def
    definition510Equation525PhysicalFullExtensionalSourceClassOperator
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries) :
    Definition510Equation525PhysicalExtensionalSourceClass
        N ell s parameters s_le_N →
      Definition57LinearOperator (Definition51FullConfiguration d N) :=
  definition510Equation525PhysicalExtensionalSourceClassOperator
    (definition510Equation525PhysicalFullSourceOperator truncated
      two_le_Lambda createdRealizations allowedBoundaries)
    (definition510Equation525PhysicalFullSourceOperator_extensionalInvariant
      truncated two_le_Lambda createdRealizations allowedBoundaries natural)

@[simp]
theorem
    definition510Equation525PhysicalFullExtensionalSourceClassOperator_mk
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (two_le_Lambda : 2 ≤ parameters.Lambda)
    (createdRealizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (allowedBoundaries :
      (source : Definition510Equation525PhysicalSourceRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalSourceAllowedBoundary
          truncated source)
    (natural : Definition510Equation525PhysicalFullSourceDataNatural
      truncated two_le_Lambda createdRealizations allowedBoundaries)
    (source : Definition510Equation525PhysicalSourceRepresentative
      N ell s parameters s_le_N) :
    definition510Equation525PhysicalFullExtensionalSourceClassOperator
        truncated two_le_Lambda createdRealizations allowedBoundaries natural
        (definition510Equation525PhysicalExtensionalSourceClass source) =
      definition510Equation525PhysicalFullSourceOperator truncated
        two_le_Lambda createdRealizations allowedBoundaries source :=
  rfl

/-! ## Coherence inherited from created-target naturality -/

/-- Strict source invariance follows from created-target invariance and the
proved representative-level equation-(5.25) compatibility. -/
theorem
    definition510Equation525PhysicalCreatedCoreSourceOperator_invariant_of_createdInvariant
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (createdInvariant : Definition510Equation525PhysicalCreatedOperatorInvariant
      (definition510Equation525PhysicalCreatedOperator
        truncated realizations)) :
    Definition510Equation525PhysicalSourceOperatorInvariant
      (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations) := by
  intro first second equivalent
  calc
    definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations first =
        definition510Equation525PhysicalCreatedOperator truncated realizations
          (definition510Equation525PhysicalForget first) :=
      definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
        truncated realizations first
    _ = definition510Equation525PhysicalCreatedOperator truncated realizations
          (definition510Equation525PhysicalForget second) :=
      createdInvariant _ _
        (definition510Equation525PhysicalSourceEquivalent_forget equivalent)
    _ = definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated realizations
          second :=
      (definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
        truncated realizations second).symm

/-- Paper-facing extensional source invariance follows from the same created
naturality, without transporting hidden creation-witness spaces. -/
theorem
    definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_invariant_of_createdInvariant
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (createdInvariant : Definition510Equation525PhysicalCreatedOperatorInvariant
      (definition510Equation525PhysicalCreatedOperator
        truncated realizations)) :
    Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
      (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations) := by
  intro first second equivalent
  calc
    definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations first =
        definition510Equation525PhysicalCreatedOperator truncated realizations
          (definition510Equation525PhysicalForget first) :=
      definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
        truncated realizations first
    _ = definition510Equation525PhysicalCreatedOperator truncated realizations
          (definition510Equation525PhysicalForget second) :=
      createdInvariant _ _
        (definition510Equation525PhysicalExtensionalSourceEquivalent_forget
          equivalent)
    _ = definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated realizations
          second :=
      (definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
        truncated realizations second).symm

/-- Concrete physical naturality implies strict source invariance. -/
theorem
    definition510Equation525PhysicalCreatedCoreSourceOperator_invariant_of_natural
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (natural : Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
      truncated realizations) :
    Definition510Equation525PhysicalSourceOperatorInvariant
      (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations) :=
  definition510Equation525PhysicalCreatedCoreSourceOperator_invariant_of_createdInvariant
    truncated realizations
    (definition510Equation525PhysicalCreatedOperator_invariant_of_natural
      truncated realizations natural)

/-- Concrete physical naturality also implies paper-facing extensional
source invariance. -/
theorem
    definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_invariant_of_natural
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (natural : Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
      truncated realizations) :
    Definition510Equation525PhysicalExtensionalSourceOperatorInvariant
      (definition510Equation525PhysicalCreatedCoreSourceOperator
        truncated realizations) :=
  definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_invariant_of_createdInvariant
    truncated realizations
    (definition510Equation525PhysicalCreatedOperator_invariant_of_natural
      truncated realizations natural)

/-- The created-molecule core operators descend compatibly to the
paper-facing equation-(5.25) source quotient as soon as the supplied created
realizations are natural under physical molecule isomorphisms.  This theorem
does not include the residual `AL(F)` multiplier. -/
theorem
    definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_classCompatible_of_createdInvariant
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (createdInvariant : Definition510Equation525PhysicalCreatedOperatorInvariant
      (definition510Equation525PhysicalCreatedOperator
        truncated realizations)) :
    Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
      (definition510Equation525PhysicalExtensionalSourceClassOperator
        (definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated realizations)
        (definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_invariant_of_createdInvariant
          truncated realizations createdInvariant))
      (definition510Equation525PhysicalCreatedClassOperator
        (definition510Equation525PhysicalCreatedOperator truncated realizations)
        createdInvariant) :=
  definition510Equation525PhysicalExtensionalClassOperator_compatible
    (definition510Equation525PhysicalCreatedCoreSourceOperator
      truncated realizations)
    (definition510Equation525PhysicalCreatedOperator truncated realizations)
    (definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_invariant_of_createdInvariant
      truncated realizations createdInvariant)
    createdInvariant
    (definition510Equation525PhysicalCreatedCoreSourceOperator_rawCompatible
      truncated realizations)

/-- Point-map and indicator naturality are sufficient for the
created-molecule core operators to descend compatibly to the paper-facing
equation-(5.25) source quotient.  This is the core class-level interface for
the equation-(5.26) forward reindexing; transporting the complete summand
still requires reconstruction/naturality of its `AL(F)` multiplier. -/
theorem
    definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_classCompatible_of_natural
    {d N ell s : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau parameters.Lambda parameters.Gamma rule)
    (realizations :
      (target : Definition510Equation525PhysicalCreatedRepresentative
        N ell s parameters s_le_N) →
        Definition510Equation525PhysicalCreatedOperatorRealization
          d epsilon tau target)
    (natural : Definition510Equation525PhysicalCreatedOperatorRealizationsNatural
      truncated realizations) :
    Definition510Equation525PhysicalExtensionalClassOperatorCompatibility
      (definition510Equation525PhysicalExtensionalSourceClassOperator
        (definition510Equation525PhysicalCreatedCoreSourceOperator
          truncated realizations)
        (definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_invariant_of_natural
          truncated realizations natural))
      (definition510Equation525PhysicalCreatedClassOperator
        (definition510Equation525PhysicalCreatedOperator truncated realizations)
        (definition510Equation525PhysicalCreatedOperator_invariant_of_natural
          truncated realizations natural)) :=
  definition510Equation525PhysicalCreatedCoreExtensionalSourceOperator_classCompatible_of_createdInvariant
    truncated realizations
    (definition510Equation525PhysicalCreatedOperator_invariant_of_natural
      truncated realizations natural)

end

end Boltzmann.HardSphere
