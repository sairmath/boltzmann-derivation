module

public import Boltzmann.HardSphere.Section5ActualInteractionAmbientChart
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight

/-!
# Original canonical BODY and timed O contacts across ambient sizes

The same molecule and complete deletion reconstruct the same component
data and raw edges in both ambient carriers. Only physical label bounds
change. Existing actual cross-carrier producers supply one source-input
conull set before every matching target configuration.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section
local instance canonicalAmbientComplementFintype {N : ℕ} (lambda : Definition51ParticleSubset N) :
    Fintype (Definition51ComplementLabel lambda) := Subtype.fintype _

private theorem restriction_preserving {d N : ℕ} (lambda : Definition51ParticleSubset N) :
    MeasureTheory.QuasiMeasurePreserving (definition51RestrictConfiguration (d := d) lambda) volume volume := by
  haveI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := Measure.pi.sigmaFinite _
  have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv d lambda).quasiMeasurePreserving
  simpa only [Function.comp_def, definition51SplitConfigurationMeasurableEquiv_apply,
    definition51SplitConfiguration, Equiv.coe_fn_mk] using MeasureTheory.QuasiMeasurePreserving.fst split

variable {d K N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (firstBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 K)
  (secondBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels M deleted firstBounds
  (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))
local notation "secondBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels M deleted secondBounds
  (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))

/-- The original full BODY product agrees across ambient particle counts
before every target input with the same original molecule phases. -/
theorem ae_canonicalAmbient_body_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput ⟨M.molecule.labels line, secondBounds line⟩ =
        firstInput ⟨M.molecule.labels line, firstBounds line⟩) → ∀ tau : ℝ≥0,
      clusterSupportIndicator M firstBoundary hd positive Lambda Gamma tau firstInput =
        clusterSupportIndicator M secondBoundary hd positive Lambda Gamma tau secondInput := by
  have comparisons := ae_all_iff.mpr (fun cluster : Definition57ExactCluster M.molecule =>
    (restriction_preserving (d := d) ((firstBoundary).clusters.molecule cluster).particleSet).ae
      (ae_moleculeDataIso_event_allInputs hd positive Lambda Gamma
        (first := (firstBoundary).clusters.molecule cluster)
        (second := (secondBoundary).clusters.molecule cluster) (MoleculeDataIso.refl _)))
  filter_upwards [comparisons] with firstInput compare
  intro secondInput phases tau
  unfold clusterSupportIndicator
  apply Finset.prod_congr rfl
  intro cluster _
  have same := compare cluster firstInput secondInput rfl
    (fun line => phases (definition57ExactClusterSourceLine M deleted cluster line)) tau
  rw [propext same]

/-- Each original joined edge pair preserves its actual interaction and
specified original O clock across ambient sizes, on one source-input set. -/
theorem ae_canonicalAmbient_timedPair_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput ⟨M.molecule.labels line, secondBounds line⟩ =
        firstInput ⟨M.molecule.labels line, firstBounds line⟩) →
      ∀ (pair : Definition57ExactJoinedClusterEdgePair M) (tau time : ℝ≥0),
      (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M firstBoundary pair) firstInput,
        EdgeInteraction context ((firstBoundary).joinedPair pair).firstEdge ((firstBoundary).joinedPair pair).secondEdge ∧
          EdgePrecollisionAt context ((firstBoundary).joinedPair pair).firstEdge
            ((firstBoundary).joinedPair pair).secondEdge time) ↔
      (∃ context : EdgeContext hd positive Lambda Gamma tau (joinedPairMolecules M secondBoundary pair) secondInput,
        EdgeInteraction context ((secondBoundary).joinedPair pair).firstEdge ((secondBoundary).joinedPair pair).secondEdge ∧
          EdgePrecollisionAt context ((secondBoundary).joinedPair pair).firstEdge
            ((secondBoundary).joinedPair pair).secondEdge time) := by
  have comparisons := ae_all_iff.mpr (fun pair : Definition57ExactJoinedClusterEdgePair M =>
    ae_pairDataIso_timedInteraction_allInputs hd positive Lambda Gamma
      (source := joinedPairMolecules M firstBoundary pair) (target := joinedPairMolecules M secondBoundary pair)
      (MoleculeDataIso.refl _) (MoleculeDataIso.refl _))
  filter_upwards [comparisons] with firstInput compare
  intro secondInput phases pair tau time
  exact compare pair secondInput
    (fun line => phases (definition57ExactClusterSourceLine M deleted ((firstBoundary).joinedPair pair).first.1 line))
    (fun line => phases (definition57ExactClusterSourceLine M deleted ((firstBoundary).joinedPair pair).second.1 line))
    tau ((firstBoundary).joinedPair pair).firstEdge ((firstBoundary).joinedPair pair).secondEdge time

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
