module

public import Boltzmann.HardSphere.Section5CanonicalAmbientEvents
public import Boltzmann.HardSphere.Section5CanonicalOwnedInteractions

/-!
# Every original potential interaction across ambient sizes

The comparison includes arbitrary canonical owned edges, not only the
selected O pairs. It therefore applies to the complete intrinsic retained
AL-prime set without dropping absent or off-support factors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d K N ell : ℕ} (M : Definition57OneLayerMolecule ell)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (firstBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 K)
  (secondBounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels M deleted firstBounds
  (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))
local notation "secondBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels M deleted secondBounds
  (LineLabeling.injective (LabeledMolecule.labels (Definition57OneLayerMolecule.molecule M)))

private theorem canonical_disjoint
    (left right : Definition57ExactCluster M.molecule)
    (disjoint : Disjoint ((firstBoundary).clusters.molecule left).particleSet
      ((firstBoundary).clusters.molecule right).particleSet) :
    Disjoint ((secondBoundary).clusters.molecule left).particleSet
      ((secondBoundary).clusters.molecule right).particleSet := by
  apply Finset.disjoint_left.mpr
  intro label leftMember rightMember
  obtain ⟨leftLine, leftNaming⟩ := ((secondBoundary).clusters.molecule left).lineLabelEquiv.surjective ⟨label, leftMember⟩
  obtain ⟨rightLine, rightNaming⟩ := ((secondBoundary).clusters.molecule right).lineLabelEquiv.surjective ⟨label, rightMember⟩
  have same : ((firstBoundary).clusters.molecule left).particleLabel leftLine =
      ((firstBoundary).clusters.molecule right).particleLabel rightLine :=
    Subtype.ext ((congrArg (fun value => value.1.1) leftNaming).trans
      (congrArg (fun value => value.1.1) rightNaming).symm)
  apply Finset.disjoint_left.mp disjoint (((firstBoundary).clusters.molecule left).particleLabel_mem leftLine)
  rw [same]
  exact ((firstBoundary).clusters.molecule right).particleLabel_mem rightLine

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

/-- Every original owned-edge interaction agrees across ambient particle
counts, including its complete neutral off-component extension. -/
theorem ae_canonicalAmbient_ownedInteraction_allInputs :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput ⟨M.molecule.labels line, secondBounds line⟩ =
        firstInput ⟨M.molecule.labels line, firstBounds line⟩) →
      ∀ (left right : Definition57ExactClusterEdge M) (tau : ℝ≥0),
      edgeBundleInteraction hd positive Lambda Gamma tau firstInput
          (canonicalOwnedEdgeBundle M firstBoundary left) (canonicalOwnedEdgeBundle M firstBoundary right) ↔
        edgeBundleInteraction hd positive Lambda Gamma tau secondInput
          (canonicalOwnedEdgeBundle M secondBoundary left) (canonicalOwnedEdgeBundle M secondBoundary right) := by
  have comparisons := ae_all_iff.mpr (fun left : Definition57ExactCluster M.molecule =>
    ae_all_iff.mpr (fun right : Definition57ExactCluster M.molecule =>
      ae_all_iff.mpr (fun disjoint : Disjoint ((firstBoundary).clusters.molecule left).particleSet
          ((firstBoundary).clusters.molecule right).particleSet =>
        ae_pairDataIso_interaction_allInputs hd positive Lambda Gamma
          (source := ⟨(firstBoundary).clusters.molecule left, (firstBoundary).clusters.molecule right, disjoint⟩)
          (target := ⟨(secondBoundary).clusters.molecule left, (secondBoundary).clusters.molecule right,
            canonical_disjoint M deleted firstBounds secondBounds left right disjoint⟩)
          (MoleculeDataIso.refl _) (MoleculeDataIso.refl _))))
  filter_upwards [comparisons] with firstInput compare
  intro secondInput phases left right tau
  by_cases disjoint : Disjoint ((firstBoundary).clusters.molecule left.1).particleSet
      ((firstBoundary).clusters.molecule right.1).particleSet
  · have events := compare left.1 right.1 disjoint secondInput
      (fun line => phases (definition57ExactClusterSourceLine M deleted left.1 line))
      (fun line => phases (definition57ExactClusterSourceLine M deleted right.1 line))
      tau (canonicalOwnedRawEdge M firstBoundary left) (canonicalOwnedRawEdge M firstBoundary right)
    constructor
    · rintro ⟨_, active⟩
      exact ⟨canonical_disjoint M deleted firstBounds secondBounds left.1 right.1 disjoint, events.mp active⟩
    · rintro ⟨_, active⟩
      exact ⟨disjoint, events.mpr active⟩
  · constructor
    · rintro ⟨impossible, _⟩
      exact (disjoint impossible).elim
    · rintro ⟨impossible, _⟩
      exact (disjoint (canonical_disjoint M deleted secondBounds firstBounds left.1 right.1 impossible)).elim

/-- The entire noninteraction product on any fixed intrinsic allowed set
agrees across ambient sizes on one source set before all target inputs. -/
theorem ae_canonicalAmbient_allowedProduct_allInputs
    (allowed : Finset (Definition57ExactClusterEdge M × Definition57ExactClusterEdge M)) :
    ∀ᵐ firstInput : Definition51FullConfiguration d K ∂volume,
      ∀ secondInput : Definition51FullConfiguration d N,
      (∀ line, secondInput ⟨M.molecule.labels line, secondBounds line⟩ =
        firstInput ⟨M.molecule.labels line, firstBounds line⟩) → ∀ tau : ℝ≥0,
      (∏ pair ∈ allowed, (1 - definition57PropositionIndicator
        (edgeBundleInteraction hd positive Lambda Gamma tau firstInput
          (canonicalOwnedEdgeBundle M firstBoundary pair.1) (canonicalOwnedEdgeBundle M firstBoundary pair.2)))) =
      (∏ pair ∈ allowed, (1 - definition57PropositionIndicator
        (edgeBundleInteraction hd positive Lambda Gamma tau secondInput
          (canonicalOwnedEdgeBundle M secondBoundary pair.1) (canonicalOwnedEdgeBundle M secondBoundary pair.2)))) := by
  filter_upwards [ae_canonicalAmbient_ownedInteraction_allInputs M deleted firstBounds secondBounds
    hd positive Lambda Gamma] with firstInput compare
  intro secondInput phases tau
  apply Finset.prod_congr rfl
  intro pair _
  rw [propext (compare secondInput phases pair.1 pair.2 tau)]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
