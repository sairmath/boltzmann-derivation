module

public import Boltzmann.HardSphere.Section5CanonicalUpdateRelabel
public import Boltzmann.HardSphere.Section5TopologicalInteractionRelabel
public import Boltzmann.HardSphere.Section5CanonicalPhysicalPaperWeight

/-!
# Relabeling the molecule's own reconstructed paper factors

The same genuine complete deletion reconstructs the same cluster data and
represented edges. Existing physical presentation transport compares its
labels with the original ambient permutation. All original contact times
are retained, on arbitrary particle subsets.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} (M : Definition57OneLayerMolecule ell) (sigma : Equiv.Perm ℕ)
  (admissible : Definition537AmbientNormalizationPermutation N s sigma)
  (deleted : AllODeletedCMolecule M.molecule.data)
  (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)

/-- Reconstruct the original complete deletion after changing ambient labels. -/
def canonicalRelabeledBoundary : Definition57ExactEquation510CarrierBoundary N ell
    (canonicalRelabeledOneLayer M sigma) :=
  definition57ExactCanonicalCarrierBoundary_of_labels (canonicalRelabeledOneLayer M sigma) deleted
    (canonicalRelabeled_labelBounds M sigma admissible bounds) (canonicalRelabeledOneLayer M sigma).molecule.labels.injective

local notation "renamed" => canonicalRelabeledOneLayer M sigma
local notation "firstBoundary" => definition57ExactCanonicalCarrierBoundary_of_labels
  M deleted bounds M.molecule.labels.injective
local notation "secondBoundary" => canonicalRelabeledBoundary M sigma admissible deleted bounds

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

/-- Actual BODY support of the complete reconstructed cluster family
commutes with the admissible label permutation on one input conull set. -/
theorem ae_canonicalRelabeled_clusterSupport_eq :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume, ∀ tau : ℝ≥0,
      clusterSupportIndicator M firstBoundary hd positive Lambda Gamma tau
          (fun label => initial (admissible.toParticleLabelPerm label)) =
        clusterSupportIndicator renamed secondBoundary hd positive Lambda Gamma tau initial := by
  filter_upwards [ae_actualTopologicalMoleculeEvent_relabel hd positive Lambda Gamma]
    with initial events
  intro tau
  unfold clusterSupportIndicator
  apply Finset.prod_congr rfl
  intro cluster _
  have compared := actualTopologicalMoleculeEvent_physicalIso_iff hd positive Lambda Gamma tau
    (first := definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
      ((firstBoundary).clusters.molecule cluster))
    (second := (secondBoundary).clusters.molecule cluster)
    (MoleculeDataIso.refl _) (fun _ => rfl) initial
  have event := (events admissible.toParticleLabelPerm ell
    ((firstBoundary).clusters.molecule cluster) tau).symm.trans compared
  exact congrArg (fun proposition : Prop => if proposition then (1 : ℝ) else 0) (propext event)

/-- Genuine timed joined-pair events on the molecule's own canonical
boundary commute with relabeling before every window, pair and query time. -/
theorem ae_canonicalRelabeled_joinedPairTimedEvent_iff :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (tau : ℝ≥0) (pair : Definition57ExactJoinedClusterEdgePair M) (time : ℝ≥0),
      (∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules M firstBoundary pair)
          (fun label => initial (admissible.toParticleLabelPerm label)),
        EdgeInteraction context ((firstBoundary).joinedPair pair).firstEdge ((firstBoundary).joinedPair pair).secondEdge ∧
          EdgePrecollisionAt context ((firstBoundary).joinedPair pair).firstEdge
            ((firstBoundary).joinedPair pair).secondEdge time) ↔
      (∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules renamed secondBoundary pair) initial,
        EdgeInteraction context ((secondBoundary).joinedPair pair).firstEdge ((secondBoundary).joinedPair pair).secondEdge ∧
          EdgePrecollisionAt context ((secondBoundary).joinedPair pair).firstEdge
            ((secondBoundary).joinedPair pair).secondEdge time) := by
  filter_upwards [ae_exists_interaction_contact_relabel hd positive Lambda Gamma] with initial events
  intro tau pair time
  have renamedEvent := events admissible.toParticleLabelPerm ell
    (joinedPairMolecules M firstBoundary pair) tau
    ((firstBoundary).joinedPair pair).firstEdge ((firstBoundary).joinedPair pair).secondEdge time
  have compared := exists_interaction_contact_iso
    (hd := hd) (positive := positive) (Lambda := Lambda) (Gamma := Gamma) (tau := tau) (initial := initial)
    (source := definition53RelabelDisjointMoleculePair admissible.toParticleLabelPerm
      (joinedPairMolecules M firstBoundary pair))
    (target := joinedPairMolecules renamed secondBoundary pair)
    (MoleculeDataIso.refl _) (fun _ => rfl) (MoleculeDataIso.refl _) (fun _ => rfl)
    ((firstBoundary).joinedPair pair).firstEdge ((firstBoundary).joinedPair pair).secondEdge time
  exact renamedEvent.trans compared

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
