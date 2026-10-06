module

public import Boltzmann.HardSphere.Section5TracePaperEdgeReadback
public import Boltzmann.HardSphere.Section5ActualAEJoinedPairPresentation

/-!
# Actual timed interactions at the creation-trace paper boundary

Canonical reconstruction uses exactly the original component restrictions.
The edge readers below retain both complete edge pieces while identifying
their molecule and original edge together.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction
open scoped NNReal
noncomputable section

/-- A complete component molecule together with one of its actual raw edges. -/
abbrev MoleculeEdge (N ell : ℕ) :=
  Σ molecule : Definition53OneLayerCMolecule N ell, molecule.data.incidence.Edge

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)

private theorem canonicalEdgeBundle_congr
    {first second : base.1.data.incidence.MoleculeComponent} (same : first = second)
    (firstEdge : ComponentRestrictionEdge base.1.data {first})
    (secondEdge : ComponentRestrictionEdge base.1.data {second}) (edges : firstEdge.1 = secondEdge.1) :
    (⟨definition55CanonicalComponentMolecule base first,
      componentRestrictionEdgeNaming base.1.data {first} firstEdge⟩ : MoleculeEdge N ell) =
    ⟨definition55CanonicalComponentMolecule base second,
      componentRestrictionEdgeNaming base.1.data {second} secondEdge⟩ := by
  subst second
  have equal : firstEdge = secondEdge := Subtype.ext edges
  subst secondEdge
  rfl

private theorem canonicalComponent_edgeBundle
    (component : base.1.data.incidence.MoleculeComponent)
    (edge : ComponentRestrictionEdge base.1.data {component}) :
    (⟨definition55CanonicalComponentMolecule base component,
      componentRestrictionEdgeNaming base.1.data {component} edge⟩ : MoleculeEdge N ell) =
      ⟨componentMolecule base edge.1, componentEdge base edge.1⟩ := by
  have owner : base.1.data.incidence.moleculeComponentOfEdge edge.1 = component := by
    have member := edge.2
    rw [base.1.data.mem_edgesInMoleculeComponents_iff] at member
    exact Finset.mem_singleton.mp member
  dsimp only [componentMolecule, definition510Equation527ComponentMoleculeOfEdge,
    componentEdge, definition510Equation527ComponentIndexOfEdge,
    definition55Canonical_componentRestriction, definition55CanonicalIndexedComponentFamily,
    canonicalComponentRestrictionRealization]
  refine canonicalEdgeBundle_congr base (first := component)
    (second := (definition55AmbientComponentEnumeration base)
      ((definition55AmbientComponentEnumeration base).symm
        (base.1.data.incidence.moleculeComponentOfEdge edge.1))) ?_ edge _ ?_
  · exact owner.symm.trans ((definition55AmbientComponentEnumeration base).apply_symm_apply _).symm
  · rfl

variable (M : Definition57OneLayerMolecule ell)
  {G : Finset (Definition510PossibleOverlap base)} {schedule : Definition510OverlapSchedule base G}
  (trace : Definition510CreationTrace base G schedule M.molecule)

private theorem reconstruction_edgeBundle
    (cluster : Definition57ExactCluster M.molecule)
    (edge : ((definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster).data.incidence.Edge) :
    (⟨(definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster, edge⟩ : MoleculeEdge N ell) =
      ⟨componentMolecule base (definition57ExactClusterTargetEdgeEquiv M trace.allODeletedCMolecule cluster edge).1,
        componentEdge base (definition57ExactClusterTargetEdgeEquiv M trace.allODeletedCMolecule cluster edge).1⟩ := by
  let component := definition57ExactClusterTargetComponent M trace.allODeletedCMolecule cluster
  let original := (componentRestrictionEdgeNaming base.1.data {component}).symm edge
  have moleculeEq := definition510CreationTrace_reconstructionMolecule_eq M trace cluster
  have edgeEq : (⟨(definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster, edge⟩ :
      MoleculeEdge N ell) = ⟨definition55CanonicalComponentMolecule base component, edge⟩ := by
    apply Sigma.ext moleculeEq
    rfl
  rw [edgeEq]
  have reader := canonicalComponent_edgeBundle base component original
  dsimp only [original] at reader
  erw [Equiv.apply_symm_apply] at reader
  exact reader

/-- The existing exact molecule-and-edge reader for any reconstructed owned segment. -/
theorem reconstruction_edgeBundle_deleted
    (cluster : Definition57ExactCluster M.molecule)
    (edge : ((definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster).data.incidence.Edge) :
    (⟨(definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster, edge⟩ : MoleculeEdge N ell) =
      ⟨componentMolecule base (creationTrace_clusterEdgeBase base M trace
          ⟨cluster, ((definition510CreationTrace_carrierBoundary M trace).clusters.realizes cluster).deletedEdgeEquiv
            (((definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)⟩),
        componentEdge base (creationTrace_clusterEdgeBase base M trace
          ⟨cluster, ((definition510CreationTrace_carrierBoundary M trace).clusters.realizes cluster).deletedEdgeEquiv
            (((definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)⟩)⟩ := by
  have reader := reconstruction_edgeBundle base M trace cluster edge
  have source := congrArg Subtype.val
    (((definition510CreationTrace_carrierBoundary M trace).clusters.realizes cluster).targetEdgeEquiv_source edge)
  change (definition57ExactClusterTargetEdgeEquiv M trace.allODeletedCMolecule cluster edge).1 =
    creationTrace_clusterEdgeBase base M trace
      ⟨cluster, ((definition510CreationTrace_carrierBoundary M trace).clusters.realizes cluster).deletedEdgeEquiv
        (((definition510CreationTrace_carrierBoundary M trace).clusters.molecule cluster).data.incidence.maximalOvSegmentOf edge)⟩ at source
  rw [source] at reader
  exact reader

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0) (initial : Definition51FullConfiguration d N)

private def EdgeBundleTimedInteraction (first second : MoleculeEdge N ell) (time : ℝ≥0) : Prop :=
  ∃ disjoint : Disjoint first.1.particleSet second.1.particleSet,
    ∃ context : EdgeContext hd positive Lambda Gamma tau ⟨first.1, second.1, disjoint⟩ initial,
      EdgeInteraction context first.2 second.2 ∧ EdgePrecollisionAt context first.2 second.2 time

private theorem edgeBundleTimedInteraction_swap (first second : MoleculeEdge N ell) (time : ℝ≥0) :
    EdgeBundleTimedInteraction hd positive Lambda Gamma tau initial first second time ↔
      EdgeBundleTimedInteraction hd positive Lambda Gamma tau initial second first time := by
  constructor
  · rintro ⟨disjoint, active⟩
    exact ⟨disjoint.symm, (exists_interaction_contact_swap hd positive Lambda Gamma tau initial
      ⟨first.1, second.1, disjoint⟩ first.2 second.2 time).mp active⟩
  · rintro ⟨disjoint, active⟩
    exact ⟨disjoint.symm, (exists_interaction_contact_swap hd positive Lambda Gamma tau initial
      ⟨second.1, first.1, disjoint⟩ second.2 first.2 time).mp active⟩

/-- The actual paper pair interaction with a specified time is exactly the
original trace-tagged interaction with THAT time. Complete edge identities
are retained and either orientation of the paper pair is accepted. -/
theorem creationTrace_joinedPairTimedEvent_iff
    (indexing : Definition57ExactPaperOAtomIndexing M) (atom : Definition57LayerOAtom M) (time : ℝ≥0) :
    let boundary := definition510CreationTrace_carrierBoundary M trace
    let pair := boundary.joinedPair (indexing.joinedPair atom)
    let overlap := (trace.canonicalTargetOAtomEquivSet atom.1).1
    (∃ context : EdgeContext hd positive Lambda Gamma tau
        (joinedPairMolecules M boundary (indexing.joinedPair atom)) initial,
      EdgeInteraction context pair.firstEdge pair.secondEdge ∧
        EdgePrecollisionAt context pair.firstEdge pair.secondEdge time) ↔
    (∃ context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial,
      EdgeInteraction context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) ∧
        EdgePrecollisionAt context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) time) := by
  dsimp only
  let boundary := definition510CreationTrace_carrierBoundary M trace
  let pair := boundary.joinedPair (indexing.joinedPair atom)
  let overlap := (trace.canonicalTargetOAtomEquivSet atom.1).1
  have left := reconstruction_edgeBundle_deleted base M trace pair.first.1 pair.firstEdge
  have right := reconstruction_edgeBundle_deleted base M trace pair.second.1 pair.secondEdge
  rw [pair.firstEdge_eq] at left
  rw [pair.secondEdge_eq] at right
  have paper :
      (∃ context : EdgeContext hd positive Lambda Gamma tau
          (joinedPairMolecules M boundary (indexing.joinedPair atom)) initial,
        EdgeInteraction context pair.firstEdge pair.secondEdge ∧
          EdgePrecollisionAt context pair.firstEdge pair.secondEdge time) ↔
      EdgeBundleTimedInteraction hd positive Lambda Gamma tau initial
        ⟨boundary.clusters.molecule pair.first.1, pair.firstEdge⟩
        ⟨boundary.clusters.molecule pair.second.1, pair.secondEdge⟩ time := by
    exact ⟨fun active => ⟨(joinedPairMolecules M boundary (indexing.joinedPair atom)).particleSets_disjoint, active⟩,
      fun ⟨_, active⟩ => active⟩
  have original : EdgeBundleTimedInteraction hd positive Lambda Gamma tau initial
        ⟨componentMolecule base overlap.firstEdge, componentEdge base overlap.firstEdge⟩
        ⟨componentMolecule base overlap.secondEdge, componentEdge base overlap.secondEdge⟩ time ↔
      (∃ context : EdgeContext hd positive Lambda Gamma tau (possibleOverlapMolecules base overlap) initial,
        EdgeInteraction context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) ∧
          EdgePrecollisionAt context (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) time) := by
    exact ⟨fun ⟨_, active⟩ => active,
      fun active => ⟨(possibleOverlapMolecules base overlap).particleSets_disjoint, active⟩⟩
  apply paper.trans
  rw [left, right]
  rcases Sym2.eq_iff.mp (creationTrace_joinedPair_originalEdges base M trace indexing atom) with aligned | swapped
  · rw [aligned.1, aligned.2]
    exact original
  · rw [swapped.1, swapped.2]
    exact (edgeBundleTimedInteraction_swap hd positive Lambda Gamma tau initial _ _ time).trans original

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
