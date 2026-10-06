module

public import Boltzmann.HardSphere.Section5CreationChainEdgePairReadback
public import Boltzmann.Combinatorics.RootedPenroseForestFixedPoint

/-!
# Read every actual forest surgery as an original creation trace

The intrinsic auxiliary forest condition excludes repeated terminal pairs
and pairs inside a single terminal C-component. Therefore an arbitrary
actual reverse deletion supplies the original possible-overlap set and
tagged trace. No selected forest or trace is an input certificate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private theorem forest_endpoints_ne_diag
    {Vertex Edge : Type*} [Fintype Vertex] [Fintype Edge]
    (graph : FiniteUndirectedMultigraph Vertex Edge) (forest : graph.IsForest)
    (edge : Edge) (vertex : Vertex) : graph.endpoints edge ≠ Sym2.mk vertex vertex := by
  let certificate := graph.rankedForestCertificateOfForest forest
  intro equal
  have pairs := (certificate.connects edge).symm.trans equal
  have rank := certificate.rank_decreases edge
  rcases Sym2.eq_iff.mp pairs with same | swapped
  · rw [same.1, same.2] at rank
    exact Nat.lt_irrefl _ rank
  · rw [swapped.1, swapped.2] at rank
    exact Nat.lt_irrefl _ rank

namespace LabeledOCreationChain

/-- The actual terminal pair reads precisely the intrinsic auxiliary endpoints. -/
theorem finalOAtomPair_deletedClusters
    {start target : LabeledMolecule} (chain : LabeledOCreationChain start target)
    (atom : target.data.incidence.OAtom) :
    Sym2.map start.data.incidence.deletedClusterOfEdge (chain.finalOAtomPair atom) =
      Sym2.map chain.deletedClusterEquiv.symm
        ((target.data.incidence.deletedClusterGraph target.wellFormed.atomsHaveTwoBottomPorts).endpoints atom) := by
  simp only [finalOAtomPair, definition510OAtomBottomEdgePair, Sym2.map_mk,
    RawIncidence.deletedClusterGraph, RawIncidence.deletedClusterEndpoints,
    RawIncidence.deletedClusterOfBottomPort,
    chain.deletedClusterEquiv_symm_deletedClusterOfEdge]

/-- The literal auxiliary forest forbids repeated original creation pairs. -/
theorem finalOAtomPair_injective_of_forest
    {start target : LabeledMolecule} (chain : LabeledOCreationChain start target)
    (forest : Definition57ExactClusterGraphIsForest target) :
    Function.Injective chain.finalOAtomPair := by
  intro first second same
  apply (target.data.incidence.deletedClusterGraph target.wellFormed.atomsHaveTwoBottomPorts
    ).endpoints_injective_of_isForest forest
  apply Sym2.map.injective chain.deletedClusterEquiv.symm.injective
  rw [← chain.finalOAtomPair_deletedClusters first, ← chain.finalOAtomPair_deletedClusters second, same]

/-- Each final O atom reads an actual member of the paper's original
possible-overlap carrier, because its terminal components are distinct. -/
theorem exists_possibleOverlap_of_forest
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    {target : LabeledMolecule}
    (chain : LabeledOCreationChain (definition510BaseLabeledMolecule base) target)
    (forest : Definition57ExactClusterGraphIsForest target)
    (atom : target.data.incidence.OAtom) :
    ∃ overlap : Definition510PossibleOverlap base,
      Sym2.mk overlap.firstEdge overlap.secondEdge = chain.finalOAtomPair atom := by
  let ports := target.data.incidence.bottomPortPair target.wellFormed.atomsHaveTwoBottomPorts atom.1
  let first := target.data.incidence.portEdge ports.first
  let second := target.data.incidence.portEdge ports.second
  have distinct : base.1.data.incidence.moleculeComponentOfEdge (chain.edgeToStart first) ≠
      base.1.data.incidence.moleculeComponentOfEdge (chain.edgeToStart second) := by
    intro same
    have deletedSame : (definition510BaseLabeledMolecule base).data.incidence.deletedClusterOfEdge
        (chain.edgeToStart first) = (definition510BaseLabeledMolecule base).data.incidence.deletedClusterOfEdge
          (chain.edgeToStart second) := by
      apply (definition510BaseDeletedClusterEquiv base).injective
      change definition510BaseDeletedClusterEquiv base
        (base.1.data.incidence.deletedClusterOfEdge (chain.edgeToStart first)) =
          definition510BaseDeletedClusterEquiv base
            (base.1.data.incidence.deletedClusterOfEdge (chain.edgeToStart second))
      rw [definition510BaseDeletedClusterEquiv_apply_edge, definition510BaseDeletedClusterEquiv_apply_edge]
      exact same
    have owners : target.data.incidence.deletedClusterOfEdge first =
        target.data.incidence.deletedClusterOfEdge second := by
      apply chain.deletedClusterEquiv.symm.injective
      simpa only [chain.deletedClusterEquiv_symm_deletedClusterOfEdge] using deletedSame
    apply forest_endpoints_ne_diag
      (target.data.incidence.deletedClusterGraph target.wellFormed.atomsHaveTwoBottomPorts)
      forest atom (target.data.incidence.deletedClusterOfEdge second)
    change Sym2.mk (target.data.incidence.deletedClusterOfEdge first)
      (target.data.incidence.deletedClusterOfEdge second) = _
    rw [owners]
  obtain ⟨overlap, pair, _⟩ := existsUnique_definition510PossibleOverlap_of_differentComponents
    base (chain.edgeToStart first) (chain.edgeToStart second) distinct
  exact ⟨overlap, pair⟩

end LabeledOCreationChain

/-- Every actual reverse surgery from a full C-base to a molecule with
intrinsic auxiliary forest is an original trace on its exact overlap set. -/
theorem exists_originalCreationTrace_of_forest
    {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    {target : LabeledMolecule}
    (chain : LabeledOCreationChain (definition510BaseLabeledMolecule base) target)
    (forest : Definition57ExactClusterGraphIsForest target) :
    ∃ (G : Finset (Definition510PossibleOverlap base))
      (schedule : Definition510OverlapSchedule base G)
      (trace : Definition510CreationTrace base G schedule target),
      trace.chain.edgeToStart = chain.edgeToStart := by
  let G := Finset.univ.filter (fun overlap : Definition510PossibleOverlap base =>
    Sym2.mk overlap.firstEdge overlap.secondEdge ∈ chain.originalEdgePairs)
  have distinct : chain.originalEdgePairs.Nodup := by
    simpa using chain.mapped_originalEdgePairs_nodup base.1.isCMolecule id
      (chain.finalOAtomPair_injective_of_forest forest)
  have exactPairs (pair : Sym2 base.1.data.incidence.Edge) :
      pair ∈ chain.originalEdgePairs ↔
        ∃ overlap ∈ G, Sym2.mk overlap.firstEdge overlap.secondEdge = pair := by
    constructor
    · intro member
      obtain ⟨atom, read⟩ := (chain.mem_originalEdgePairs_iff_finalOAtom base.1.isCMolecule pair).mp member
      obtain ⟨overlap, original⟩ := chain.exists_possibleOverlap_of_forest base forest atom
      refine ⟨overlap, ?_, original.trans read⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ overlap, (original.trans read).symm ▸ member⟩
    · rintro ⟨overlap, member, rfl⟩
      exact (Finset.mem_filter.mp member).2
  obtain ⟨schedule, trace, same⟩ := exists_originalCreationTrace_of_edgePairs base G chain distinct exactPairs
  exact ⟨G, schedule, trace, same⟩

end
end Boltzmann.HardSphere
