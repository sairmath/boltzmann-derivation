module

public import Boltzmann.HardSphere.PhysicalRetainedOwnerRegion
public import Boltzmann.HardSphere.ComponentRestrictionJoinedPairEmbedding
public import Boltzmann.HardSphere.Definition514ArbitraryInputTransportComposition

/-!
# Actual owner O-atoms and the original internal selected forest

Source boundary: Proposition 5.10's selected O-atoms and the actual
Definition-5.14 component partition. The existing physical split/retained
boundary link is supplied explicitly; no such link is constructed here.

The full source-pair law, exact source-deleted-edge owner reader and literal
component restriction show that an original O-atom belongs to one actual
slot exactly when its selected forest edge is internal to that slot's
retained ORIGINAL base region. The selected-forest endpoint theorem proves
rootedness. In particular discarded rootless components with owner `none`
are not confused with actual residual components.

Restricting the ORIGINAL selected-O-atom equivalence then gives an actual
O-atom equivalence onto the independently specified internal selected-edge
fiber. Its decoder retains the complete original possible overlap and the
full unordered pair of source raw edges. This is not yet an equivalence to
the physical local forest carrier, a local retained-boundary constructor,
a deletion-commutation theorem, or a dynamical/operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

/-- A source O-atom is retained exactly when every endpoint of its COMPLETE
cluster-owned edge pair has a selected complete-component owner. This total
statement does not discard same-cluster O-atoms or identify parallel atoms. -/
theorem definition57ExactOAtom_mem_components_iff_endpoints
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)
    (atom : source.molecule.data.incidence.OAtom) :
    atom.1 ∈ source.molecule.data.atomsInMoleculeComponents components ↔
      ∀ endpoint ∈ definition57ExactOAtomClusterEdgePair source (source.layerOAtom atom),
        definition57ExactComponentOfCluster source.molecule endpoint.1 ∈ components := by
  let ports := source.molecule.data.incidence.bottomPortPair
    source.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1
  constructor
  · intro retained
    have portSelected : ∀ port,
        port ∈ source.molecule.data.incidence.bottomPortsAt atom.1 →
          definition57ExactComponentOfCluster source.molecule
            (definition57ExactClusterEdgeOfBottomPort source port).1 ∈ components := by
      intro port member
      have edgeSelected := restriction.edge_mem_of_atom_mem retained
        (RawIncidence.edgeAtAtomOnBottom_portEdge member)
      have componentSelected :=
        (source.molecule.data.mem_edgesInMoleculeComponents_iff components
          (source.molecule.data.incidence.portEdge port)).mp edgeSelected
      change source.molecule.data.incidence.moleculeComponentOfEdge
        (source.molecule.data.incidence.portEdge port) ∈ components at componentSelected
      change source.molecule.data.incidence.deletedClusterToMoleculeComponent
        (source.molecule.data.incidence.deletedClusterOfEdge
          (source.molecule.data.incidence.portEdge port)) ∈ components
      simpa only [RawIncidence.deletedClusterToMoleculeComponent_deletedClusterOfEdge]
        using componentSelected
    intro endpoint member
    rw [definition57ExactOAtomClusterEdgePair_eq_pair source (source.layerOAtom atom) ports,
      Sym2.mem_iff] at member
    rcases member with rfl | rfl
    · exact portSelected ports.first ports.first_mem
    · exact portSelected ports.second ports.second_mem
  · intro endpointsSelected
    have firstSelected := endpointsSelected
      (definition57ExactClusterEdgeOfBottomPort source ports.first) (by
        rw [definition57ExactOAtomClusterEdgePair_eq_pair source (source.layerOAtom atom) ports]
        exact Sym2.mem_mk_left _ _)
    have edgeSelected : source.molecule.data.EdgeInMoleculeComponents components
        (source.molecule.data.incidence.portEdge ports.first) := by
      change source.molecule.data.incidence.deletedClusterToMoleculeComponent
        (source.molecule.data.incidence.deletedClusterOfEdge
          (source.molecule.data.incidence.portEdge ports.first)) ∈ components at firstSelected
      change source.molecule.data.incidence.moleculeComponentOfEdge
        (source.molecule.data.incidence.portEdge ports.first) ∈ components
      simpa only [RawIncidence.deletedClusterToMoleculeComponent_deletedClusterOfEdge]
        using firstSelected
    apply (source.molecule.data.mem_atomsInMoleculeComponents_iff components atom.1).mpr
    exact ⟨source.molecule.data.incidence.portEdge ports.first, .bottom,
      edgeSelected, RawIncidence.edgeAtAtomOnBottom_portEdge ports.first_mem⟩

namespace Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

variable {N ell s d : ℕ} {parameters : Definition57Parameters}
    {s_le_N : s ≤ N} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N}
    {regular : Definition57PhysicalExactIsFRepresentative parameters ell s
      split.realization.retainedWithExternalRoots}
    (link : Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink
      (d := d) split regular epsilon tau)
    (Hprev : Finset ℕ)
    (part : Option (Definition514SingleRoot link.realization.retainedExactFAtRoot Hprev))

local notation "Base" => definition510Equation525PhysicalUnderlyingBase (Sigma.fst split.source)
local notation "Data" => definition510RootedTruncatedPenroseData Base s_le_N
local notation "Forest" => Sigma.fst (Sigma.snd split.source)
local notation "Retained" => link.realization.retained
local notation "OwnerSet" => definition514ActualComponentSet
  link.realization.retainedExactFAtRoot Hprev part
local notation "LocalM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "Restriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part

/-- Retention of an ORIGINAL O-atom is exactly internal membership of its
ORIGINAL selected edge in the exact rooted owner region. Rootedness is
proved from the genuine selected forest, including for the `none` slot. -/
theorem selectedOAtom_mem_owner_iff_internal
    (atom : (Retained).molecule.data.incidence.OAtom) :
    atom.1 ∈ (Retained).molecule.data.atomsInMoleculeComponents OwnerSet ↔
      ∀ cluster ∈ (Data).clusterGraph.endpoints
          (link.realization.selectedOAtomEquiv atom).1,
        cluster ∈ link.retainedOwnerBaseRegion Hprev part := by
  let selected := link.realization.selectedOAtomEquiv atom
  let pair := definition57ExactOAtomClusterEdgePair Retained ((Retained).layerOAtom atom)
  let sourceEdge := fun endpoint : Definition57ExactClusterEdge Retained =>
    link.realization.sourceDeletedEdge endpoint.2.1
  let baseCluster := fun edge : (Base).1.data.incidence.Edge =>
    (Base).1.data.incidence.moleculeComponentOfEdge edge
  have mappedEndpoints : Sym2.map (fun endpoint => baseCluster (sourceEdge endpoint)) pair =
      (Data).clusterGraph.endpoints selected.1 := by
    change Sym2.map (fun endpoint => baseCluster (sourceEdge endpoint)) pair =
      Sym2.mk (baseCluster selected.1.firstEdge) (baseCluster selected.1.secondEdge)
    have sourcePair := link.realization.selectedOAtom_source_pair atom
    change Sym2.map sourceEdge pair =
      Sym2.mk selected.1.firstEdge selected.1.secondEdge at sourcePair
    calc
      _ = Sym2.map baseCluster (Sym2.map sourceEdge pair) := (Sym2.map_map pair).symm
      _ = Sym2.map baseCluster (Sym2.mk selected.1.firstEdge selected.1.secondEdge) :=
        congrArg (Sym2.map baseCluster) sourcePair
      _ = _ := Sym2.map_mk baseCluster selected.1.firstEdge selected.1.secondEdge
  have rootedPair := (Data).selectionForest_edge_endpoints_mem_rootedComponentUnion
    parameters.Lambda (definition510PossibleOverlapSet Base) Forest selected.2
    (show (Data).EdgeJoins selected.1
      (baseCluster selected.1.firstEdge) (baseCluster selected.1.secondEdge) from rfl)
  have rooted : ∀ cluster ∈ (Data).clusterGraph.endpoints selected.1,
      cluster ∈ (Data).rootedComponentUnion (Forest).1 := by
    intro cluster member
    change cluster ∈ Sym2.mk (baseCluster selected.1.firstEdge)
      (baseCluster selected.1.secondEdge) at member
    rcases Sym2.mem_iff.mp member with rfl | rfl
    · exact rootedPair.1
    · exact rootedPair.2
  rw [definition57ExactOAtom_mem_components_iff_endpoints
    (source := Retained) (target := LocalM) Restriction atom]
  constructor
  · intro endpointsSelected cluster member
    have imageMember : cluster ∈ Sym2.map
        (fun endpoint => baseCluster (sourceEdge endpoint)) pair := by
      rw [mappedEndpoints]
      exact member
    obtain ⟨endpoint, endpointMember, sourceEqual⟩ := Sym2.mem_map.mp imageMember
    apply (link.mem_retainedOwnerBaseRegion_iff Hprev part cluster).mpr
    refine ⟨rooted cluster member, ?_⟩
    rw [← sourceEqual]
    exact (link.graphComponentOwner_sourceDeletedEdge Hprev endpoint).trans
      ((definition514ActualComponentOwner_eq_iff link.realization.retainedExactFAtRoot
        Hprev (definition57ExactComponentOfCluster (Retained).molecule endpoint.1)
        part).mpr (endpointsSelected endpoint endpointMember))
  · intro internal endpoint member
    have clusterMember : baseCluster (sourceEdge endpoint) ∈
        (Data).clusterGraph.endpoints selected.1 := by
      rw [← mappedEndpoints]
      exact Sym2.mem_map.mpr ⟨endpoint, member, rfl⟩
    have ownerEqual := (link.mem_retainedOwnerBaseRegion_iff Hprev part
      (baseCluster (sourceEdge endpoint))).mp (internal _ clusterMember)
    apply (definition514ActualComponentOwner_eq_iff link.realization.retainedExactFAtRoot
      Hprev (definition57ExactComponentOfCluster (Retained).molecule endpoint.1) part).mp
    exact (link.graphComponentOwner_sourceDeletedEdge Hprev endpoint).symm.trans ownerEqual.2

/-- Actual owner-component O-atoms are equivalent to ORIGINAL selected
forest edges satisfying the independently defined exact internal predicate.
The target is not defined as a range of the O-atom decoder. -/
def retainedOwnerOAtomEquivSelectedInternal :
    (LocalM).molecule.data.incidence.OAtom ≃
      {edge : {edge : Definition510PossibleOverlap Base // edge ∈ (Forest).1} //
        ∀ cluster ∈ (Data).clusterGraph.endpoints edge.1,
          cluster ∈ link.retainedOwnerBaseRegion Hprev part} :=
  (Restriction).oAtomEquivSelectedSource.trans
    (Equiv.subtypeEquiv
      (p := fun atom : (Retained).molecule.data.incidence.OAtom =>
        atom.1 ∈ (Retained).molecule.data.atomsInMoleculeComponents OwnerSet)
      (q := fun edge : {edge : Definition510PossibleOverlap Base // edge ∈ (Forest).1} =>
        ∀ cluster ∈ (Data).clusterGraph.endpoints edge.1,
          cluster ∈ link.retainedOwnerBaseRegion Hprev part)
      link.realization.selectedOAtomEquiv
      (fun atom => link.selectedOAtom_mem_owner_iff_internal Hprev part atom))

/-- The equivalence reads the SAME original selected possible overlap
after the literal inverse O-atom restriction; both ordered raw edges survive. -/
theorem retainedOwnerOAtomEquivSelectedInternal_apply
    (atom : (LocalM).molecule.data.incidence.OAtom) :
    (link.retainedOwnerOAtomEquivSelectedInternal Hprev part atom).1 =
      link.realization.selectedOAtomEquiv
        ((Restriction).oAtomEquivSelectedSource atom).1 := rfl

/-- The actual local O-atom's FULL unordered cluster-owned edge pair,
decoded through the literal segment restriction and the original boundary's
source-edge map, is precisely the original selected overlap's raw-edge pair. -/
theorem retainedOwnerOAtomEquivSelectedInternal_sourcePair
    (atom : (LocalM).molecule.data.incidence.OAtom) :
    Sym2.map (fun endpoint : Definition57ExactClusterEdge LocalM =>
      link.realization.sourceDeletedEdge
        (definition57ExactClusterEdgeEmbeddingSelectedSource Restriction endpoint).2.1)
      (definition57ExactOAtomClusterEdgePair LocalM ((LocalM).layerOAtom atom)) =
      Sym2.mk
        (link.retainedOwnerOAtomEquivSelectedInternal Hprev part atom).1.1.firstEdge
        (link.retainedOwnerOAtomEquivSelectedInternal Hprev part atom).1.1.secondEdge := by
  simp only [link.retainedOwnerOAtomEquivSelectedInternal_apply Hprev part atom]
  let sourceEdge := fun endpoint : Definition57ExactClusterEdge Retained =>
    link.realization.sourceDeletedEdge endpoint.2.1
  let pair := definition57ExactOAtomClusterEdgePair LocalM ((LocalM).layerOAtom atom)
  calc
    _ = Sym2.map sourceEdge
        (Sym2.map (definition57ExactClusterEdgeEmbeddingSelectedSource Restriction) pair) :=
      (Sym2.map_map pair).symm
    _ = Sym2.map sourceEdge
        (definition57ExactOAtomClusterEdgePair Retained
          (definition57ExactLayerOAtomSelectedSource
            (source := Retained) (target := LocalM) Restriction ((LocalM).layerOAtom atom))) :=
      congrArg (Sym2.map sourceEdge)
        (definition57ExactOAtomClusterEdgePair_selectedSource
          (source := Retained) (target := LocalM) Restriction ((LocalM).layerOAtom atom))
    _ = _ := link.realization.selectedOAtom_source_pair
      ((Restriction).oAtomEquivSelectedSource atom).1

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
