module

public import Boltzmann.HardSphere.ExactPenroseClusters
public import Boltzmann.Molecule.Governing
public import Boltzmann.Molecule.OCreationDeletedClusters

/-!
# Certified semantic boundary for equation (5.10)

Equation (5.10) has three different finite carriers which must not be
identified.

* Its first product is indexed by every connected component left after all
  O-atoms are deleted.  In particular, a cluster consisting only of an empty
  end is present.
* Its second product is indexed by unordered pairs of post-deletion edges in
  distinct clusters which are joined by at least one O-atom.  The witness
  O-atom is part of the membership proposition, not the index, so parallel
  O-atoms do not duplicate a factor.
* The order indicator is indexed by the individual O-atoms.  Consequently an
  O-atom whose two branches have the same deleted-cluster owner remains in the
  order event, even though it is not an index of the second product.

The cluster carrier below is `Definition57ExactCluster`, the raw-edge
quotient implementing Definition 3.11.  A post-deletion edge is a maximal
ov-segment, as prescribed by Definition 3.10.  Standalone C-molecules needed
by Definition 5.3 are exposed through a certified semantic boundary.  The
certificate contains an actual finite sequence of Definition-3.10 deletions
and identifies the standalone molecule with one complete component of its
terminal C-molecule, preserving every incidence, edge form, local side,
particle line, layer/lifespan, end, and initial-link datum.  No existence or
uniqueness of this nontrivial boundary is silently assumed.

For `1_prec`, an ambient particle-set realization identifies the molecule's
line labels with a subset of `[N]`.  A certified schedule now contains a full
`AssociatedTopologicalReduction` of the original O-molecule.  Thus every
individual O-atom is tied to the two maximal trajectory pieces representing
its two incident maximal ov-segments, rather than merely to an overlap of the
same unordered particle pair.  This works for same-cluster O-atoms as well as
for cross-cluster O-atoms.

This full-reduction schedule is a certified sufficient realization of the
paper's `1_prec` factor: `Definition57ExactCertifiedOverlapSchedule.ordered`
proves the literal ordering predicate.  The converse, or a proof that the
extra reduction data are forced by the cluster and joined-pair factors, has
not been established.  Consequently the boundary-relative product below is
a certified refinement of the literal equation-(5.10) indicator until that
equivalence is proved.

All declarations in this file remain relative to the displayed certified
boundary.  The project does not yet prove existence or uniqueness up to
isomorphism of the iterated all-O deletion and component extraction, so the
boundary-relative indicator below is not claimed to be a canonical function
of `M` alone.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-! ## Exact post-deletion cluster edges -/

/-- A post-deletion edge belongs to an exact cluster when any raw edge in
its maximal ov-segment has that deleted-cluster owner.  This existential
form is representative-independent and also covers singleton empty ends. -/
def Definition57ExactDeletedEdgeBelongsToCluster {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule)
    (edge : M.molecule.data.incidence.CSkeletonEdge) : Prop :=
  ∃ representative ∈ edge.1,
    definition57ExactClusterOfEdge M.molecule representative = cluster

/-- All post-deletion edge identities in one exact cluster. -/
abbrev Definition57ExactClusterDeletedEdge {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule) :=
  {edge : M.molecule.data.incidence.CSkeletonEdge //
    Definition57ExactDeletedEdgeBelongsToCluster M cluster edge}

noncomputable instance definition57ExactClusterDeletedEdgeFintype
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule) :
    Fintype (Definition57ExactClusterDeletedEdge M cluster) :=
  Fintype.ofFinite _

/-- A post-deletion edge has at most one exact deleted-cluster owner. -/
theorem definition57ExactDeletedEdgeBelongsToCluster_unique
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (edge : M.molecule.data.incidence.CSkeletonEdge)
    {first second : Definition57ExactCluster M.molecule}
    (hfirst : Definition57ExactDeletedEdgeBelongsToCluster M first edge)
    (hsecond : Definition57ExactDeletedEdgeBelongsToCluster M second edge) :
    first = second := by
  rcases hfirst with ⟨firstRaw, hfirstMem, hfirstOwner⟩
  rcases hsecond with ⟨secondRaw, hsecondMem, hsecondOwner⟩
  rcases (M.molecule.data.incidence.mem_maximalOvSegments edge.1).mp edge.2
    with ⟨generator, hsegment⟩
  have hgeneratorFirst :
      M.molecule.data.incidence.SameMaximalOvSegment
        generator firstRaw := by
    rw [← M.molecule.data.incidence.mem_maximalOvSegmentEdges]
    rw [hsegment]
    exact hfirstMem
  have hgeneratorSecond :
      M.molecule.data.incidence.SameMaximalOvSegment
        generator secondRaw := by
    rw [← M.molecule.data.incidence.mem_maximalOvSegmentEdges]
    rw [hsegment]
    exact hsecondMem
  have hsame : M.molecule.data.incidence.SameMaximalOvSegment
      firstRaw secondRaw :=
    M.molecule.data.incidence.sameMaximalOvSegment_trans
      (M.molecule.data.incidence.sameMaximalOvSegment_symm
        hgeneratorFirst) hgeneratorSecond
  have howners : definition57ExactClusterOfEdge M.molecule firstRaw =
      definition57ExactClusterOfEdge M.molecule secondRaw :=
    (M.molecule.data.incidence.deletedClusterOfEdge_eq_iff
      firstRaw secondRaw).2
      (definition57SameDeletedCluster_of_sameMaximalOvSegment hsame)
  exact hfirstOwner.symm.trans (howners.trans hsecondOwner)

/-- Every post-deletion edge, including a singleton empty end, belongs to a
unique exact deleted cluster. -/
theorem definition57ExistsUnique_exactDeletedEdgeCluster
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (edge : M.molecule.data.incidence.CSkeletonEdge) :
    ∃! cluster : Definition57ExactCluster M.molecule,
      Definition57ExactDeletedEdgeBelongsToCluster M cluster edge := by
  rcases edge.nonempty with ⟨representative, hrepresentative⟩
  let cluster := definition57ExactClusterOfEdge M.molecule representative
  refine ⟨cluster, ⟨representative, hrepresentative, rfl⟩, ?_⟩
  intro current hcurrent
  exact definition57ExactDeletedEdgeBelongsToCluster_unique
    M edge hcurrent ⟨representative, hrepresentative, rfl⟩

/-- A cluster-owned post-deletion edge.  The dependent pair stores the
cluster identity and then an edge in precisely that cluster. -/
abbrev Definition57ExactClusterEdge {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :=
  Σ cluster : Definition57ExactCluster M.molecule,
    Definition57ExactClusterDeletedEdge M cluster

noncomputable instance definition57ExactClusterEdgeFintype
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) :
    Fintype (Definition57ExactClusterEdge M) :=
  Fintype.ofFinite _

/-- The cluster-owned post-deletion edge containing a specified raw edge. -/
def definition57ExactClusterEdgeOfRawEdge {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (edge : M.molecule.data.incidence.Edge) :
    Definition57ExactClusterEdge M :=
  ⟨definition57ExactClusterOfEdge M.molecule edge,
    ⟨M.molecule.data.incidence.maximalOvSegmentOf edge,
      ⟨edge, M.molecule.data.incidence.mem_maximalOvSegmentOf edge,
        rfl⟩⟩⟩

/-- The cluster-owned post-deletion edge on the branch selected by a bottom
port of an atom. -/
def definition57ExactClusterEdgeOfBottomPort {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (port : M.molecule.data.incidence.Port) :
    Definition57ExactClusterEdge M :=
  definition57ExactClusterEdgeOfRawEdge M
    (M.molecule.data.incidence.portEdge port)

/-! ## A total edge-pair representation of every O-atom -/

/-- The unordered pair of cluster-owned post-deletion edges cut by one
O-atom.  This definition is total.  Its two cluster fields are allowed to be
equal, while its two particle-line branches are intrinsically distinct. -/
def definition57ExactOAtomClusterEdgePair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) :
    Sym2 (Definition57ExactClusterEdge M) :=
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  Sym2.mk
    (definition57ExactClusterEdgeOfBottomPort M ports.first)
    (definition57ExactClusterEdgeOfBottomPort M ports.second)

/-- The total unordered pair of branch-owned exact clusters.  It is
definitionally the endpoint pair in the intrinsic deleted-cluster graph and
therefore permits a repeated endpoint. -/
def definition57ExactOAtomClusterPair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) :
    Sym2 (Definition57ExactCluster M.molecule) :=
  M.molecule.data.incidence.deletedClusterEndpoints
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1

/-- The total edge pair does not depend on which exhaustive ordering of the
two bottom ports is used. -/
theorem definition57ExactOAtomClusterEdgePair_eq_pair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (ports : M.molecule.data.incidence.BottomPortPair atom.1.1) :
    definition57ExactOAtomClusterEdgePair M atom =
      Sym2.mk
        (definition57ExactClusterEdgeOfBottomPort M ports.first)
        (definition57ExactClusterEdgeOfBottomPort M ports.second) := by
  let selected := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  change Sym2.map (definition57ExactClusterEdgeOfBottomPort M)
      (Sym2.mk selected.first selected.second) =
    Sym2.map (definition57ExactClusterEdgeOfBottomPort M)
      (Sym2.mk ports.first ports.second)
  rw [selected.sym2_eq ports]

/-- Forgetting the post-deletion edge identities recovers exactly the two
endpoints of the intrinsic deleted-cluster graph. -/
theorem definition57ExactOAtomClusterEdgePair_map_cluster {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) :
    Sym2.map (fun endpoint : Definition57ExactClusterEdge M ↦ endpoint.1)
        (definition57ExactOAtomClusterEdgePair M atom) =
      definition57ExactOAtomClusterPair M atom := by
  rfl

/-- The direct cluster pair has precisely the two branch owners certified by
the deleted-cluster graph, including its loop case. -/
theorem definition57ExactOAtomClusterPair_eq_iff
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (first second : Definition57ExactCluster M.molecule) :
    definition57ExactOAtomClusterPair M atom = Sym2.mk first second ↔
      M.molecule.data.incidence.OAtomJoinsDeletedClusters
        atom.1 first second :=
  M.molecule.data.incidence.deletedClusterEndpoints_eq_iff
    M.molecule.wellFormed.linePathWellFormed
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1 first second

/-- Source-facing endpoint classification: after forgetting edge identities,
the total representation gives exactly the two branch-owned clusters of the
O-atom.  The statement includes the same-cluster case. -/
theorem definition57ExactOAtomClusterEdgePair_map_cluster_eq_iff
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (first second : Definition57ExactCluster M.molecule) :
    Sym2.map (fun endpoint : Definition57ExactClusterEdge M ↦ endpoint.1)
        (definition57ExactOAtomClusterEdgePair M atom) =
        Sym2.mk first second ↔
      M.molecule.data.incidence.OAtomJoinsDeletedClusters
        atom.1 first second := by
  rw [definition57ExactOAtomClusterEdgePair_map_cluster]
  exact definition57ExactOAtomClusterPair_eq_iff M atom first second

/-- The two particle lines through an O-atom, retained independently of
whether the deleted-cluster endpoints coincide. -/
def definition57ExactOAtomLinePair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) :
    Sym2 M.molecule.data.incidence.Line :=
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  Sym2.mk
    (M.molecule.data.incidence.lineOfEdge
      (M.molecule.data.incidence.portEdge ports.first))
    (M.molecule.data.incidence.lineOfEdge
      (M.molecule.data.incidence.portEdge ports.second))

/-- The two displayed branch lines of every O-atom are distinct. -/
theorem definition57ExactOAtomLinePair_ne {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) :
    ∃ first second : M.molecule.data.incidence.Line,
      first ≠ second ∧
        definition57ExactOAtomLinePair M atom = Sym2.mk first second := by
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  exact ⟨_, _, ports.lineOfPortEdge_ne
    M.molecule.wellFormed.linePathWellFormed, rfl⟩

/-! ## The multiplicity-free distinct joined-pair carrier -/

/-- An unordered cluster-edge pair has distinct deleted-cluster owners. -/
def Definition57ExactClusterEdgePairIsDistinct {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (pair : Sym2 (Definition57ExactClusterEdge M)) : Prop :=
  ∃ first second : Definition57ExactClusterEdge M,
    first.1 ≠ second.1 ∧ pair = Sym2.mk first second

/-- A cluster loop is excluded from the distinct second-product carrier,
even when its two post-deletion edge identities differ. -/
theorem definition57ExactClusterEdgePair_not_distinct_of_cluster_loop
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (pair : Sym2 (Definition57ExactClusterEdge M))
    (cluster : Definition57ExactCluster M.molecule)
    (hloop :
      Sym2.map
          (fun endpoint : Definition57ExactClusterEdge M ↦ endpoint.1)
          pair = Sym2.mk cluster cluster) :
    ¬ Definition57ExactClusterEdgePairIsDistinct M pair := by
  rintro ⟨first, second, hne, rfl⟩
  simp only [Sym2.map_mk] at hloop
  rcases Sym2.eq_iff.mp hloop with hdirect | hswap
  · exact hne (hdirect.1.trans hdirect.2.symm)
  · exact hne (hswap.1.trans hswap.2.symm)

/-- A specified O-atom joins a specified unordered pair of cluster-owned
post-deletion edges.  This relation remains meaningful for loops. -/
def Definition57ExactOAtomJoinsClusterEdgePair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (pair : Sym2 (Definition57ExactClusterEdge M)) : Prop :=
  definition57ExactOAtomClusterEdgePair M atom = pair

/-- Membership predicate for the second product in (5.10).  Distinctness
implements `j < j'` without imposing an artificial order on clusters, and
the existential O-atom witness implements "joined by O-atom". -/
def Definition57ExactJoinedClusterEdgePairProperty {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (pair : Sym2 (Definition57ExactClusterEdge M)) : Prop :=
  Definition57ExactClusterEdgePairIsDistinct M pair ∧
    ∃ atom : Definition57LayerOAtom M,
      Definition57ExactOAtomJoinsClusterEdgePair M atom pair

/-- The exact second-product index in (5.10).  Parallel O-atoms with the
same unordered cluster-edge pair give one subtype value. -/
abbrev Definition57ExactJoinedClusterEdgePair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) :=
  {pair : Sym2 (Definition57ExactClusterEdge M) //
    Definition57ExactJoinedClusterEdgePairProperty M pair}

noncomputable instance definition57ExactJoinedClusterEdgePairFintype
    {ell : ℕ} (M : Definition57OneLayerMolecule ell) :
    Fintype (Definition57ExactJoinedClusterEdgePair M) :=
  Fintype.ofFinite _

/-- A cross-cluster O-atom supplies a second-product index.  No analogous
constructor is available for a loop, exactly because `j < j'` excludes it. -/
def definition57ExactJoinedClusterEdgePairOfOAtom {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M)
    (hdistinct : Definition57ExactClusterEdgePairIsDistinct M
      (definition57ExactOAtomClusterEdgePair M atom)) :
    Definition57ExactJoinedClusterEdgePair M :=
  ⟨definition57ExactOAtomClusterEdgePair M atom,
    hdistinct, atom, rfl⟩

/-- Equal unordered pairs are literally equal second-product indices;
joining-atom witnesses cannot create multiplicity. -/
theorem definition57ExactJoinedClusterEdgePair_ext {ell : ℕ}
    {M : Definition57OneLayerMolecule ell}
    {first second : Definition57ExactJoinedClusterEdgePair M}
    (hpair : first.1 = second.1) : first = second := by
  exact Subtype.ext hpair

/-- Expanded source characterization of the multiplicity-free index. -/
theorem definition57ExactJoinedClusterEdgePairProperty_iff
    {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (pair : Sym2 (Definition57ExactClusterEdge M)) :
    Definition57ExactJoinedClusterEdgePairProperty M pair ↔
      ∃ (first second : Definition57ExactClusterEdge M)
        (atom : Definition57LayerOAtom M),
        first.1 ≠ second.1 ∧
          pair = Sym2.mk first second ∧
          definition57ExactOAtomClusterEdgePair M atom = pair := by
  constructor
  · rintro ⟨⟨first, second, hne, hpresentation⟩,
      atom, hatom⟩
    exact ⟨first, second, atom, hne, hpresentation, hatom⟩
  · rintro ⟨first, second, atom, hne, hpresentation, hatom⟩
    exact ⟨⟨first, second, hne, hpresentation⟩, atom, hatom⟩

/-! ## Complete certified reconstruction of every cluster -/

/-- The raw-edge map obtained by composing a certified finite sequence of
Definition-3.10 O-deletions.  It is generally surjective rather than
injective: the two serial halves at a deleted O-atom become one edge. -/
def definition57AllODeletionEdgeMap {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.Edge → target.incidence.Edge := by
  induction deletion with
  | done _ _ _ => exact id
  | step first _ ih => exact fun edge ↦ ih (first.edgeMap edge)

/-- Exact transport of the all-O-deleted cluster quotient through a certified
finite deletion sequence.  Each one-step equivalence is the proved quotient
map induced by that deletion's surjective raw-edge map. -/
noncomputable def definition57AllODeletionClusterEquiv
    {source target : MoleculeData}
    (deletion : AllODeletion source target) :
    source.incidence.DeletedCluster ≃ target.incidence.DeletedCluster := by
  induction deletion with
  | done _ _ _ => exact Equiv.refl _
  | step first _ ih => exact first.deletedClusterEquiv.trans ih

/-- The target cluster corresponding to a source cluster under an explicit
all-O deletion. -/
def definition57AllODeletionCluster
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (cluster : source.incidence.DeletedCluster) :
    target.incidence.DeletedCluster :=
  definition57AllODeletionClusterEquiv deletion cluster

/-- Raw edges in one cluster of a concrete all-O-deleted target molecule. -/
abbrev Definition57DeletedTargetClusterEdge (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster) :=
  {edge : data.incidence.Edge //
    data.incidence.deletedClusterOfEdge edge = cluster}

/-- Ports in one cluster of a concrete all-O-deleted target molecule. -/
abbrev Definition57DeletedTargetClusterPort (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster) :=
  {port : data.incidence.Port //
    data.incidence.deletedClusterOfEdge
      (data.incidence.portEdge port) = cluster}

/-- A retained atom belongs to a target cluster exactly when one of its
incident edges has that cluster owner.  In the terminal C-molecule all four
ports of the atom have the same owner. -/
def Definition57AtomBelongsToDeletedTargetCluster (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster)
    (atom : data.incidence.Atom) : Prop :=
  ∃ port : data.incidence.Port,
    data.incidence.portAtom port = atom ∧
      data.incidence.deletedClusterOfEdge
        (data.incidence.portEdge port) = cluster

/-- Atoms in one cluster of a concrete all-O-deleted target molecule. -/
abbrev Definition57DeletedTargetClusterAtom (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster) :=
  {atom : data.incidence.Atom //
    Definition57AtomBelongsToDeletedTargetCluster data cluster atom}

/-- The cluster owner of a particle line in a concrete well-formed target,
selected by its certified bottom end. -/
def definition57DeletedTargetClusterOfLine (data : MoleculeData)
    (wellFormed : data.WellFormed) (line : data.incidence.Line) :
    data.incidence.DeletedCluster :=
  data.incidence.deletedClusterOfEdge
    (wellFormed.lineEndWellFormed.bottomEndOf line).1

/-- Particle lines in one cluster of a concrete all-O-deleted target. -/
abbrev Definition57DeletedTargetClusterLine (data : MoleculeData)
    (wellFormed : data.WellFormed)
    (cluster : data.incidence.DeletedCluster) :=
  {line : data.incidence.Line //
    definition57DeletedTargetClusterOfLine data wellFormed line = cluster}

/-- Bottom ends in one cluster of a concrete all-O-deleted target. -/
abbrev Definition57DeletedTargetClusterBottomEnd (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster) :=
  {edge : data.incidence.BottomEnd //
    data.incidence.deletedClusterOfEdge edge.1 = cluster}

/-- Top ends in one cluster of a concrete all-O-deleted target. -/
abbrev Definition57DeletedTargetClusterTopEnd (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster) :=
  {edge : data.incidence.TopEnd //
    data.incidence.deletedClusterOfEdge edge.1 = cluster}

/-- A target initial link is internal to one deleted cluster when both of its
bottom-end identities have that cluster owner.  Links crossing the component
boundary are not invented in the standalone cluster. -/
def Definition57LinkBelongsToDeletedTargetCluster (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster)
    (link : data.incidence.Link) : Prop :=
  ∀ endEdge : data.incidence.BottomEnd,
    endEdge ∈ data.links.linkEnds link →
      data.incidence.deletedClusterOfEdge endEdge.1 = cluster

/-- Initial links internal to one concrete all-O-deleted target cluster. -/
abbrev Definition57DeletedTargetClusterLink (data : MoleculeData)
    (cluster : data.incidence.DeletedCluster) :=
  {link : data.incidence.Link //
    Definition57LinkBelongsToDeletedTargetCluster data cluster link}

/-- Particle lines belonging to one exact deleted cluster. -/
abbrev Definition57ExactClusterLine {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule) :=
  {line : M.molecule.data.incidence.Line //
    definition57ExactClusterOfLine M.molecule line = cluster}

/-- A standalone Definition-5.3 C-molecule is certified to be one complete
component of an actual all-O-deleted result.

The first three equivalences retain the useful source-edge quotient view.
The remaining equivalences and commuting laws identify every stored field of
the standalone `MoleculeData` with the corresponding fiber of the concrete
terminal C-molecule.  In particular, this preserves edge forms (including
free/fixed end status), side-resolved ports, line ownership and parent order,
layer bounds and lifespans, bottom/top ends, root lines, and internal initial
links.  The explicit all-O deletion keeps this a construction boundary rather
than asserting a canonical induced component. -/
structure Definition57ExactClusterReconstruction
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule)
    (reconstructed : Definition53OneLayerCMolecule N ell) where
  globalDeletion : AllODeletedCMolecule M.molecule.data
  transportedCluster : globalDeletion.target.incidence.DeletedCluster :=
    definition57AllODeletionCluster globalDeletion.deletion cluster
  lineEquiv : reconstructed.data.incidence.Line ≃
    Definition57ExactClusterLine M cluster
  cAtomEquiv : reconstructed.data.incidence.CAtom ≃
    Definition57ExactClusterCAtom M.molecule cluster
  deletedEdgeEquiv : reconstructed.data.incidence.CSkeletonEdge ≃
    Definition57ExactClusterDeletedEdge M cluster
  label_eq : ∀ line,
    (reconstructed.particleLabel line).1 =
      M.molecule.labels (lineEquiv line).1
  atomOnLine_iff : ∀ atom line,
    reconstructed.data.incidence.AtomOnLine atom.1 line ↔
      M.molecule.data.incidence.AtomOnLine
        (cAtomEquiv atom).1.1 (lineEquiv line).1
  deletedEdgeOnLine_iff : ∀ edge line,
    Definition57DeletedEdgeOnLine reconstructed.data edge line ↔
      Definition57DeletedEdgeOnLine M.molecule.data
        (deletedEdgeEquiv edge).1 (lineEquiv line).1
  cAtomIncident_iff : ∀ atom edge,
    Definition57CAtomIncidentToDeletedEdge reconstructed.data
        reconstructed.wellFormed atom edge ↔
      Definition57CAtomIncidentToDeletedEdge M.molecule.data
        M.molecule.wellFormed
        (cAtomEquiv atom).1 (deletedEdgeEquiv edge).1
  sourceDeletedEdgeTargetEquiv :
    Definition57ExactClusterDeletedEdge M cluster ≃
      Definition57DeletedTargetClusterEdge globalDeletion.target
        transportedCluster
  sourceDeletedEdgeTargetEquiv_map : ∀ edge,
    (sourceDeletedEdgeTargetEquiv edge).1 =
      definition57AllODeletionEdgeMap globalDeletion.deletion
        (Classical.choose edge.1.nonempty)
  targetAtomEquiv : reconstructed.data.incidence.Atom ≃
    Definition57DeletedTargetClusterAtom globalDeletion.target
      transportedCluster
  targetEdgeEquiv : reconstructed.data.incidence.Edge ≃
    Definition57DeletedTargetClusterEdge globalDeletion.target
      transportedCluster
  targetPortEquiv : reconstructed.data.incidence.Port ≃
    Definition57DeletedTargetClusterPort globalDeletion.target
      transportedCluster
  targetLineEquiv : reconstructed.data.incidence.Line ≃
    Definition57DeletedTargetClusterLine globalDeletion.target
      globalDeletion.wellFormed transportedCluster
  targetBottomEndEquiv : reconstructed.data.incidence.BottomEnd ≃
    Definition57DeletedTargetClusterBottomEnd globalDeletion.target
      transportedCluster
  targetTopEndEquiv : reconstructed.data.incidence.TopEnd ≃
    Definition57DeletedTargetClusterTopEnd globalDeletion.target
      transportedCluster
  targetLinkEquiv : reconstructed.data.incidence.Link ≃
    Definition57DeletedTargetClusterLink globalDeletion.target
      transportedCluster
  targetEdgeEquiv_source : ∀ edge,
    targetEdgeEquiv edge = sourceDeletedEdgeTargetEquiv
      (deletedEdgeEquiv
        (reconstructed.data.incidence.maximalOvSegmentOf edge))
  targetLineEquiv_source : ∀ line,
    (targetLineEquiv line).1 =
      globalDeletion.deletion.lineEquiv (lineEquiv line).1
  targetAtomKind_map : ∀ atom,
    globalDeletion.target.incidence.atomKind (targetAtomEquiv atom).1 =
      reconstructed.data.incidence.atomKind atom
  targetEdgeForm_map : ∀ edge,
    globalDeletion.target.incidence.edgeForm (targetEdgeEquiv edge).1 =
      reconstructed.data.incidence.edgeForm edge
  targetPortEdge_map : ∀ port,
    globalDeletion.target.incidence.portEdge (targetPortEquiv port).1 =
      (targetEdgeEquiv
        (reconstructed.data.incidence.portEdge port)).1
  targetPortAtom_map : ∀ port,
    globalDeletion.target.incidence.portAtom (targetPortEquiv port).1 =
      (targetAtomEquiv
        (reconstructed.data.incidence.portAtom port)).1
  targetPortSide_map : ∀ port,
    globalDeletion.target.incidence.portSide (targetPortEquiv port).1 =
      reconstructed.data.incidence.portSide port
  targetLineOfEdge_map : ∀ edge,
    globalDeletion.target.incidence.lineOfEdge (targetEdgeEquiv edge).1 =
      (targetLineEquiv
        (reconstructed.data.incidence.lineOfEdge edge)).1
  targetBounds_eq : reconstructed.data.layers.bounds =
    globalDeletion.target.layers.bounds
  targetAtomLayer_map : ∀ atom,
    (globalDeletion.target.layers.atomLayer (targetAtomEquiv atom).1).1 =
      (reconstructed.data.layers.atomLayer atom).1
  targetStartLayer_map : ∀ line,
    (globalDeletion.target.layers.startLayer (targetLineEquiv line).1).1 =
      (reconstructed.data.layers.startLayer line).1
  targetFinishLayer_map : ∀ line,
    FinishLayer.exactCode
        (globalDeletion.target.layers.finishLayer (targetLineEquiv line).1) =
      FinishLayer.exactCode (reconstructed.data.layers.finishLayer line)
  targetBottomEnd_edge_map : ∀ endEdge,
    (targetBottomEndEquiv endEdge).1.1 =
      (targetEdgeEquiv endEdge.1).1
  targetTopEnd_edge_map : ∀ endEdge,
    (targetTopEndEquiv endEdge).1.1 =
      (targetEdgeEquiv endEdge.1).1
  targetLinkEnds_map : ∀ link,
    globalDeletion.target.links.linkEnds (targetLinkEquiv link).1 =
      Sym2.map (fun endEdge ↦ (targetBottomEndEquiv endEdge).1)
        (reconstructed.data.links.linkEnds link)
  targetPrecedes_iff : ∀ first second,
    globalDeletion.target.incidence.Precedes
        (targetAtomEquiv first).1 (targetAtomEquiv second).1 ↔
      reconstructed.data.incidence.Precedes first second
  targetIsRootLine_iff : ∀ line,
    globalDeletion.target.layers.IsRootLine (targetLineEquiv line).1 ↔
      reconstructed.data.layers.IsRootLine line

/-- The explicit existence proposition for reconstructing one exact cluster.
It is intentionally not promoted to an axiom or an unconditional theorem. -/
def Definition57ExactClusterIsReconstructible
    (N : ℕ) {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (cluster : Definition57ExactCluster M.molecule) : Prop :=
  ∃ reconstructed : Definition53OneLayerCMolecule N ell,
    Nonempty (Definition57ExactClusterReconstruction
      M cluster reconstructed)

/-- A simultaneous standalone reconstruction for every exact cluster,
including empty-end clusters.  All component reconstructions use the same
concrete all-O-deleted target; mixing components extracted from unrelated
deletion realizations is excluded explicitly. -/
structure Definition57ExactClusterReconstructionFamily
    (N ell : ℕ) (M : Definition57OneLayerMolecule ell) where
  globalDeletion : AllODeletedCMolecule M.molecule.data
  molecule : (cluster : Definition57ExactCluster M.molecule) →
    Definition53OneLayerCMolecule N ell
  realizes : ∀ cluster,
    Definition57ExactClusterReconstruction M cluster (molecule cluster)
  realizes_globalDeletion : ∀ cluster,
    (realizes cluster).globalDeletion = globalDeletion

/-- A presentation of one distinct joined unordered pair by edges in the
two corresponding reconstructed C-molecules.  The presentation is chosen
once per unordered index, never once per joining O-atom. -/
structure Definition57ExactJoinedPairCarrierRealization
    {N ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (clusters : Definition57ExactClusterReconstructionFamily N ell M)
    (pair : Definition57ExactJoinedClusterEdgePair M) where
  first : Definition57ExactClusterEdge M
  second : Definition57ExactClusterEdge M
  clusters_ne : first.1 ≠ second.1
  pair_eq : pair.1 = Sym2.mk first second
  joiningAtom : Definition57LayerOAtom M
  joiningAtom_eq :
    definition57ExactOAtomClusterEdgePair M joiningAtom = pair.1
  firstEdge : (clusters.molecule first.1).data.incidence.Edge
  secondEdge : (clusters.molecule second.1).data.incidence.Edge
  firstEdge_eq :
    (clusters.realizes first.1).deletedEdgeEquiv
        ((clusters.molecule first.1).data.incidence.maximalOvSegmentOf
          firstEdge) = first.2
  secondEdge_eq :
    (clusters.realizes second.1).deletedEdgeEquiv
        ((clusters.molecule second.1).data.incidence.maximalOvSegmentOf
          secondEdge) = second.2

/-! ## Ambient realization and the individual-O-atom order event -/

/-- Exact realization of all molecule particle lines by a literal subset of
the ambient one-based labels `[N]`. -/
structure Definition57ExactAmbientRealization
    (N : ℕ) {ell : ℕ} (M : Definition57OneLayerMolecule ell) where
  particleSet : Definition51ParticleSubset N
  lineLabelEquiv : M.molecule.data.incidence.Line ≃
    Definition51SubsetLabel particleSet
  label_eq : ∀ line,
    (lineLabelEquiv line).1.1 = M.molecule.labels line

namespace Definition57ExactAmbientRealization

/-- Reindex the selected ambient partial trajectory by molecule lines. -/
def lineToSubsetIndexEquiv {N ell : ℕ}
    {M : Definition57OneLayerMolecule ell}
    (ambient : Definition57ExactAmbientRealization N M) :
    Fin M.molecule.data.incidence.lineCount ≃
      Fin (Fintype.card (Definition51SubsetLabel ambient.particleSet)) :=
  Identity.equivFin.symm.trans
    (ambient.lineLabelEquiv.trans
      (Fintype.equivFin (Definition51SubsetLabel ambient.particleSet)))

end Definition57ExactAmbientRealization

/-- The actual truncated partial trajectory on all particle lines of `M`,
expressed in the molecule's canonical finite line coordinates. -/
def definition57ExactMoleculePartialTrajectory
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) :
    RawTrajectory d M.molecule.data.incidence.lineCount :=
  fun time ↦
    (finiteLabelConfigurationEquiv ambient.lineToSubsetIndexEquiv).symm
      ((definition51PartialDynamicsCertificate truncated.partialDynamics
        ambient.particleSet
        (definition51RestrictConfiguration ambient.particleSet z0)).trajectory
          time)

/-- The physical unordered particle pair represented by the two branches of
one O-atom in molecule-line coordinates. -/
def definition57ExactOAtomParticlePair {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (atom : Definition57LayerOAtom M) :
    Sym2 (Fin M.molecule.data.incidence.lineCount) :=
  Sym2.map Identity.equivFin (definition57ExactOAtomLinePair M atom)

/-- A one-layer molecule has exact associated transport horizon `tau`. -/
@[simp]
theorem definition57ExactAssociatedTransportTime_eq {ell : ℕ}
    (M : Definition57OneLayerMolecule ell) (tau : ℝ≥0) :
    associatedTransportTime M.molecule.data tau = tau := by
  simp [associatedTransportTime, associatedLayerCount,
    M.lowestLayer_eq, M.highestLayer_eq]

/-- A concrete `1_prec` schedule certified by a full topological reduction of
the original O-molecule.

The reduction's own overlap embedding and `overlap_incidence` field tie each
O-atom event to every maximal ov-segment incident to that atom.  The additional
particle-line law fixes the reindexing by the molecule's stored line owner.
Thus a different overlap of the same two particles, occurring on unrelated
linear pieces, cannot serve as the scheduled event. -/
structure Definition57ExactCertifiedOverlapSchedule
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) where
  reduction : AssociatedTopologicalReduction M.molecule.data epsilon
    (definition57ExactMoleculePartialTrajectory truncated M ambient z0) tau
  particleLines : ∀ edge : M.molecule.data.incidence.Edge,
    (reduction.segmentPieceEquiv
      (M.molecule.data.incidence.maximalOvSegmentOf edge)).1.particle =
        Identity.equivFin (M.molecule.data.incidence.lineOfEdge edge)
  event_pair_eq : ∀ atom,
    (reduction.events.overlapEmbedding atom.1).pair =
      definition57ExactOAtomParticlePair M atom

/-- The boundary-certified refinement currently used for `1_prec`.

Every witness implies the literal order predicate, but the converse is not
claimed: the witness also contains a full associated topological reduction. -/
def Definition57ExactCertifiedOverlapOrderEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  Nonempty (Definition57ExactCertifiedOverlapSchedule
    truncated M ambient z0)

namespace Definition57ExactCertifiedOverlapSchedule

/-- The schedule's O-atom embedding is exactly the embedding stored by its
full associated topological reduction, restricted to the unique layer. -/
def overlapEmbedding
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0) :
    Definition57LayerOAtom M ↪
      OverlapOccurrenceOn epsilon
        (definition57ExactMoleculePartialTrajectory
          truncated M ambient z0)
        (associatedTransportTime M.molecule.data tau) where
  toFun atom := schedule.reduction.events.overlapEmbedding atom.1
  inj' := by
    intro first second heq
    apply Subtype.ext
    exact schedule.reduction.events.overlapEmbedding.injective heq

/-- The exact reduction event has the unordered particle pair displayed by
the two O-atom branches. -/
theorem pair_eq
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0)
    (atom : Definition57LayerOAtom M) :
    (schedule.overlapEmbedding atom).pair =
      definition57ExactOAtomParticlePair M atom :=
  schedule.event_pair_eq atom

/-- The full topological reduction orders event times along the transitive
parent relation, not merely along one parent edge. -/
theorem eventTime_lt_of_precedes
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0)
    {lower upper : M.molecule.data.incidence.Atom}
    (hprecedes : M.molecule.data.incidence.Precedes lower upper) :
    schedule.reduction.events.eventTime lower <
      schedule.reduction.events.eventTime upper := by
  induction hprecedes using Relation.TransGen.trans_induction_on with
  | single hparent => exact schedule.reduction.parent_time_order hparent
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

/-- `1_prec` is forced by the exact event times of the full topological
reduction.  Sharing a maximal ov-segment is the source guard, although the
stored parent-time law proves the stronger statement for every comparable
pair of atoms. -/
theorem ordered
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0) :
    Definition57OverlapOrderEvent M
      (fun atom ↦ (schedule.overlapEmbedding atom).time) := by
  intro first second hprecedes _hshare
  have htime := schedule.eventTime_lt_of_precedes hprecedes
  rw [schedule.reduction.events.overlap_time first.1,
    schedule.reduction.events.overlap_time second.1] at htime
  exact htime

/-- Each selected O-atom time lies in the exact elapsed one-layer window. -/
theorem overlapTime_mem_interval
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0)
    (atom : Definition57LayerOAtom M) :
    (schedule.overlapEmbedding atom).time ∈ Set.Icc 0 tau :=
  by
    simpa using (schedule.overlapEmbedding atom).time_mem_window

/-- The scheduled event touches the two exact maximal trajectory pieces that
represent the two serial branches through the O-atom.  This is the
segment-level condition missing from a particle-pair-only schedule. -/
theorem overlapTouches_exactBranchSegments
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0)
    (atom : Definition57LayerOAtom M) :
    let ports := M.molecule.data.incidence.bottomPortPair
      M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
    let firstSegment := M.molecule.data.incidence.maximalOvSegmentOf
      (M.molecule.data.incidence.portEdge ports.first)
    let secondSegment := M.molecule.data.incidence.maximalOvSegmentOf
      (M.molecule.data.incidence.portEdge ports.second)
    (schedule.reduction.segmentPieceEquiv firstSegment).1.TouchesOverlapOnSide
        .bottom (schedule.overlapEmbedding atom) ∧
      (schedule.reduction.segmentPieceEquiv secondSegment).1.TouchesOverlapOnSide
        .bottom (schedule.overlapEmbedding atom) := by
  dsimp only
  let ports := M.molecule.data.incidence.bottomPortPair
    M.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1
  constructor
  · apply schedule.reduction.overlap_incidence atom.1
      (M.molecule.data.incidence.maximalOvSegmentOf
        (M.molecule.data.incidence.portEdge ports.first)) .bottom
    exact ⟨M.molecule.data.incidence.portEdge ports.first,
      M.molecule.data.incidence.mem_maximalOvSegmentOf _,
      M.molecule.data.incidence.edgeAtAtomOnBottom_portEdge
        ports.first_mem⟩
  · apply schedule.reduction.overlap_incidence atom.1
      (M.molecule.data.incidence.maximalOvSegmentOf
        (M.molecule.data.incidence.portEdge ports.second)) .bottom
    exact ⟨M.molecule.data.incidence.portEdge ports.second,
      M.molecule.data.incidence.mem_maximalOvSegmentOf _,
      M.molecule.data.incidence.edgeAtAtomOnBottom_portEdge
        ports.second_mem⟩

/-- Each schedule entry is an actual overlap of exactly the two physical
particle branches encoded by its individual O-atom. -/
theorem overlapAt_branchParticlePair
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    {truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule}
    {M : Definition57OneLayerMolecule ell}
    {ambient : Definition57ExactAmbientRealization N M}
    {z0 : Definition51FullConfiguration d N}
    (schedule : Definition57ExactCertifiedOverlapSchedule
      truncated M ambient z0)
    (atom : Definition57LayerOAtom M) :
    OverlapAtUnorderedPair epsilon
      (definition57ExactMoleculePartialTrajectory
        truncated M ambient z0)
      (schedule.overlapEmbedding atom).time
      (definition57ExactOAtomParticlePair M atom) := by
  rw [← schedule.pair_eq atom]
  exact (schedule.overlapEmbedding atom).overlapAtUnorderedPair

end Definition57ExactCertifiedOverlapSchedule

/-! ## Exact carrier boundary for equation (5.10) -/

/-- The carrier data genuinely needed to interpret all three factors of
equation (5.10).  Cluster reconstruction and the ambient label realization
are explicit inputs.  For each multiplicity-free joined-pair index, a single
presentation supplies the two reconstructed Definition-5.3 edges. -/
structure Definition57ExactEquation510CarrierBoundary
    (N ell : ℕ) (M : Definition57OneLayerMolecule ell) where
  clusters : Definition57ExactClusterReconstructionFamily N ell M
  ambient : Definition57ExactAmbientRealization N M
  joinedPair : (pair : Definition57ExactJoinedClusterEdgePair M) →
    Definition57ExactJoinedPairCarrierRealization M clusters pair

/-- Name emphasizing that every non-derived construction in (5.10) is visible
in the certified boundary.  This is not a claim that the boundary is canonical
or independent of its all-O-deletion realization. -/
abbrev Definition57ExactEquation510SemanticBoundary :=
  Definition57ExactEquation510CarrierBoundary

namespace Definition57ExactEquation510CarrierBoundary

/-- A boundary supplies the advertised reconstruction-existence input for
every exact cluster, including clusters with no retained C-atom. -/
theorem cluster_isReconstructible
    {N ell : ℕ} {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (cluster : Definition57ExactCluster M.molecule) :
    Definition57ExactClusterIsReconstructible N M cluster :=
  ⟨boundary.clusters.molecule cluster,
    ⟨boundary.clusters.realizes cluster⟩⟩

end Definition57ExactEquation510CarrierBoundary

/-! ## Concrete Definition-5.3 factors for distinct joined pairs -/

/-- A concrete witness for one factor in the second product.  Its event is
literally Definition 5.3's edge interaction for the two reconstructed
cluster molecules.  Disjointness and both reduction witnesses remain in the
fixed interaction context, where Definition 5.3 requires them. -/
structure Definition57ExactJoinedPairInteractionWitness
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) where
  context : Definition57FixedInteractionContext truncated
    (boundary.clusters.molecule (boundary.joinedPair pair).first.1)
    (boundary.clusters.molecule (boundary.joinedPair pair).second.1) z0
  interaction : Definition53EdgeInteraction
    context.toDefinition53InteractionContext
    (boundary.joinedPair pair).firstEdge
    (boundary.joinedPair pair).secondEdge

/-- The concrete event in one distinct joined-pair factor. -/
def Definition57ExactJoinedPairInteractionEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) : Prop :=
  Nonempty (Definition57ExactJoinedPairInteractionWitness
    truncated M boundary z0 pair)

/-- The real-valued Definition-5.3 interaction factor for one distinct
unordered joined cluster-edge pair. -/
noncomputable def definition57ExactJoinedPairInteractionIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) : ℝ :=
  definition57PropositionIndicator
    (Definition57ExactJoinedPairInteractionEvent
      truncated M boundary z0 pair)

@[simp]
theorem definition57ExactJoinedPairInteractionIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N)
    (pair : Definition57ExactJoinedClusterEdgePair M) :
    definition57ExactJoinedPairInteractionIndicator
        truncated M boundary z0 pair = 1 ↔
      Definition57ExactJoinedPairInteractionEvent
        truncated M boundary z0 pair :=
  definition57PropositionIndicator_eq_one_iff _

/-! ## The boundary-relative product and its event characterization -/

/-- The complete certified event used for the right-hand side of equation
(5.10).
Its three conjuncts use, respectively, every exact deleted cluster, every
distinct multiplicity-free joined cluster-edge pair, and every individual
O-atom. -/
def Definition57ExactTruncatedMoleculeEvent
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : Prop :=
  (∀ cluster : Definition57ExactCluster M.molecule,
    Definition53TruncatedMoleculeEvent truncated
      (boundary.clusters.molecule cluster) z0) ∧
    (∀ pair : Definition57ExactJoinedClusterEdgePair M,
      Definition57ExactJoinedPairInteractionEvent
        truncated M boundary z0 pair) ∧
      Definition57ExactCertifiedOverlapOrderEvent
        truncated M boundary.ambient z0

/-- The finite boundary-certified product with the three carriers printed on
the right-hand side of equation (5.10).  Its order factor is the certified
refinement above; equality with the literal paper indicator remains open. -/
noncomputable def definition57ExactIndicatorProduct
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) : ℝ :=
  (∏ cluster : Definition57ExactCluster M.molecule,
    definition53TruncatedMoleculeIndicator truncated
      (boundary.clusters.molecule cluster) z0) *
    (∏ pair : Definition57ExactJoinedClusterEdgePair M,
      definition57ExactJoinedPairInteractionIndicator
        truncated M boundary z0 pair) *
    definition57PropositionIndicator
      (Definition57ExactCertifiedOverlapOrderEvent
        truncated M boundary.ambient z0)

/-- The certified-boundary indicator as a pointwise function of the ambient
initial configuration.  The boundary is an explicit argument because its
existence and uniqueness have not been proved.  This name does not assert the
missing converse for the certified order schedule. -/
noncomputable def definition57ExactTruncatedMoleculeIndicator
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Definition51FullConfiguration d N → ℝ :=
  fun z0 ↦ definition57ExactIndicatorProduct truncated M boundary z0

/-- Boundary-relative definitional factorization with the carriers of
equation (5.10), pointwise in the
initial configuration.  The second product has no O-atom multiplicity and no
same-cluster factor; the last factor quantifies over every O-atom through a
full topological-reduction schedule.  No boundary construction or boundary
independence theorem, and no equivalence between that schedule and the
literal `1_prec` factor, is asserted here. -/
theorem definition57Equation510AtCertifiedBoundary
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactTruncatedMoleculeIndicator
        truncated M boundary z0 =
      (∏ cluster : Definition57ExactCluster M.molecule,
        definition53TruncatedMoleculeIndicator truncated
          (boundary.clusters.molecule cluster) z0) *
      (∏ pair : Definition57ExactJoinedClusterEdgePair M,
        definition57ExactJoinedPairInteractionIndicator
          truncated M boundary z0 pair) *
      definition57PropositionIndicator
        (Definition57ExactCertifiedOverlapOrderEvent
          truncated M boundary.ambient z0) :=
  rfl

/-- The certified (5.10) product equals one precisely when every cluster event,
every distinct joined-pair interaction, and the individual-O-atom order
event all hold. -/
@[simp]
theorem definition57ExactTruncatedMoleculeIndicator_eq_one_iff
    {d N ell : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    {rule : Definition51ModifiedEvolutionRule d N epsilon}
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (z0 : Definition51FullConfiguration d N) :
    definition57ExactTruncatedMoleculeIndicator
        truncated M boundary z0 = 1 ↔
      Definition57ExactTruncatedMoleculeEvent
        truncated M boundary z0 := by
  classical
  constructor
  · intro hone
    have hclusters : ∀ cluster : Definition57ExactCluster M.molecule,
        Definition53TruncatedMoleculeEvent truncated
          (boundary.clusters.molecule cluster) z0 := by
      intro cluster
      by_contra hcluster
      have hzero :
          (∏ current : Definition57ExactCluster M.molecule,
            definition53TruncatedMoleculeIndicator truncated
              (boundary.clusters.molecule current) z0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ cluster)
        exact (definition53TruncatedMoleculeIndicator_eq_zero_iff
          truncated (boundary.clusters.molecule cluster) z0).2 hcluster
      rw [definition57ExactTruncatedMoleculeIndicator,
        definition57ExactIndicatorProduct, hzero] at hone
      norm_num at hone
    have hpairs : ∀ pair : Definition57ExactJoinedClusterEdgePair M,
        Definition57ExactJoinedPairInteractionEvent
          truncated M boundary z0 pair := by
      intro pair
      by_contra hpair
      have hzero :
          (∏ current : Definition57ExactJoinedClusterEdgePair M,
            definition57ExactJoinedPairInteractionIndicator
              truncated M boundary z0 current) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ pair)
        simp [definition57ExactJoinedPairInteractionIndicator,
          definition57PropositionIndicator, hpair]
      rw [definition57ExactTruncatedMoleculeIndicator,
        definition57ExactIndicatorProduct, hzero] at hone
      norm_num at hone
    have horder : Definition57ExactCertifiedOverlapOrderEvent
        truncated M boundary.ambient z0 := by
      by_contra hnot
      simp [definition57ExactTruncatedMoleculeIndicator,
        definition57ExactIndicatorProduct,
        definition57PropositionIndicator, hnot] at hone
    exact ⟨hclusters, hpairs, horder⟩
  · rintro ⟨hclusters, hpairs, horder⟩
    have hclusterProduct :
        (∏ cluster : Definition57ExactCluster M.molecule,
          definition53TruncatedMoleculeIndicator truncated
            (boundary.clusters.molecule cluster) z0) = 1 := by
      apply Finset.prod_eq_one
      intro cluster _
      exact (definition53TruncatedMoleculeIndicator_eq_one_iff
        truncated (boundary.clusters.molecule cluster) z0).2
          (hclusters cluster)
    have hpairProduct :
        (∏ pair : Definition57ExactJoinedClusterEdgePair M,
          definition57ExactJoinedPairInteractionIndicator
            truncated M boundary z0 pair) = 1 := by
      apply Finset.prod_eq_one
      intro pair _
      exact (definition57ExactJoinedPairInteractionIndicator_eq_one_iff
        truncated M boundary z0 pair).2 (hpairs pair)
    rw [definition57ExactTruncatedMoleculeIndicator,
      definition57ExactIndicatorProduct, hclusterProduct, hpairProduct]
    simpa using (definition57PropositionIndicator_eq_one_iff _).2 horder

end

end Boltzmann.HardSphere
