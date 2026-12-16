module

public import Boltzmann.HardSphere.ExactPenroseEquation510ClusterEdgeTransport
public import Boltzmann.HardSphere.ExactPenroseEquation510UniformFactorNaturality
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism

/-!
# Joined cluster-edge pair transport under exact incidence renaming

This file completes the joined-pair half of the uniform equation-(5.10)
index transport.  A raw incidence isomorphism between the incidences of two
one-layer molecules transports layer O-atoms, bottom-branch port pairs, and
the O-atom cluster-edge pair, and therefore the multiplicity-free joined
cluster-edge pair carrier of the second equation-(5.10) product.

With this transport the `pairEquiv` field of the uniform factor coherence
boundary no longer needs to be supplied as data: the derived constructor
`ofDerivedPairEquiv` consumes only the three factor-kind covariance laws.
Those remaining laws still relate the per-molecule carrier boundaries
chosen at two different molecules and stay open.

Everything proved here is boundary-free.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

variable {ell : ℕ} {source target : Definition57OneLayerMolecule ell}

/-! ## Dependent-pair extensionality and pointwise inverses -/

/-- Two cluster-owned post-deletion edges agree once their owners and raw
C-skeleton edges agree. -/
theorem definition57ExactClusterEdge_ext
    {M : Definition57OneLayerMolecule ell}
    {x y : Definition57ExactClusterEdge M}
    (howner : x.1 = y.1) (hedge : x.2.1 = y.2.1) : x = y := by
  obtain ⟨xc, xe⟩ := x
  obtain ⟨yc, ye⟩ := y
  cases howner
  exact congrArg (Sigma.mk xc) (Subtype.ext hedge)

/-- The cluster-owned edge transport of the inverse renaming is pointwise
inverse to the transport of the renaming. -/
theorem definition57ExactClusterEdgeEquiv_symm_apply_apply
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (edge : Definition57ExactClusterEdge source) :
    definition57ExactClusterEdgeEquiv iso.symm
        (definition57ExactClusterEdgeEquiv iso edge) = edge := by
  refine definition57ExactClusterEdge_ext ?_ ?_
  · show iso.symm.deletedClusterEquiv (iso.deletedClusterEquiv edge.1) =
      edge.1
    rw [definition57Exact_symm_deletedClusterEquiv
      (source := source) (target := target) iso]
    exact Equiv.symm_apply_apply _ _
  · show iso.symm.cSkeletonEdgeEquiv (iso.cSkeletonEdgeEquiv edge.2.1) =
      edge.2.1
    rw [definition57Exact_symm_cSkeletonEdgeEquiv
      (source := source) (target := target) iso]
    exact Equiv.symm_apply_apply _ _

/-! ## Layer O-atom transport on one-layer molecules -/

/-- On one-layer molecules every raw O-atom is a layer O-atom, so the layer
O-atom carriers transport along the raw O-atom equivalence. -/
def definition57ExactLayerOAtomEquiv
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence) :
    Definition57LayerOAtom source ≃ Definition57LayerOAtom target :=
  source.oAtomEquiv.symm.trans (iso.oAtomEquiv.trans target.oAtomEquiv)

@[simp]
theorem definition57ExactLayerOAtomEquiv_val
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (atom : Definition57LayerOAtom source) :
    (definition57ExactLayerOAtomEquiv iso atom).1.1 =
      iso.atomEquiv atom.1.1 :=
  rfl

/-! ## Bottom-branch port transport -/

/-- Bottom-port membership transports along an exact incidence renaming. -/
theorem definition57Exact_mem_bottomPortsAt_map
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (atom : source.molecule.data.incidence.Atom)
    (port : source.molecule.data.incidence.Port) :
    iso.portEquiv port ∈
        target.molecule.data.incidence.bottomPortsAt (iso.atomEquiv atom) ↔
      port ∈ source.molecule.data.incidence.bottomPortsAt atom := by
  simp only [RawIncidence.bottomPortsAt, RawIncidence.portsAtAtomOnSide,
    Finset.mem_filter, iso.portAtom_map, iso.portSide_map]
  constructor
  · rintro ⟨-, hatom, hside⟩
    exact ⟨Finset.mem_univ _, iso.atomEquiv.injective hatom, hside⟩
  · rintro ⟨-, hatom, hside⟩
    exact ⟨Finset.mem_univ _, congrArg iso.atomEquiv hatom, hside⟩

/-- Transport of an exhibited bottom-branch port pair. -/
def definition57ExactMapBottomPortPair
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    {atom : source.molecule.data.incidence.Atom}
    (pair : source.molecule.data.incidence.BottomPortPair atom) :
    target.molecule.data.incidence.BottomPortPair (iso.atomEquiv atom) where
  first := iso.portEquiv pair.first
  second := iso.portEquiv pair.second
  first_ne_second h :=
    pair.first_ne_second (iso.portEquiv.injective h)
  exact_ports := by
    ext port
    constructor
    · intro hmem
      have hpulled :
          iso.portEquiv.symm port ∈
            source.molecule.data.incidence.bottomPortsAt atom := by
        have hiff := definition57Exact_mem_bottomPortsAt_map iso atom
          (iso.portEquiv.symm port)
        rw [Equiv.apply_symm_apply] at hiff
        exact hiff.mp hmem
      rcases pair.eq_first_or_eq_second hpulled with hfirst | hsecond
      · have : port = iso.portEquiv pair.first := by
          rw [← hfirst, Equiv.apply_symm_apply]
        simp [this]
      · have : port = iso.portEquiv pair.second := by
          rw [← hsecond, Equiv.apply_symm_apply]
        simp [this]
    · intro hmem
      rcases Finset.mem_insert.mp hmem with hfirst | hsecond
      · rw [hfirst]
        exact (definition57Exact_mem_bottomPortsAt_map iso atom
          pair.first).mpr pair.first_mem
      · rw [Finset.mem_singleton.mp hsecond]
        exact (definition57Exact_mem_bottomPortsAt_map iso atom
          pair.second).mpr pair.second_mem

/-! ## Naturality of the O-atom cluster-edge pair -/

/-- Selecting the cluster-owned edge of a bottom port commutes with
transport. -/
theorem definition57ExactClusterEdgeOfBottomPort_map
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (port : source.molecule.data.incidence.Port) :
    definition57ExactClusterEdgeEquiv iso
        (definition57ExactClusterEdgeOfBottomPort source port) =
      definition57ExactClusterEdgeOfBottomPort target
        (iso.portEquiv port) := by
  unfold definition57ExactClusterEdgeOfBottomPort
  rw [definition57ExactClusterEdgeEquiv_ofRawEdge, iso.portEdge_map]

/-- The unordered cluster-owned edge pair cut by a layer O-atom transports
along an exact incidence renaming. -/
theorem definition57ExactOAtomClusterEdgePair_map_iso
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    (atom : Definition57LayerOAtom source) :
    definition57ExactOAtomClusterEdgePair target
        (definition57ExactLayerOAtomEquiv iso atom) =
      Sym2.map (definition57ExactClusterEdgeEquiv iso)
        (definition57ExactOAtomClusterEdgePair source atom) := by
  have hchoice :=
    Boltzmann.Molecule.RawIncidence.BottomPortPair.sym2_eq
      (target.molecule.data.incidence.bottomPortPair
        target.molecule.wellFormed.atomsHaveTwoBottomPorts
        (iso.atomEquiv atom.1.1))
      (definition57ExactMapBottomPortPair iso
        (source.molecule.data.incidence.bottomPortPair
          source.molecule.wellFormed.atomsHaveTwoBottomPorts atom.1.1))
  show Sym2.mk
      (definition57ExactClusterEdgeOfBottomPort target
        (target.molecule.data.incidence.bottomPortPair
          target.molecule.wellFormed.atomsHaveTwoBottomPorts
          (iso.atomEquiv atom.1.1)).first)
      (definition57ExactClusterEdgeOfBottomPort target
        (target.molecule.data.incidence.bottomPortPair
          target.molecule.wellFormed.atomsHaveTwoBottomPorts
          (iso.atomEquiv atom.1.1)).second) =
    Sym2.map (definition57ExactClusterEdgeEquiv iso)
      (Sym2.mk
        (definition57ExactClusterEdgeOfBottomPort source
          (source.molecule.data.incidence.bottomPortPair
            source.molecule.wellFormed.atomsHaveTwoBottomPorts
            atom.1.1).first)
        (definition57ExactClusterEdgeOfBottomPort source
          (source.molecule.data.incidence.bottomPortPair
            source.molecule.wellFormed.atomsHaveTwoBottomPorts
            atom.1.1).second))
  rw [Sym2.map_mk, definition57ExactClusterEdgeOfBottomPort_map,
    definition57ExactClusterEdgeOfBottomPort_map,
    ← Sym2.map_mk (definition57ExactClusterEdgeOfBottomPort target),
    ← Sym2.map_mk (definition57ExactClusterEdgeOfBottomPort target),
    hchoice]
  rfl

/-! ## Joined-pair property transport and the pair equivalence -/

/-- The joined-pair membership property transports along an exact incidence
renaming. -/
theorem definition57ExactJoinedClusterEdgePairProperty_map
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence)
    {pair : Sym2 (Definition57ExactClusterEdge source)}
    (h : Definition57ExactJoinedClusterEdgePairProperty source pair) :
    Definition57ExactJoinedClusterEdgePairProperty target
      (Sym2.map (definition57ExactClusterEdgeEquiv iso) pair) := by
  obtain ⟨⟨first, second, hne, rfl⟩, atom, hatom⟩ := h
  refine ⟨⟨definition57ExactClusterEdgeEquiv iso first,
    definition57ExactClusterEdgeEquiv iso second, ?_, by
      rw [Sym2.map_mk]⟩,
    definition57ExactLayerOAtomEquiv iso atom, ?_⟩
  · intro hown
    apply hne
    have hfirst := definition57ExactClusterEdgeEquiv_fst iso first
    have hsecond := definition57ExactClusterEdgeEquiv_fst iso second
    rw [hfirst, hsecond] at hown
    exact iso.deletedClusterEquiv.injective hown
  · show definition57ExactOAtomClusterEdgePair target
        (definition57ExactLayerOAtomEquiv iso atom) =
      Sym2.map (definition57ExactClusterEdgeEquiv iso) (Sym2.mk first second)
    rw [definition57ExactOAtomClusterEdgePair_map_iso, hatom]

/-- Exact transport of the multiplicity-free joined cluster-edge pair
carrier. -/
def definition57ExactJoinedClusterEdgePairEquiv
    (iso : RawIncidenceIso source.molecule.data.incidence
      target.molecule.data.incidence) :
    Definition57ExactJoinedClusterEdgePair source ≃
      Definition57ExactJoinedClusterEdgePair target where
  toFun pair :=
    ⟨Sym2.map (definition57ExactClusterEdgeEquiv iso) pair.1,
      definition57ExactJoinedClusterEdgePairProperty_map iso pair.2⟩
  invFun pair :=
    ⟨Sym2.map (definition57ExactClusterEdgeEquiv iso.symm) pair.1,
      definition57ExactJoinedClusterEdgePairProperty_map iso.symm pair.2⟩
  left_inv pair := by
    refine Subtype.ext ?_
    show Sym2.map (definition57ExactClusterEdgeEquiv iso.symm)
        (Sym2.map (definition57ExactClusterEdgeEquiv iso) pair.1) = pair.1
    rw [Sym2.map_map]
    have hcomp :
        ((definition57ExactClusterEdgeEquiv iso.symm : _ → _) ∘
          (definition57ExactClusterEdgeEquiv iso : _ → _)) = id :=
      funext fun edge =>
        definition57ExactClusterEdgeEquiv_symm_apply_apply iso edge
    rw [hcomp, Sym2.map_id]
    rfl
  right_inv pair := by
    refine Subtype.ext ?_
    show Sym2.map (definition57ExactClusterEdgeEquiv iso)
        (Sym2.map (definition57ExactClusterEdgeEquiv iso.symm) pair.1) =
      pair.1
    rw [Sym2.map_map]
    have hcomp :
        ((definition57ExactClusterEdgeEquiv iso : _ → _) ∘
          (definition57ExactClusterEdgeEquiv iso.symm : _ → _)) = id :=
      funext fun edge =>
        definition57ExactClusterEdgeEquiv_symm_apply_apply iso.symm edge
    rw [hcomp, Sym2.map_id]
    rfl

/-! ## The derived coherence constructor -/

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Build the uniform factor coherence boundary from the three factor-kind
covariance laws alone: the joined-pair index transport is now the derived
equivalence, not supplied data.  The covariance laws still relate the
per-molecule carrier boundaries chosen at two molecules and remain open
obligations. -/
def Definition57ExactEquation510UniformFactorCoherenceBoundary.ofDerivedPairEquiv
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (family : Definition57ExactEquation510UniformCarrierBoundaryFamily N ell)
    (cluster_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (cluster : Definition57ExactCluster source.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor target
          (Sum.inl
            (definition57ExactEquation510UniformClusterEquiv
              relabeling cluster)) targetZ =
        (definition57ExactEquation510UniformTruncatedFactorFamily
            truncated family).factor source (Sum.inl cluster)
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (pair_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (pair : Definition57ExactJoinedClusterEdgePair source)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor target
          (Sum.inr (Sum.inl
            (definition57ExactJoinedClusterEdgePairEquiv
              relabeling.dataIso.incidenceIso pair))) targetZ =
        (definition57ExactEquation510UniformTruncatedFactorFamily
            truncated family).factor source (Sum.inr (Sum.inl pair))
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ))
    (order_covariant : ∀
      (source target : Definition57OneLayerMolecule ell)
      (relabeling : Definition57OrderPreservingNonrootRelabeling
        source.molecule target.molecule)
      (targetZ : Boltzmann.Configuration d
        target.molecule.data.incidence.lineCount),
      (definition57ExactEquation510UniformTruncatedFactorFamily
          truncated family).factor target (Sum.inr (Sum.inr Unit.unit))
          targetZ =
        (definition57ExactEquation510UniformTruncatedFactorFamily
            truncated family).factor source (Sum.inr (Sum.inr Unit.unit))
          (definition57MoleculeDataIsoConfigurationEquiv (d := d)
            relabeling.dataIso targetZ)) :
    Definition57ExactEquation510UniformFactorCoherenceBoundary
      truncated family where
  pairEquiv _ _ relabeling :=
    definition57ExactJoinedClusterEdgePairEquiv
      relabeling.dataIso.incidenceIso
  cluster_covariant := cluster_covariant
  pair_covariant := pair_covariant
  order_covariant := order_covariant

end

end Boltzmann.HardSphere
