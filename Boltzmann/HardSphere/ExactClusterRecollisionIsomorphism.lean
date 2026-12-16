module

public import Boltzmann.HardSphere.ExactClusterRestrictionRecollisionBridge
public import Boltzmann.Molecule.ExactClusterIsomorphism
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Exact-cluster recollision transport under carrier isomorphism

An exact incidence renaming preserves the all-O-deleted C-skeleton, not
merely its cardinalities.  This file constructs equivalences of retained
C-atoms, maximal ov-segments, and literal bond identities, proves that the
two oriented endpoint slots commute, and packages the result as an
isomorphism of finite undirected multigraphs.  Consequently loops and
parallel bonds remain literal and Definition 5.7's recollision number is
invariant.

The graph construction depends only on `RawIncidenceIso`.  The final
corollaries specialize it to `PhysicalLabeledMoleculeIso`; preservation of
physical labels is stronger than needed for recollision transport but is
the relation used by the corrected Section-5 carriers.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics
open Boltzmann.HardSphere

noncomputable section

namespace RawIncidenceIso

variable {source target : RawIncidence}

/-! ## Retained atoms and maximal ov-segments -/

/-- Exact incidence renaming restricts to an equivalence of retained
C-atoms. -/
def cAtomEquiv (iso : RawIncidenceIso source target) :
    source.CAtom ≃ target.CAtom where
  toFun atom := ⟨iso.atomEquiv atom.1,
    (iso.atomKind_map atom.1).trans atom.2⟩
  invFun atom := ⟨iso.atomEquiv.symm atom.1, by
    have hmap := iso.atomKind_map (iso.atomEquiv.symm atom.1)
    rw [iso.atomEquiv.apply_symm_apply] at hmap
    exact hmap.symm.trans atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    exact iso.atomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact iso.atomEquiv.apply_symm_apply atom.1

@[simp]
theorem cAtomEquiv_val (iso : RawIncidenceIso source target)
    (atom : source.CAtom) :
    (iso.cAtomEquiv atom).1 = iso.atomEquiv atom.1 :=
  rfl

/-- Maximal-ov-segment connectivity is preserved by exact incidence
renaming. -/
theorem sameMaximalOvSegment_map (iso : RawIncidenceIso source target)
    {first second : source.Edge}
    (hsame : source.SameMaximalOvSegment first second) :
    target.SameMaximalOvSegment
      (iso.edgeEquiv first) (iso.edgeEquiv second) := by
  induction hsame with
  | refl => exact target.sameMaximalOvSegment_refl _
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih
        (iso.oSerialAdjacent_map hstep)

/-- Maximal-ov-segment connectivity is preserved and reflected. -/
theorem sameMaximalOvSegment_iff (iso : RawIncidenceIso source target)
    (first second : source.Edge) :
    target.SameMaximalOvSegment
        (iso.edgeEquiv first) (iso.edgeEquiv second) ↔
      source.SameMaximalOvSegment first second := by
  constructor
  · intro hsame
    have hpulled := iso.symm.sameMaximalOvSegment_map hsame
    simpa [RawIncidenceIso.symm] using hpulled
  · exact iso.sameMaximalOvSegment_map

/-- Mapping every edge in a maximal-ov-segment class gives exactly the
corresponding target class. -/
theorem maximalOvSegmentEdges_map (iso : RawIncidenceIso source target)
    (edge : source.Edge) :
    Finset.map iso.edgeEquiv.toEmbedding
        (source.maximalOvSegmentEdges edge) =
      target.maximalOvSegmentEdges (iso.edgeEquiv edge) := by
  ext targetEdge
  rw [target.mem_maximalOvSegmentEdges]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨sourceEdge, hsource, rfl⟩
    exact (iso.sameMaximalOvSegment_iff edge sourceEdge).mpr
      ((source.mem_maximalOvSegmentEdges edge sourceEdge).mp hsource)
  · intro htarget
    let sourceEdge := iso.edgeEquiv.symm targetEdge
    refine ⟨sourceEdge, ?_, iso.edgeEquiv.apply_symm_apply targetEdge⟩
    rw [source.mem_maximalOvSegmentEdges]
    have hpulled := (iso.sameMaximalOvSegment_iff edge sourceEdge).mp (by
      simpa [sourceEdge] using htarget)
    exact hpulled

/-- Exact equivalence of maximal ov-segment identities.  Its underlying
finite set is the literal image of the source finite set. -/
def cSkeletonEdgeEquiv (iso : RawIncidenceIso source target) :
    source.CSkeletonEdge ≃ target.CSkeletonEdge where
  toFun segment := ⟨Finset.map iso.edgeEquiv.toEmbedding segment.1, by
    rw [target.mem_maximalOvSegments]
    rcases (source.mem_maximalOvSegments segment.1).mp segment.2 with
      ⟨edge, hedge⟩
    refine ⟨iso.edgeEquiv edge, ?_⟩
    rw [← iso.maximalOvSegmentEdges_map, hedge]⟩
  invFun segment := ⟨Finset.map iso.edgeEquiv.symm.toEmbedding segment.1, by
    rw [source.mem_maximalOvSegments]
    rcases (target.mem_maximalOvSegments segment.1).mp segment.2 with
      ⟨edge, hedge⟩
    refine ⟨iso.edgeEquiv.symm edge, ?_⟩
    calc
      source.maximalOvSegmentEdges (iso.edgeEquiv.symm edge) =
          Finset.map iso.edgeEquiv.symm.toEmbedding
            (target.maximalOvSegmentEdges edge) := by
        simpa [RawIncidenceIso.symm] using
          (iso.symm.maximalOvSegmentEdges_map edge).symm
      _ = Finset.map iso.edgeEquiv.symm.toEmbedding segment.1 :=
        congrArg (Finset.map iso.edgeEquiv.symm.toEmbedding) hedge⟩
  left_inv segment := by
    apply Subtype.ext
    ext edge
    simp
  right_inv segment := by
    apply Subtype.ext
    ext edge
    simp

@[simp]
theorem mem_cSkeletonEdgeEquiv_iff
    (iso : RawIncidenceIso source target)
    (segment : source.CSkeletonEdge) (edge : source.Edge) :
    iso.edgeEquiv edge ∈ (iso.cSkeletonEdgeEquiv segment).1 ↔
      edge ∈ segment.1 := by
  simp [cSkeletonEdgeEquiv]

@[simp]
theorem cSkeletonEdgeEquiv_maximalOvSegmentOf
    (iso : RawIncidenceIso source target) (edge : source.Edge) :
    iso.cSkeletonEdgeEquiv (source.maximalOvSegmentOf edge) =
      target.maximalOvSegmentOf (iso.edgeEquiv edge) := by
  apply Subtype.ext
  exact iso.maximalOvSegmentEdges_map edge

/-! ## Oriented boundary slots and bond identities -/

/-- A retained C-atom occupies the target lower boundary slot exactly when
its preimage occupies the source lower boundary slot.  The proof does not
assume that the classically selected oriented representatives are
definitionally equal; it uses their exact maximal-segment carriers and the
uniqueness of a C-incidence in the lower slot. -/
theorem mem_lowerBoundary_map_iff
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (segment : source.CSkeletonEdge) (atom : source.CAtom) :
    iso.cAtomEquiv atom ∈ target.cAtomsAtEdgeSide
        (target.orientedCSkeletonEdge htarget
          (iso.cSkeletonEdgeEquiv segment)).firstEdge .top ↔
      atom ∈ source.cAtomsAtEdgeSide
        (source.orientedCSkeletonEdge hsource segment).firstEdge .top := by
  let sourceOriented := source.orientedCSkeletonEdge hsource segment
  let targetOriented := target.orientedCSkeletonEdge htarget
    (iso.cSkeletonEdgeEquiv segment)
  rw [source.mem_cAtomsAtEdgeSide, target.mem_cAtomsAtEdgeSide]
  constructor
  · intro htargetIncidence
    have htargetFirst : targetOriented.firstEdge ∈
        (iso.cSkeletonEdgeEquiv segment).1 := by
      have : targetOriented.firstEdge ∈ targetOriented.edges.toFinset := by
        simpa using targetOriented.firstEdge_mem
      simpa [targetOriented,
        target.orientedCSkeletonEdge_toFinset htarget
          (iso.cSkeletonEdgeEquiv segment)] using this
    let sourceEdge := iso.edgeEquiv.symm targetOriented.firstEdge
    have hsourceEdge : sourceEdge ∈ segment.1 := by
      apply (iso.mem_cSkeletonEdgeEquiv_iff segment sourceEdge).mp
      simpa [sourceEdge] using htargetFirst
    have hsourceIncidence : source.EdgeAtAtomOnSide atom.1 .top sourceEdge :=
      (iso.edgeAtAtomOnSide_iff atom.1 .top sourceEdge).mp (by
        simpa [sourceEdge] using htargetIncidence)
    have hsourceEdgeOriented : sourceEdge ∈ sourceOriented.edges := by
      have : sourceEdge ∈ sourceOriented.edges.toFinset := by
        simpa [sourceOriented,
          source.orientedCSkeletonEdge_toFinset hsource segment]
          using hsourceEdge
      simpa using this
    have hedgeFirst := sourceOriented.eq_firstEdge_of_cAtom_top_incidence
      hsource atom hsourceEdgeOriented hsourceIncidence
    simpa [hedgeFirst] using hsourceIncidence
  · intro hsourceIncidence
    have hsourceFirst : sourceOriented.firstEdge ∈ segment.1 := by
      have : sourceOriented.firstEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.firstEdge_mem
      simpa [sourceOriented,
        source.orientedCSkeletonEdge_toFinset hsource segment] using this
    let targetEdge := iso.edgeEquiv sourceOriented.firstEdge
    have htargetEdge : targetEdge ∈
        (iso.cSkeletonEdgeEquiv segment).1 := by
      exact (iso.mem_cSkeletonEdgeEquiv_iff segment
        sourceOriented.firstEdge).mpr hsourceFirst
    have htargetIncidence : target.EdgeAtAtomOnSide
        (iso.cAtomEquiv atom).1 .top targetEdge := by
      exact iso.edgeAtAtomOnSide hsourceIncidence
    have htargetEdgeOriented : targetEdge ∈ targetOriented.edges := by
      have : targetEdge ∈ targetOriented.edges.toFinset := by
        simpa [targetOriented,
          target.orientedCSkeletonEdge_toFinset htarget
            (iso.cSkeletonEdgeEquiv segment)] using htargetEdge
      simpa using this
    have hedgeFirst := targetOriented.eq_firstEdge_of_cAtom_top_incidence
      htarget (iso.cAtomEquiv atom) htargetEdgeOriented htargetIncidence
    simpa [hedgeFirst] using htargetIncidence

/-- A retained C-atom occupies the target upper boundary slot exactly when
its preimage occupies the source upper boundary slot. -/
theorem mem_upperBoundary_map_iff
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (segment : source.CSkeletonEdge) (atom : source.CAtom) :
    iso.cAtomEquiv atom ∈ target.cAtomsAtEdgeSide
        (target.orientedCSkeletonEdge htarget
          (iso.cSkeletonEdgeEquiv segment)).lastEdge .bottom ↔
      atom ∈ source.cAtomsAtEdgeSide
        (source.orientedCSkeletonEdge hsource segment).lastEdge .bottom := by
  let sourceOriented := source.orientedCSkeletonEdge hsource segment
  let targetOriented := target.orientedCSkeletonEdge htarget
    (iso.cSkeletonEdgeEquiv segment)
  rw [source.mem_cAtomsAtEdgeSide, target.mem_cAtomsAtEdgeSide]
  constructor
  · intro htargetIncidence
    have htargetLast : targetOriented.lastEdge ∈
        (iso.cSkeletonEdgeEquiv segment).1 := by
      have : targetOriented.lastEdge ∈ targetOriented.edges.toFinset := by
        simpa using targetOriented.lastEdge_mem
      simpa [targetOriented,
        target.orientedCSkeletonEdge_toFinset htarget
          (iso.cSkeletonEdgeEquiv segment)] using this
    let sourceEdge := iso.edgeEquiv.symm targetOriented.lastEdge
    have hsourceEdge : sourceEdge ∈ segment.1 := by
      apply (iso.mem_cSkeletonEdgeEquiv_iff segment sourceEdge).mp
      simpa [sourceEdge] using htargetLast
    have hsourceIncidence : source.EdgeAtAtomOnSide atom.1 .bottom sourceEdge :=
      (iso.edgeAtAtomOnSide_iff atom.1 .bottom sourceEdge).mp (by
        simpa [sourceEdge] using htargetIncidence)
    have hsourceEdgeOriented : sourceEdge ∈ sourceOriented.edges := by
      have : sourceEdge ∈ sourceOriented.edges.toFinset := by
        simpa [sourceOriented,
          source.orientedCSkeletonEdge_toFinset hsource segment]
          using hsourceEdge
      simpa using this
    have hedgeLast := sourceOriented.eq_lastEdge_of_cAtom_bottom_incidence
      hsource atom hsourceEdgeOriented hsourceIncidence
    simpa [hedgeLast] using hsourceIncidence
  · intro hsourceIncidence
    have hsourceLast : sourceOriented.lastEdge ∈ segment.1 := by
      have : sourceOriented.lastEdge ∈ sourceOriented.edges.toFinset := by
        simpa using sourceOriented.lastEdge_mem
      simpa [sourceOriented,
        source.orientedCSkeletonEdge_toFinset hsource segment] using this
    let targetEdge := iso.edgeEquiv sourceOriented.lastEdge
    have htargetEdge : targetEdge ∈
        (iso.cSkeletonEdgeEquiv segment).1 := by
      exact (iso.mem_cSkeletonEdgeEquiv_iff segment
        sourceOriented.lastEdge).mpr hsourceLast
    have htargetIncidence : target.EdgeAtAtomOnSide
        (iso.cAtomEquiv atom).1 .bottom targetEdge := by
      exact iso.edgeAtAtomOnSide hsourceIncidence
    have htargetEdgeOriented : targetEdge ∈ targetOriented.edges := by
      have : targetEdge ∈ targetOriented.edges.toFinset := by
        simpa [targetOriented,
          target.orientedCSkeletonEdge_toFinset htarget
            (iso.cSkeletonEdgeEquiv segment)] using htargetEdge
      simpa using this
    have hedgeLast := targetOriented.eq_lastEdge_of_cAtom_bottom_incidence
      htarget (iso.cAtomEquiv atom) htargetEdgeOriented htargetIncidence
    simpa [hedgeLast] using htargetIncidence

/-- The lower endpoint-slot carrier of one maximal ov-segment. -/
abbrev CSkeletonLowerCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :=
  {atom : M.CAtom // atom ∈ M.cAtomsAtEdgeSide
    (M.orientedCSkeletonEdge hpath segment).firstEdge .top}

/-- The upper endpoint-slot carrier of one maximal ov-segment. -/
abbrev CSkeletonUpperCAtom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (segment : M.CSkeletonEdge) :=
  {atom : M.CAtom // atom ∈ M.cAtomsAtEdgeSide
    (M.orientedCSkeletonEdge hpath segment).lastEdge .bottom}

/-- Exact equivalence of lower endpoint-slot carriers. -/
def cSkeletonLowerCAtomEquiv
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (segment : source.CSkeletonEdge) :
    CSkeletonLowerCAtom source hsource segment ≃
      CSkeletonLowerCAtom target htarget
        (iso.cSkeletonEdgeEquiv segment) where
  toFun atom := ⟨iso.cAtomEquiv atom.1,
    (iso.mem_lowerBoundary_map_iff hsource htarget segment atom.1).mpr atom.2⟩
  invFun atom := ⟨iso.cAtomEquiv.symm atom.1, by
    apply (iso.mem_lowerBoundary_map_iff hsource htarget segment
      (iso.cAtomEquiv.symm atom.1)).mp
    rw [iso.cAtomEquiv.apply_symm_apply]
    exact atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    exact iso.cAtomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact iso.cAtomEquiv.apply_symm_apply atom.1

/-- Exact equivalence of upper endpoint-slot carriers. -/
def cSkeletonUpperCAtomEquiv
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (segment : source.CSkeletonEdge) :
    CSkeletonUpperCAtom source hsource segment ≃
      CSkeletonUpperCAtom target htarget
        (iso.cSkeletonEdgeEquiv segment) where
  toFun atom := ⟨iso.cAtomEquiv atom.1,
    (iso.mem_upperBoundary_map_iff hsource htarget segment atom.1).mpr atom.2⟩
  invFun atom := ⟨iso.cAtomEquiv.symm atom.1, by
    apply (iso.mem_upperBoundary_map_iff hsource htarget segment
      (iso.cAtomEquiv.symm atom.1)).mp
    rw [iso.cAtomEquiv.apply_symm_apply]
    exact atom.2⟩
  left_inv atom := by
    apply Subtype.ext
    exact iso.cAtomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact iso.cAtomEquiv.apply_symm_apply atom.1

/-- The two oriented endpoint-slot counts are invariant under incidence
renaming.  The slots remain separate when both name the same C-atom. -/
theorem cSkeletonEndpointSlotNumber_map
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (segment : source.CSkeletonEdge) :
    target.cSkeletonEndpointSlotNumber htarget
        (iso.cSkeletonEdgeEquiv segment) =
      source.cSkeletonEndpointSlotNumber hsource segment := by
  change
    (target.cAtomsAtEdgeSide
        (target.orientedCSkeletonEdge htarget
          (iso.cSkeletonEdgeEquiv segment)).firstEdge .top).card +
      (target.cAtomsAtEdgeSide
        (target.orientedCSkeletonEdge htarget
          (iso.cSkeletonEdgeEquiv segment)).lastEdge .bottom).card =
    (source.cAtomsAtEdgeSide
        (source.orientedCSkeletonEdge hsource segment).firstEdge .top).card +
      (source.cAtomsAtEdgeSide
        (source.orientedCSkeletonEdge hsource segment).lastEdge .bottom).card
  apply congrArg₂ Nat.add
  · calc
      _ = Fintype.card (CSkeletonLowerCAtom target htarget
          (iso.cSkeletonEdgeEquiv segment)) := (Fintype.card_coe _).symm
      _ = Fintype.card (CSkeletonLowerCAtom source hsource segment) :=
        Fintype.card_congr
          (iso.cSkeletonLowerCAtomEquiv hsource htarget segment).symm
      _ = _ := Fintype.card_coe _
  · calc
      _ = Fintype.card (CSkeletonUpperCAtom target htarget
          (iso.cSkeletonEdgeEquiv segment)) := (Fintype.card_coe _).symm
      _ = Fintype.card (CSkeletonUpperCAtom source hsource segment) :=
        Fintype.card_congr
          (iso.cSkeletonUpperCAtomEquiv hsource htarget segment).symm
      _ = _ := Fintype.card_coe _

/-- Post-deletion C-skeleton edge form is invariant under exact incidence
renaming. -/
theorem cSkeletonEdgeForm_map
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (segment : source.CSkeletonEdge) :
    target.cSkeletonEdgeForm htarget (iso.cSkeletonEdgeEquiv segment) =
      source.cSkeletonEdgeForm hsource segment := by
  unfold RawIncidence.cSkeletonEdgeForm
  rw [iso.cSkeletonEndpointSlotNumber_map hsource htarget segment]

/-- Exact equivalence of literal post-deletion bond identities.  It maps
maximal ov-segments rather than endpoint pairs, so parallel bonds and loops
are retained. -/
def cSkeletonBondEquiv
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed) :
    source.CSkeletonBond hsource ≃ target.CSkeletonBond htarget where
  toFun bond := ⟨iso.cSkeletonEdgeEquiv bond.1, by
    rw [iso.cSkeletonEdgeForm_map hsource htarget]
    exact bond.2⟩
  invFun bond := ⟨iso.cSkeletonEdgeEquiv.symm bond.1, by
    have hmap := iso.cSkeletonEdgeForm_map hsource htarget
      (iso.cSkeletonEdgeEquiv.symm bond.1)
    rw [iso.cSkeletonEdgeEquiv.apply_symm_apply] at hmap
    exact hmap.symm.trans bond.2⟩
  left_inv bond := by
    apply Subtype.ext
    exact iso.cSkeletonEdgeEquiv.symm_apply_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    exact iso.cSkeletonEdgeEquiv.apply_symm_apply bond.1

@[simp]
theorem cSkeletonBondEquiv_val
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (bond : source.CSkeletonBond hsource) :
    (iso.cSkeletonBondEquiv hsource htarget bond).1 =
      iso.cSkeletonEdgeEquiv bond.1 :=
  rfl

/-! ## Exact deleted-cluster fibers -/

/-- The exact deleted-cluster owner of a maximal ov-segment commutes with
the segment and quotient equivalences. -/
theorem deletedClusterOfCSkeletonEdge_map
    (iso : RawIncidenceIso source target)
    (segment : source.CSkeletonEdge) :
    target.deletedClusterOfCSkeletonEdge
        (iso.cSkeletonEdgeEquiv segment) =
      iso.deletedClusterEquiv
        (source.deletedClusterOfCSkeletonEdge segment) := by
  let edge := Classical.choose segment.nonempty
  have hsourceEdge : edge ∈ segment.1 :=
    Classical.choose_spec segment.nonempty
  have htargetEdge : iso.edgeEquiv edge ∈
      (iso.cSkeletonEdgeEquiv segment).1 :=
    (iso.mem_cSkeletonEdgeEquiv_iff segment edge).mpr hsourceEdge
  calc
    target.deletedClusterOfCSkeletonEdge
          (iso.cSkeletonEdgeEquiv segment) =
        target.deletedClusterOfEdge (iso.edgeEquiv edge) :=
      (target.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
        (iso.cSkeletonEdgeEquiv segment) htargetEdge).symm
    _ = iso.deletedClusterEquiv (source.deletedClusterOfEdge edge) :=
      (iso.deletedClusterEquiv_clusterOfEdge edge).symm
    _ = iso.deletedClusterEquiv
          (source.deletedClusterOfCSkeletonEdge segment) :=
      congrArg iso.deletedClusterEquiv
        (source.deletedClusterOfEdge_eq_deletedClusterOfCSkeletonEdge_of_mem
          segment hsourceEdge)

/-- Exact equivalence of the retained C-atom fibers in corresponding
deleted clusters. -/
def deletedClusterCAtomEquiv
    (iso : RawIncidenceIso source target)
    (cluster : source.DeletedCluster) :
    DeletedClusterCAtom source cluster ≃
      DeletedClusterCAtom target (iso.deletedClusterEquiv cluster) where
  toFun atom := ⟨iso.cAtomEquiv atom.1, by
    rcases atom.2 with ⟨edge, side, howner, hincidence⟩
    refine ⟨iso.edgeEquiv edge, side, ?_, iso.edgeAtAtomOnSide hincidence⟩
    rw [← iso.deletedClusterEquiv_clusterOfEdge, howner]⟩
  invFun atom := ⟨iso.cAtomEquiv.symm atom.1, by
    rcases atom.2 with ⟨edge, side, howner, hincidence⟩
    let sourceEdge := iso.edgeEquiv.symm edge
    refine ⟨sourceEdge, side, ?_, ?_⟩
    · apply iso.deletedClusterEquiv.injective
      rw [iso.deletedClusterEquiv_clusterOfEdge]
      simpa [sourceEdge] using howner
    · apply (iso.edgeAtAtomOnSide_iff
        (iso.cAtomEquiv.symm atom.1).1 side sourceEdge).mp
      have hatom :
          iso.atomEquiv (iso.cAtomEquiv.symm atom.1).1 = atom.1.1 := by
        change (iso.cAtomEquiv (iso.cAtomEquiv.symm atom.1)).1 = atom.1.1
        rw [iso.cAtomEquiv.apply_symm_apply]
      simpa only [hatom, sourceEdge, iso.edgeEquiv.apply_symm_apply]
        using hincidence⟩
  left_inv atom := by
    apply Subtype.ext
    exact iso.cAtomEquiv.symm_apply_apply atom.1
  right_inv atom := by
    apply Subtype.ext
    exact iso.cAtomEquiv.apply_symm_apply atom.1

@[simp]
theorem deletedClusterCAtomEquiv_val
    (iso : RawIncidenceIso source target)
    (cluster : source.DeletedCluster)
    (atom : DeletedClusterCAtom source cluster) :
    (iso.deletedClusterCAtomEquiv cluster atom).1 = iso.cAtomEquiv atom.1 :=
  rfl

/-- Exact equivalence of the literal bond fibers in corresponding deleted
clusters. -/
def deletedClusterBondEquiv
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (cluster : source.DeletedCluster) :
    DeletedClusterCSkeletonBond source hsource cluster ≃
      DeletedClusterCSkeletonBond target htarget
        (iso.deletedClusterEquiv cluster) where
  toFun bond := ⟨iso.cSkeletonBondEquiv hsource htarget bond.1, by
    change target.deletedClusterOfCSkeletonEdge
        (iso.cSkeletonEdgeEquiv bond.1.1) =
      iso.deletedClusterEquiv cluster
    rw [iso.deletedClusterOfCSkeletonEdge_map, bond.2]⟩
  invFun bond := ⟨iso.cSkeletonBondEquiv hsource htarget |>.symm bond.1, by
    let sourceBond := iso.cSkeletonBondEquiv hsource htarget |>.symm bond.1
    have hmap := iso.deletedClusterOfCSkeletonEdge_map sourceBond.1
    have hsegment : iso.cSkeletonEdgeEquiv sourceBond.1 = bond.1.1 := by
      exact congrArg Subtype.val
        (iso.cSkeletonBondEquiv hsource htarget |>.apply_symm_apply bond.1)
    rw [hsegment] at hmap
    apply iso.deletedClusterEquiv.injective
    exact hmap.symm.trans bond.2⟩
  left_inv bond := by
    apply Subtype.ext
    exact iso.cSkeletonBondEquiv hsource htarget |>.symm_apply_apply bond.1
  right_inv bond := by
    apply Subtype.ext
    exact iso.cSkeletonBondEquiv hsource htarget |>.apply_symm_apply bond.1

@[simp]
theorem deletedClusterBondEquiv_val
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (cluster : source.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond source hsource cluster) :
    (iso.deletedClusterBondEquiv hsource htarget cluster bond).1 =
      iso.cSkeletonBondEquiv hsource htarget bond.1 :=
  rfl

/-! ## Selected endpoints and the literal multigraph -/

/-- The selected lower C-atom of a literal bond commutes with incidence
renaming. -/
theorem cSkeletonBondLowerCAtom_map
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (bond : source.CSkeletonBond hsource) :
    iso.cAtomEquiv (source.cSkeletonBondLowerCAtom hsource bond) =
      target.cSkeletonBondLowerCAtom htarget
        (iso.cSkeletonBondEquiv hsource htarget bond) := by
  apply target.eq_cSkeletonBondLowerCAtom_of_mem
  exact (iso.mem_lowerBoundary_map_iff hsource htarget bond.1
    (source.cSkeletonBondLowerCAtom hsource bond)).mpr
      (source.cSkeletonBondLowerCAtom_mem hsource bond)

/-- The selected upper C-atom of a literal bond commutes with incidence
renaming. -/
theorem cSkeletonBondUpperCAtom_map
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (bond : source.CSkeletonBond hsource) :
    iso.cAtomEquiv (source.cSkeletonBondUpperCAtom hsource bond) =
      target.cSkeletonBondUpperCAtom htarget
        (iso.cSkeletonBondEquiv hsource htarget bond) := by
  apply target.eq_cSkeletonBondUpperCAtom_of_mem
  exact (iso.mem_upperBoundary_map_iff hsource htarget bond.1
    (source.cSkeletonBondUpperCAtom hsource bond)).mpr
      (source.cSkeletonBondUpperCAtom_mem hsource bond)

/-- Lower endpoints of the cluster-restricted multigraph commute with the
vertex and bond equivalences. -/
theorem deletedClusterBondLowerEndpoint_map
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (cluster : source.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond source hsource cluster) :
    iso.deletedClusterCAtomEquiv cluster
        (deletedClusterBondLowerEndpoint source hsource cluster bond) =
      deletedClusterBondLowerEndpoint target htarget
        (iso.deletedClusterEquiv cluster)
        (iso.deletedClusterBondEquiv hsource htarget cluster bond) := by
  apply Subtype.ext
  exact iso.cSkeletonBondLowerCAtom_map hsource htarget bond.1

/-- Upper endpoints of the cluster-restricted multigraph commute with the
vertex and bond equivalences. -/
theorem deletedClusterBondUpperEndpoint_map
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (cluster : source.DeletedCluster)
    (bond : DeletedClusterCSkeletonBond source hsource cluster) :
    iso.deletedClusterCAtomEquiv cluster
        (deletedClusterBondUpperEndpoint source hsource cluster bond) =
      deletedClusterBondUpperEndpoint target htarget
        (iso.deletedClusterEquiv cluster)
        (iso.deletedClusterBondEquiv hsource htarget cluster bond) := by
  apply Subtype.ext
  exact iso.cSkeletonBondUpperCAtom_map hsource htarget bond.1

/-- Carrier-exact isomorphism of the raw post-deletion bond multigraphs in
corresponding deleted clusters.  The edge equivalence acts on literal
maximal ov-segment identities and the endpoint equation treats the lower
and upper slots separately. -/
def deletedClusterBondMultigraphIso
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (cluster : source.DeletedCluster) :
    FiniteUndirectedMultigraphIso
      (deletedClusterBondMultigraph source hsource cluster)
      (deletedClusterBondMultigraph target htarget
        (iso.deletedClusterEquiv cluster)) where
  vertexEquiv := iso.deletedClusterCAtomEquiv cluster
  edgeEquiv := iso.deletedClusterBondEquiv hsource htarget cluster
  endpoints_map := by
    intro bond
    change Sym2.mk
        (deletedClusterBondLowerEndpoint target htarget
          (iso.deletedClusterEquiv cluster)
          (iso.deletedClusterBondEquiv hsource htarget cluster bond))
        (deletedClusterBondUpperEndpoint target htarget
          (iso.deletedClusterEquiv cluster)
          (iso.deletedClusterBondEquiv hsource htarget cluster bond)) =
      Sym2.map (iso.deletedClusterCAtomEquiv cluster)
        (Sym2.mk
          (deletedClusterBondLowerEndpoint source hsource cluster bond)
          (deletedClusterBondUpperEndpoint source hsource cluster bond))
    rw [Sym2.map_mk,
      iso.deletedClusterBondLowerEndpoint_map hsource htarget,
      iso.deletedClusterBondUpperEndpoint_map hsource htarget]

/-- Raw exact-cluster recollision number is invariant under exact incidence
renaming. -/
theorem deletedClusterRecollisionNumber_eq
    (iso : RawIncidenceIso source target)
    (hsource : source.LinePathWellFormed)
    (htarget : target.LinePathWellFormed)
    (cluster : source.DeletedCluster) :
    deletedClusterRecollisionNumber source hsource cluster =
      deletedClusterRecollisionNumber target htarget
        (iso.deletedClusterEquiv cluster) :=
  (iso.deletedClusterBondMultigraphIso hsource htarget cluster).circuitRank_eq

/-! ## Public Definition-5.7 carrier -/

/-- Carrier-exact isomorphism of the public Definition-5.7 bond
multigraphs under an exact raw-incidence renaming of two well-formed labeled
molecules.

The construction passes through the already proved literal identification
between the public HardSphere carrier and the generic raw deleted-cluster
carrier.  Both bridge isomorphisms and the middle isomorphism preserve edge
identities and endpoint pairs, so their composition still preserves loops
and parallel bonds rather than only circuit rank. -/
def definition57ExactClusterBondMultigraphIso
    {source target : LabeledMolecule}
    (iso : RawIncidenceIso source.data.incidence target.data.incidence)
    (cluster : Definition57ExactCluster source) :
    FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph source cluster)
      (definition57ExactClusterBondMultigraph target
        (iso.deletedClusterEquiv cluster)) :=
  (definition57ExactClusterBondMultigraphIsoDeletedClusterBondMultigraph
      source cluster).trans
    ((iso.deletedClusterBondMultigraphIso
        source.wellFormed.linePathWellFormed
        target.wellFormed.linePathWellFormed cluster).trans
      (definition57ExactClusterBondMultigraphIsoDeletedClusterBondMultigraph
        target (iso.deletedClusterEquiv cluster)).symm)

/-- Definition 5.7's exact-cluster recollision number is invariant under
an exact raw-incidence renaming. -/
theorem definition57ExactClusterRecollisionNumber_eq
    {source target : LabeledMolecule}
    (iso : RawIncidenceIso source.data.incidence target.data.incidence)
    (cluster : Definition57ExactCluster source) :
    definition57ExactClusterRecollisionNumber source cluster =
      definition57ExactClusterRecollisionNumber target
        (iso.deletedClusterEquiv cluster) :=
  (iso.definition57ExactClusterBondMultigraphIso cluster).circuitRank_eq

end RawIncidenceIso

namespace PhysicalLabeledMoleculeIso

/-- A physical-label-preserving molecule isomorphism induces the exact
Definition-5.7 cluster bond-multigraph isomorphism.  Labels do not enter the
graph itself; this specialization records compatibility with the stricter
Section-5 representative relation. -/
def definition57ExactClusterBondMultigraphIso
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (cluster : Definition57ExactCluster source) :
    FiniteUndirectedMultigraphIso
      (definition57ExactClusterBondMultigraph source cluster)
      (definition57ExactClusterBondMultigraph target
        (iso.dataIso.incidenceIso.deletedClusterEquiv cluster)) :=
  iso.dataIso.incidenceIso.definition57ExactClusterBondMultigraphIso cluster

/-- Definition 5.7's exact-cluster recollision number is invariant under a
physical-label-preserving molecule isomorphism. -/
theorem definition57ExactClusterRecollisionNumber_eq
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (cluster : Definition57ExactCluster source) :
    definition57ExactClusterRecollisionNumber source cluster =
      definition57ExactClusterRecollisionNumber target
        (iso.dataIso.incidenceIso.deletedClusterEquiv cluster) :=
  iso.dataIso.incidenceIso.definition57ExactClusterRecollisionNumber_eq cluster

end PhysicalLabeledMoleculeIso

end

end Boltzmann.Molecule
