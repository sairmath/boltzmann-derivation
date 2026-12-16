module

public import Boltzmann.HardSphere.ExactClusterRecollisionIsomorphism
public import Boltzmann.HardSphere.ExactPenrosePhysicalOneLayerCarriers
public import Boltzmann.Molecule.DeletedClusterGraphIsomorphism
public import Boltzmann.Molecule.ExactClusterIsomorphism
public import Boltzmann.Molecule.PhysicalLabelIsomorphism

/-!
# Physical-isomorphism transport for exact Penrose carriers

Equations (5.25) and (5.26) sum over molecule presentations only up to an
exact renaming which preserves every physical particle label.  This file
builds the first transport layer needed by that quotient: exact deleted
clusters, complete components, their ownership map, particle-line fibers,
component cluster fibers, and the component-root clause.

Recollision multigraphs and the auxiliary deleted-cluster forest are handled
in separate modules.  No representative predicate is declared invariant
until all of its structural and numerical clauses have been transported.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

namespace PhysicalLabeledMoleculeIso

/-! ## Exact cluster and component owners -/

/-- The exact all-O-deleted cluster equivalence induced by the stored raw
incidence renaming. -/
def exactClusterEquiv {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Definition57ExactCluster source ≃ Definition57ExactCluster target :=
  iso.dataIso.incidenceIso.deletedClusterEquiv

/-- The exact complete-component equivalence induced by the stored raw
incidence renaming. -/
def exactComponentEquiv {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Definition57ExactComponent source ≃ Definition57ExactComponent target :=
  iso.dataIso.incidenceIso.moleculeComponentEquiv

@[simp]
theorem exactClusterEquiv_clusterOfEdge
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (edge : source.data.incidence.Edge) :
    iso.exactClusterEquiv (definition57ExactClusterOfEdge source edge) =
      definition57ExactClusterOfEdge target
        (iso.dataIso.incidenceIso.edgeEquiv edge) :=
  rfl

@[simp]
theorem exactComponentEquiv_componentOfEdge
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (edge : source.data.incidence.Edge) :
    iso.exactComponentEquiv
        (source.data.incidence.moleculeComponentOfEdge edge) =
      target.data.incidence.moleculeComponentOfEdge
        (iso.dataIso.incidenceIso.edgeEquiv edge) :=
  rfl

/-- The exact cluster owner of a particle line commutes with the physical
carrier renaming. -/
theorem exactClusterEquiv_clusterOfLine
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (line : source.data.incidence.Line) :
    iso.exactClusterEquiv (definition57ExactClusterOfLine source line) =
      definition57ExactClusterOfLine target
        (iso.dataIso.incidenceIso.lineEquiv line) := by
  let raw := iso.dataIso.incidenceIso
  have hEnds :
      raw.lineEndWellFormed source.wellFormed.lineEndWellFormed =
        target.wellFormed.lineEndWellFormed :=
    Subsingleton.elim _ _
  have hBottom := raw.bottomEndOf_map
    source.wellFormed.lineEndWellFormed line
  rw [hEnds] at hBottom
  unfold definition57ExactClusterOfLine
  change target.data.incidence.deletedClusterOfEdge
      (raw.edgeEquiv
        (source.wellFormed.lineEndWellFormed.bottomEndOf line).1) =
    target.data.incidence.deletedClusterOfEdge
      (target.wellFormed.lineEndWellFormed.bottomEndOf
        (raw.lineEquiv line)).1
  exact congrArg target.data.incidence.deletedClusterOfEdge
    (congrArg Subtype.val hBottom).symm

/-- The exact complete-component owner of a particle line commutes with the
physical carrier renaming. -/
theorem exactComponentEquiv_componentOfLine
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (line : source.data.incidence.Line) :
    iso.exactComponentEquiv (definition57ExactComponentOfLine source line) =
      definition57ExactComponentOfLine target
        (iso.dataIso.incidenceIso.lineEquiv line) := by
  let raw := iso.dataIso.incidenceIso
  have hEnds :
      raw.lineEndWellFormed source.wellFormed.lineEndWellFormed =
        target.wellFormed.lineEndWellFormed :=
    Subsingleton.elim _ _
  have hmap := raw.moleculeComponentEquiv_componentOfLine
    source.wellFormed.lineEndWellFormed line
  rw [hEnds] at hmap
  exact hmap

/-- The canonical owner map from exact clusters to complete components
commutes with both quotient equivalences. -/
theorem exactComponentOfCluster_map
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (cluster : Definition57ExactCluster source) :
    definition57ExactComponentOfCluster target
        (iso.exactClusterEquiv cluster) =
      iso.exactComponentEquiv
        (definition57ExactComponentOfCluster source cluster) :=
  iso.dataIso.incidenceIso.deletedClusterToMoleculeComponent_map cluster

/-! ## Particle-line fibers of exact clusters -/

/-- Equivalence between the particle-line fibers of corresponding exact
clusters. -/
def exactClusterLineEquiv
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (cluster : Definition57ExactCluster source) :
    {line : source.data.incidence.Line //
      line ∈ definition57ExactClusterLines source cluster} ≃
    {line : target.data.incidence.Line //
      line ∈ definition57ExactClusterLines target
        (iso.exactClusterEquiv cluster)} where
  toFun line := ⟨iso.dataIso.incidenceIso.lineEquiv line.1, by
    rw [definition57_mem_exactClusterLines_iff,
      ← iso.exactClusterEquiv_clusterOfLine line.1,
      (definition57_mem_exactClusterLines_iff
        source cluster line.1).mp line.2]⟩
  invFun line :=
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm line.1
    ⟨sourceLine, by
      rw [definition57_mem_exactClusterLines_iff]
      apply iso.exactClusterEquiv.injective
      rw [iso.exactClusterEquiv_clusterOfLine sourceLine]
      have htarget :=
        (definition57_mem_exactClusterLines_iff target
          (iso.exactClusterEquiv cluster) line.1).mp line.2
      simpa [sourceLine] using htarget⟩
  left_inv line := by
    apply Subtype.ext
    simp
  right_inv line := by
    apply Subtype.ext
    simp

/-- Exact cluster particle number is invariant under a physical carrier
renaming.  The target value is placed on the left. -/
theorem exactClusterParticleNumber_map
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (cluster : Definition57ExactCluster source) :
    definition57ExactClusterParticleNumber target
        (iso.exactClusterEquiv cluster) =
      definition57ExactClusterParticleNumber source cluster := by
  classical
  simpa only [definition57ExactClusterParticleNumber,
    Fintype.card_coe] using
      (Fintype.card_congr (iso.exactClusterLineEquiv cluster)).symm

/-! ## Exact-cluster fibers of complete components -/

/-- Equivalence between the exact-cluster fibers of corresponding complete
components.  The owner commuting square is used in both directions. -/
def exactClustersInComponentEquiv
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (component : Definition57ExactComponent source) :
    {cluster : Definition57ExactCluster source //
      cluster ∈ definition57ExactClustersInComponent source component} ≃
    {cluster : Definition57ExactCluster target //
      cluster ∈ definition57ExactClustersInComponent target
        (iso.exactComponentEquiv component)} where
  toFun cluster := ⟨iso.exactClusterEquiv cluster.1, by
    rw [definition57_mem_exactClustersInComponent_iff]
    change definition57ExactComponentOfCluster target
      (iso.exactClusterEquiv cluster.1) = iso.exactComponentEquiv component
    rw [iso.exactComponentOfCluster_map cluster.1,
      (definition57_mem_exactClustersInComponent_iff
        source component cluster.1).mp cluster.2]⟩
  invFun cluster :=
    let sourceCluster := iso.exactClusterEquiv.symm cluster.1
    ⟨sourceCluster, by
      rw [definition57_mem_exactClustersInComponent_iff]
      apply iso.exactComponentEquiv.injective
      rw [← iso.exactComponentOfCluster_map sourceCluster]
      have htarget :=
        (definition57_mem_exactClustersInComponent_iff target
          (iso.exactComponentEquiv component) cluster.1).mp cluster.2
      change definition57ExactComponentOfCluster target cluster.1 =
        iso.exactComponentEquiv component at htarget
      simpa [sourceCluster] using htarget⟩
  left_inv cluster := by
    apply Subtype.ext
    simp
  right_inv cluster := by
    apply Subtype.ext
    simp

/-- The number of exact clusters in a complete component is invariant under
a physical carrier renaming.  The target value is placed on the left. -/
theorem exactComponentClusterNumber_map
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (component : Definition57ExactComponent source) :
    definition57ExactComponentClusterNumber target
        (iso.exactComponentEquiv component) =
      definition57ExactComponentClusterNumber source component := by
  classical
  simpa only [definition57ExactComponentClusterNumber,
    Fintype.card_coe] using
      (Fintype.card_congr
        (iso.exactClustersInComponentEquiv component)).symm

/-! ## Complete-component particle-line fibers -/

/-- Equivalence between the particle-line fibers of corresponding complete
components. -/
def exactComponentLineEquiv
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (component : Definition57ExactComponent source) :
    {line : source.data.incidence.Line //
      line ∈ source.data.incidence.moleculeComponentLines
        source.wellFormed.lineEndWellFormed component} ≃
    {line : target.data.incidence.Line //
      line ∈ target.data.incidence.moleculeComponentLines
        target.wellFormed.lineEndWellFormed
        (iso.exactComponentEquiv component)} where
  toFun line := ⟨iso.dataIso.incidenceIso.lineEquiv line.1, by
    rw [target.data.incidence.mem_moleculeComponentLines]
    change definition57ExactComponentOfLine target
      (iso.dataIso.incidenceIso.lineEquiv line.1) =
        iso.exactComponentEquiv component
    have hsource :=
      (source.data.incidence.mem_moleculeComponentLines
        source.wellFormed.lineEndWellFormed component line.1).mp line.2
    change definition57ExactComponentOfLine source line.1 = component
      at hsource
    rw [← iso.exactComponentEquiv_componentOfLine line.1, hsource]⟩
  invFun line :=
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm line.1
    ⟨sourceLine, by
      rw [source.data.incidence.mem_moleculeComponentLines]
      change definition57ExactComponentOfLine source sourceLine = component
      apply iso.exactComponentEquiv.injective
      rw [iso.exactComponentEquiv_componentOfLine sourceLine]
      have htarget :=
        (target.data.incidence.mem_moleculeComponentLines
          target.wellFormed.lineEndWellFormed
          (iso.exactComponentEquiv component) line.1).mp line.2
      change definition57ExactComponentOfLine target line.1 =
        iso.exactComponentEquiv component at htarget
      simpa [sourceLine] using htarget⟩
  left_inv line := by
    apply Subtype.ext
    simp
  right_inv line := by
    apply Subtype.ext
    simp

/-- Complete-component particle-line number is invariant under a physical
carrier renaming. -/
theorem exactComponentParticleLineNumber_map
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (component : Definition57ExactComponent source) :
    target.data.incidence.moleculeComponentParticleLineNumber
        target.wellFormed.lineEndWellFormed
        (iso.exactComponentEquiv component) =
      source.data.incidence.moleculeComponentParticleLineNumber
        source.wellFormed.lineEndWellFormed component := by
  classical
  simpa only [RawIncidence.moleculeComponentParticleLineNumber,
    Fintype.card_coe] using
      (Fintype.card_congr
        (iso.exactComponentLineEquiv component)).symm

/-! ## Component coverage by roots -/

/-- A complete component contains a root line if and only if the
corresponding component does. -/
theorem exactComponentContainsRoot_map_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (component : Definition57ExactComponent source) :
    Definition57ExactComponentContainsRoot target
        (iso.exactComponentEquiv component) ↔
      Definition57ExactComponentContainsRoot source component := by
  constructor
  · rintro ⟨targetLine, htargetRoot, htargetComponent⟩
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
      iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
    refine ⟨sourceLine, ?_, ?_⟩
    · exact (iso.dataIso.isRootLine_iff sourceLine).mp
        (by simpa [hline] using htargetRoot)
    · apply iso.exactComponentEquiv.injective
      rw [iso.exactComponentEquiv_componentOfLine sourceLine]
      simpa [hline] using htargetComponent
  · rintro ⟨sourceLine, hsourceRoot, hsourceComponent⟩
    refine ⟨iso.dataIso.incidenceIso.lineEquiv sourceLine,
      (iso.dataIso.isRootLine_iff sourceLine).mpr hsourceRoot, ?_⟩
    rw [← iso.exactComponentEquiv_componentOfLine sourceLine,
      hsourceComponent]

/-- Every complete component contains a root line in the target exactly when
the corresponding statement holds in the source. -/
theorem allExactComponentsContainRoot_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    (∀ component : Definition57ExactComponent target,
      Definition57ExactComponentContainsRoot target component) ↔
      ∀ component : Definition57ExactComponent source,
        Definition57ExactComponentContainsRoot source component := by
  constructor
  · intro htarget component
    exact (iso.exactComponentContainsRoot_map_iff component).mp
      (htarget (iso.exactComponentEquiv component))
  · intro hsource component
    let sourceComponent := iso.exactComponentEquiv.symm component
    have hmapped :=
      (iso.exactComponentContainsRoot_map_iff sourceComponent).mpr
        (hsource sourceComponent)
    simpa [sourceComponent] using hmapped

/-! ## Root labels and the exact auxiliary forest -/

/-- The exact one-based root-label condition is invariant under a physical
label-preserving isomorphism. -/
theorem rootLabelsAreInitialSegment_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (s : ℕ) :
    Definition57RootLabelsAreInitialSegment s target ↔
      Definition57RootLabelsAreInitialSegment s source := by
  unfold Definition57RootLabelsAreInitialSegment
  rw [iso.rootLabelSet_eq]

/-- Foresthood of Definition 5.7's literal deleted-cluster auxiliary
multigraph is invariant under physical carrier renaming.  The proof uses the
carrier-exact graph isomorphism, so loops and parallel O-atoms are retained. -/
theorem exactClusterGraphIsForest_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) :
    Definition57ExactClusterGraphIsForest target ↔
      Definition57ExactClusterGraphIsForest source := by
  let raw := iso.dataIso.incidenceIso
  unfold Definition57ExactClusterGraphIsForest
  simpa only using (raw.deletedClusterGraph_isForest_iff
    source.wellFormed.linePathWellFormed
    source.wellFormed.atomsHaveTwoBottomPorts).symm

/-! ## Component cluster-count clauses -/

/-- A strict bound on every exact component cluster count is invariant under
physical carrier renaming. -/
theorem allExactComponentClusterNumber_lt_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (Lambda : ℕ) :
    (∀ component : Definition57ExactComponent target,
      definition57ExactComponentClusterNumber target component < Lambda) ↔
      ∀ component : Definition57ExactComponent source,
        definition57ExactComponentClusterNumber source component < Lambda := by
  constructor
  · intro htarget component
    rw [← iso.exactComponentClusterNumber_map component]
    exact htarget (iso.exactComponentEquiv component)
  · intro hsource component
    let sourceComponent := iso.exactComponentEquiv.symm component
    have hbound := hsource sourceComponent
    rw [← iso.exactComponentClusterNumber_map sourceComponent] at hbound
    simpa [sourceComponent] using hbound

/-- A weak bound on every exact component cluster count is invariant under
physical carrier renaming. -/
theorem allExactComponentClusterNumber_le_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (Lambda : ℕ) :
    (∀ component : Definition57ExactComponent target,
      definition57ExactComponentClusterNumber target component ≤ Lambda) ↔
      ∀ component : Definition57ExactComponent source,
        definition57ExactComponentClusterNumber source component ≤ Lambda := by
  constructor
  · intro htarget component
    rw [← iso.exactComponentClusterNumber_map component]
    exact htarget (iso.exactComponentEquiv component)
  · intro hsource component
    let sourceComponent := iso.exactComponentEquiv.symm component
    have hbound := hsource sourceComponent
    rw [← iso.exactComponentClusterNumber_map sourceComponent] at hbound
    simpa [sourceComponent] using hbound

/-- Existence and uniqueness of the saturated exact component is invariant
under physical carrier renaming. -/
theorem existsUniqueExactComponentClusterNumber_eq_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (Lambda : ℕ) :
    (∃! component : Definition57ExactComponent target,
      definition57ExactComponentClusterNumber target component = Lambda) ↔
      ∃! component : Definition57ExactComponent source,
        definition57ExactComponentClusterNumber source component = Lambda := by
  constructor
  · rintro ⟨targetComponent, htarget, htargetUnique⟩
    let sourceComponent := iso.exactComponentEquiv.symm targetComponent
    refine ⟨sourceComponent, ?_, ?_⟩
    · change definition57ExactComponentClusterNumber source
        sourceComponent = Lambda
      calc
        definition57ExactComponentClusterNumber source sourceComponent =
            definition57ExactComponentClusterNumber target
              (iso.exactComponentEquiv sourceComponent) :=
          (iso.exactComponentClusterNumber_map sourceComponent).symm
        _ = definition57ExactComponentClusterNumber target
            targetComponent := by simp [sourceComponent]
        _ = Lambda := htarget
    · intro candidate hcandidate
      apply iso.exactComponentEquiv.injective
      have heq : iso.exactComponentEquiv candidate = targetComponent := by
        apply htargetUnique
        rw [iso.exactComponentClusterNumber_map candidate]
        exact hcandidate
      simpa [sourceComponent] using heq
  · rintro ⟨sourceComponent, hsource, hsourceUnique⟩
    refine ⟨iso.exactComponentEquiv sourceComponent, ?_, ?_⟩
    · change definition57ExactComponentClusterNumber target
        (iso.exactComponentEquiv sourceComponent) = Lambda
      rw [iso.exactComponentClusterNumber_map sourceComponent]
      exact hsource
    · intro candidate hcandidate
      let pulled := iso.exactComponentEquiv.symm candidate
      have hpulled : definition57ExactComponentClusterNumber source pulled =
          Lambda := by
        rw [← iso.exactComponentClusterNumber_map pulled]
        simpa [pulled] using hcandidate
      have heq := hsourceUnique pulled hpulled
      calc
        candidate = iso.exactComponentEquiv pulled :=
          (iso.exactComponentEquiv.apply_symm_apply candidate).symm
        _ = iso.exactComponentEquiv sourceComponent := congrArg _ heq

/-! ## Exact Definition-5.7 representative predicates -/

/-- The two exact per-cluster numerical bounds are invariant under physical
carrier renaming. -/
theorem exactEveryClusterWithinBounds_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) :
    Definition57ExactEveryClusterWithinBounds parameters target ↔
      Definition57ExactEveryClusterWithinBounds parameters source := by
  constructor
  · intro htarget cluster
    have hbound := htarget (iso.exactClusterEquiv cluster)
    constructor
    · rw [← iso.exactClusterParticleNumber_map cluster]
      exact hbound.1
    · rw [iso.definition57ExactClusterRecollisionNumber_eq cluster]
      exact hbound.2
  · intro hsource cluster
    let sourceCluster := iso.exactClusterEquiv.symm cluster
    have hbound := hsource sourceCluster
    have hcluster : iso.exactClusterEquiv sourceCluster = cluster :=
      iso.exactClusterEquiv.apply_symm_apply cluster
    constructor
    · rw [← iso.exactClusterParticleNumber_map sourceCluster] at hbound
      rw [hcluster] at hbound
      exact hbound.1
    · have hrecollision := hbound.2
      rw [iso.definition57ExactClusterRecollisionNumber_eq sourceCluster]
        at hrecollision
      change definition57ExactClusterRecollisionNumber target
        (iso.exactClusterEquiv sourceCluster) ≤ (parameters.Gamma : ℤ)
        at hrecollision
      rw [hcluster] at hrecollision
      exact hrecollision

/-- The full common exact Definition-5.7 representative condition is
invariant under physical carrier renaming. -/
theorem exactCommonRepresentativeConditions_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57ExactCommonRepresentativeConditions parameters ell s target ↔
      Definition57ExactCommonRepresentativeConditions
        parameters ell s source := by
  constructor
  · rintro ⟨hell, hsingle, hlabels, hroots, hbounds, hforest⟩
    exact ⟨hell,
      (iso.singleLayerAt_iff ell).mp hsingle,
      (iso.rootLabelsAreInitialSegment_iff s).mp hlabels,
      iso.allExactComponentsContainRoot_iff.mp hroots,
      (iso.exactEveryClusterWithinBounds_iff parameters).mp hbounds,
      iso.exactClusterGraphIsForest_iff.mp hforest⟩
  · rintro ⟨hell, hsingle, hlabels, hroots, hbounds, hforest⟩
    exact ⟨hell,
      (iso.singleLayerAt_iff ell).mpr hsingle,
      (iso.rootLabelsAreInitialSegment_iff s).mpr hlabels,
      iso.allExactComponentsContainRoot_iff.mpr hroots,
      (iso.exactEveryClusterWithinBounds_iff parameters).mpr hbounds,
      iso.exactClusterGraphIsForest_iff.mpr hforest⟩

/-- The literal exact `F_Lambda` representative predicate is invariant under
a physical-label-preserving carrier isomorphism. -/
theorem exactIsFRepresentative_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57ExactIsFRepresentative parameters ell s target ↔
      Definition57ExactIsFRepresentative parameters ell s source := by
  unfold Definition57ExactIsFRepresentative
  rw [iso.exactCommonRepresentativeConditions_iff,
    iso.allExactComponentClusterNumber_lt_iff]

/-- The literal exact `F_Lambda^err` representative predicate, including
its unique saturated component, is invariant under physical carrier
renaming. -/
theorem exactIsFErrorRepresentative_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57ExactIsFErrorRepresentative parameters ell s target ↔
      Definition57ExactIsFErrorRepresentative parameters ell s source := by
  unfold Definition57ExactIsFErrorRepresentative
  rw [iso.exactCommonRepresentativeConditions_iff,
    iso.allExactComponentClusterNumber_le_iff,
    iso.existsUniqueExactComponentClusterNumber_eq_iff]

/-- The corrected physical `F_Lambda` predicate is invariant under the
all-label-preserving carrier relation. -/
theorem physicalExactIsFRepresentative_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57PhysicalExactIsFRepresentative parameters ell s target ↔
      Definition57PhysicalExactIsFRepresentative parameters ell s source := by
  unfold Definition57PhysicalExactIsFRepresentative
  rw [iso.exactIsFRepresentative_iff, iso.linkCount_eq]

/-- The corrected physical `F_Lambda^err` predicate is invariant under the
all-label-preserving carrier relation. -/
theorem physicalExactIsFErrorRepresentative_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell s : ℕ) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s target ↔
      Definition57PhysicalExactIsFErrorRepresentative
        parameters ell s source := by
  unfold Definition57PhysicalExactIsFErrorRepresentative
  rw [iso.exactIsFErrorRepresentative_iff, iso.linkCount_eq]

/-- The untagged physical regular/error union used by equation (5.26) is
invariant without duplicating representatives which satisfy an `Or`. -/
theorem physicalExactIsFOrFErrorRepresentative_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target)
    (parameters : Definition57Parameters) (ell s : ℕ) :
    (Definition57PhysicalExactIsFRepresentative parameters ell s target ∨
        Definition57PhysicalExactIsFErrorRepresentative
          parameters ell s target) ↔
      (Definition57PhysicalExactIsFRepresentative parameters ell s source ∨
        Definition57PhysicalExactIsFErrorRepresentative
          parameters ell s source) := by
  rw [iso.physicalExactIsFRepresentative_iff,
    iso.physicalExactIsFErrorRepresentative_iff]

/-- Membership of the complete physical label set in `[N]` is invariant
under physical carrier renaming. -/
theorem labelSet_subset_Icc_iff
    {source target : LabeledMolecule}
    (iso : PhysicalLabeledMoleculeIso source target) (N : ℕ) :
    target.labels.labelSet ⊆ Finset.Icc 1 N ↔
      source.labels.labelSet ⊆ Finset.Icc 1 N := by
  rw [iso.labelSet_eq]

end PhysicalLabeledMoleculeIso

/-! ## Quotient carriers for physical exact representatives -/

/-- Physical-label-preserving equivalence restricted to physical exact
`F_Lambda` representatives. -/
abbrev definition57PhysicalExactFRepresentativeSetoid
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  physicalRepresentativeSetoid
    (Definition57PhysicalExactIsFRepresentative parameters ell s)

/-- Physical exact `F_Lambda` classes modulo all-label-preserving carrier
renaming. -/
abbrev Definition57PhysicalExactFClass
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  Quotient (definition57PhysicalExactFRepresentativeSetoid parameters ell s)

/-- Physical-label-preserving equivalence restricted to physical exact
`F_Lambda^err` representatives. -/
abbrev definition57PhysicalExactFErrorRepresentativeSetoid
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  physicalRepresentativeSetoid
    (Definition57PhysicalExactIsFErrorRepresentative parameters ell s)

/-- Physical exact `F_Lambda^err` classes modulo all-label-preserving carrier
renaming. -/
abbrev Definition57PhysicalExactFErrorClass
    (parameters : Definition57Parameters) (ell s : ℕ) :=
  Quotient
    (definition57PhysicalExactFErrorRepresentativeSetoid parameters ell s)

end

end Boltzmann.Molecule
