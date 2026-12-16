module

public import Boltzmann.HardSphere.Definition57DisjointUnionDeletedEdge
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Terminal component reconstruction for a Definition 5.7 disjoint union

Definition 5.7(2b), equation (5.14), is stated for a literal disconnected
union.  The combined deletion constructed by
`AllODeletion.disjointUnionToCMolecule` recursively deletes the left summand
and then the right summand.  A nontrivial deletion on the latter is performed
in the exchanged presentation, so the selected terminal carrier need not be
definitionally the left-terminal/right-terminal disjoint union.

This module records that presentation change by an explicit
`MoleculeDataIso` and uses it to transport every deleted-cluster carrier of
the canonical terminal disjoint union into the actual recursively selected
terminal target.  It does not yet assemble a standalone summand cluster into
that canonical union.  All principal identifications are carrier
equivalences; no cardinality surrogate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

namespace AllODeletion

/-- The canonical layer-bounds equality between the two terminal summands of
two deletion sequences that started with equal bounds. -/
theorem terminalDisjointBoundsEq
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds) :
    leftTarget.layers.bounds = rightTarget.layers.bounds :=
  leftDeletion.bounds_eq.symm.trans
    (boundsEq.trans rightDeletion.bounds_eq)

/-- The target selected by lifting one complete deletion through a fixed
terminal right C-molecule is the displayed terminal disjoint union. -/
theorem disjointUnionInlWithCMolecule_target_eq
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (right : MoleculeData) (rightWellFormed : right.WellFormed)
    (rightC : right.IsCMolecule)
    (boundsEq : source.layers.bounds = right.layers.bounds) :
    (deletion.disjointUnionInlWithCMolecule right rightWellFormed rightC
      boundsEq).target =
      MoleculeData.disjointUnionData target right
        (deletion.bounds_eq.symm.trans boundsEq) := by
  induction deletion with
  | done data wellFormed isCMolecule =>
      rw [disjointUnionInlWithCMolecule.eq_1]
  | @step source middle target first rest ih =>
      rw [disjointUnionInlWithCMolecule.eq_1]
      exact ih (first.bounds_eq.symm.trans boundsEq)

/-- Isomorphism form of `disjointUnionInlWithCMolecule_target_eq`. -/
def disjointUnionInlWithCMoleculeTargetIso
    {source target : MoleculeData}
    (deletion : AllODeletion source target)
    (right : MoleculeData) (rightWellFormed : right.WellFormed)
    (rightC : right.IsCMolecule)
    (boundsEq : source.layers.bounds = right.layers.bounds) :
    MoleculeDataIso
      (MoleculeData.disjointUnionData target right
        (deletion.bounds_eq.symm.trans boundsEq))
      (deletion.disjointUnionInlWithCMolecule right rightWellFormed rightC
        boundsEq).target := by
  rw [disjointUnionInlWithCMolecule_target_eq]
  exact MoleculeDataIso.refl _

/-- Precomposing the source presentation changes the selected terminal only
in the zero-step case, where the supplied source isomorphism is exactly the
required terminal comparison. -/
def precomposeSourceIsoToCMoleculeTargetIso
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target) :
    MoleculeDataIso
      (precomposeSourceIsoToCMolecule sourceIso deletion).target target := by
  cases deletion with
  | done data wellFormed isCMolecule =>
      simpa [precomposeSourceIsoToCMolecule] using sourceIso
  | step first rest =>
      simpa [precomposeSourceIsoToCMolecule] using
        (MoleculeDataIso.refl _)

/-- Edge-map coherence for a source presentation precomposition. -/
theorem precomposeSourceIsoToCMoleculeTargetIso_edgeMap
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target)
    (edge : source.incidence.Edge) :
    (precomposeSourceIsoToCMoleculeTargetIso sourceIso deletion).incidenceIso.edgeEquiv
        (Boltzmann.HardSphere.definition57AllODeletionEdgeMap
          (precomposeSourceIsoToCMolecule sourceIso deletion).deletion edge) =
      Boltzmann.HardSphere.definition57AllODeletionEdgeMap deletion
        (sourceIso.incidenceIso.edgeEquiv edge) := by
  cases deletion with
  | done data wellFormed isCMolecule =>
      rfl
  | step first rest =>
      rfl

/-- Line-map coherence for a source presentation precomposition. -/
theorem precomposeSourceIsoToCMoleculeTargetIso_lineMap
    {source renamed target : MoleculeData}
    (sourceIso : MoleculeDataIso source renamed)
    (deletion : AllODeletion renamed target)
    (line : source.incidence.Line) :
    (precomposeSourceIsoToCMoleculeTargetIso sourceIso deletion).incidenceIso.lineEquiv
        ((precomposeSourceIsoToCMolecule sourceIso deletion).deletion.lineEquiv
          line) =
      deletion.lineEquiv (sourceIso.incidenceIso.lineEquiv line) := by
  cases deletion with
  | done data wellFormed isCMolecule =>
      rfl
  | step first rest =>
      rfl

/-- Explicit terminal presentation for the recursive disjoint-union deletion.

If the right deletion is already terminal, the selected target keeps the
left/right order.  If it begins with a genuine deletion step, the construction
uses the exchanged right/left presentation; the leading disjoint-union
commutativity isomorphism below records that change rather than silently
identifying finite carriers. -/
noncomputable def disjointUnionToCMoleculeTargetIso
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds) :
    MoleculeDataIso
      (MoleculeData.disjointUnionData leftTarget rightTarget
        (terminalDisjointBoundsEq leftDeletion rightDeletion boundsEq))
      (disjointUnionToCMolecule leftDeletion rightDeletion boundsEq).target := by
  induction leftDeletion with
  | done leftSource leftWellFormed leftC =>
      let rightLift := rightDeletion.disjointUnionInlWithCMolecule leftSource
        leftWellFormed leftC boundsEq.symm
      let sourceExchange := MoleculeDataIso.disjointUnionComm
        leftSource rightSource boundsEq
      let terminalExchange := MoleculeDataIso.disjointUnionComm
        leftSource rightTarget
          (terminalDisjointBoundsEq (.done leftSource leftWellFormed leftC)
            rightDeletion boundsEq)
      let liftedIso :=
        disjointUnionInlWithCMoleculeTargetIso rightDeletion leftSource
          leftWellFormed leftC boundsEq.symm
      let precomposedIso :=
        precomposeSourceIsoToCMoleculeTargetIso sourceExchange
          rightLift.deletion
      simpa [disjointUnionToCMolecule, rightLift] using
        (terminalExchange.trans liftedIso).trans precomposedIso.symm
  | @step leftSource middle leftTarget first rest ih =>
      simpa [disjointUnionToCMolecule] using
        ih (first.bounds_eq.symm.trans boundsEq)

end AllODeletion

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition57TerminalReconstruction

/-- Restrict a coproduct equivalence to a left subtype when the target
predicate is exact on the left image and impossible on the right image. -/
def leftSubtypeEquivOfSumEquiv {α β γ : Type*}
    (equiv : α ⊕ β ≃ γ) (leftPredicate : α → Prop)
    (targetPredicate : γ → Prop)
    (left_iff : ∀ value,
      targetPredicate (equiv (.inl value)) ↔ leftPredicate value)
    (not_right : ∀ value, ¬ targetPredicate (equiv (.inr value))) :
    {value : α // leftPredicate value} ≃
      {value : γ // targetPredicate value} :=
  Equiv.ofBijective
    (fun value => ⟨equiv (.inl value.1), (left_iff value.1).2 value.2⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact Sum.inl.inj (equiv.injective (congrArg Subtype.val heq)), by
      intro target
      obtain ⟨source, hsource⟩ := equiv.surjective target.1
      cases source with
      | inl value =>
          refine ⟨⟨value, (left_iff value).1 ?_⟩, ?_⟩
          · rw [hsource]
            exact target.2
          · apply Subtype.ext
            exact hsource
      | inr value =>
          exact False.elim (not_right value (by
            rw [hsource]
            exact target.2))⟩

/-- Right-subtype analogue of `leftSubtypeEquivOfSumEquiv`. -/
def rightSubtypeEquivOfSumEquiv {α β γ : Type*}
    (equiv : α ⊕ β ≃ γ) (rightPredicate : β → Prop)
    (targetPredicate : γ → Prop)
    (right_iff : ∀ value,
      targetPredicate (equiv (.inr value)) ↔ rightPredicate value)
    (not_left : ∀ value, ¬ targetPredicate (equiv (.inl value))) :
    {value : β // rightPredicate value} ≃
      {value : γ // targetPredicate value} :=
  Equiv.ofBijective
    (fun value => ⟨equiv (.inr value.1), (right_iff value.1).2 value.2⟩)
    ⟨by
      intro first second heq
      apply Subtype.ext
      exact Sum.inr.inj (equiv.injective (congrArg Subtype.val heq)), by
      intro target
      obtain ⟨source, hsource⟩ := equiv.surjective target.1
      cases source with
      | inl value =>
          exact False.elim (not_left value (by
            rw [hsource]
            exact target.2))
      | inr value =>
          refine ⟨⟨value, (right_iff value).1 ?_⟩, ?_⟩
          · rw [hsource]
            exact target.2
          · apply Subtype.ext
            exact hsource⟩

/-! ## Exact deleted-cluster carrier transport through an ambient isomorphism -/

/-- Raw-edge fiber transport over the exact quotient cluster image. -/
def deletedClusterEdgeEquivOfDataIso {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterEdge source cluster ≃
      Definition57DeletedTargetClusterEdge target
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.edgeEquiv fun edge => by
    rw [← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    exact iso.incidenceIso.deletedClusterEquiv.injective.eq_iff.symm

@[simp] theorem deletedClusterEdgeEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (edge : Definition57DeletedTargetClusterEdge source cluster) :
    (deletedClusterEdgeEquivOfDataIso iso cluster edge).1 =
      iso.incidenceIso.edgeEquiv edge.1 :=
  rfl

/-- Raw-port fiber transport over the exact quotient cluster image. -/
def deletedClusterPortEquivOfDataIso {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterPort source cluster ≃
      Definition57DeletedTargetClusterPort target
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.portEquiv fun port => by
    rw [iso.incidenceIso.portEdge_map,
      ← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    exact iso.incidenceIso.deletedClusterEquiv.injective.eq_iff.symm

@[simp] theorem deletedClusterPortEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (port : Definition57DeletedTargetClusterPort source cluster) :
    (deletedClusterPortEquivOfDataIso iso cluster port).1 =
      iso.incidenceIso.portEquiv port.1 :=
  rfl

/-- Bottom-end fiber transport over the exact quotient cluster image. -/
def deletedClusterBottomEndEquivOfDataIso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterBottomEnd source cluster ≃
      Definition57DeletedTargetClusterBottomEnd target
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.bottomEndEquiv fun endEdge => by
    rw [RawIncidenceIso.coe_bottomEndEquiv,
      ← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    exact iso.incidenceIso.deletedClusterEquiv.injective.eq_iff.symm

@[simp] theorem deletedClusterBottomEndEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (endEdge : Definition57DeletedTargetClusterBottomEnd source cluster) :
    (deletedClusterBottomEndEquivOfDataIso iso cluster endEdge).1 =
      iso.incidenceIso.bottomEndEquiv endEdge.1 :=
  rfl

/-- Top-end fiber transport over the exact quotient cluster image. -/
def deletedClusterTopEndEquivOfDataIso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterTopEnd source cluster ≃
      Definition57DeletedTargetClusterTopEnd target
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.topEndEquiv fun endEdge => by
    rw [RawIncidenceIso.coe_topEndEquiv,
      ← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    exact iso.incidenceIso.deletedClusterEquiv.injective.eq_iff.symm

@[simp] theorem deletedClusterTopEndEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (endEdge : Definition57DeletedTargetClusterTopEnd source cluster) :
    (deletedClusterTopEndEquivOfDataIso iso cluster endEdge).1 =
      iso.incidenceIso.topEndEquiv endEdge.1 :=
  rfl

/-- Membership of an atom in a deleted cluster is preserved and reflected by
an exact ambient molecule-data isomorphism. -/
theorem atomBelongsToDeletedCluster_dataIso_iff
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (atom : source.incidence.Atom) :
    Definition57AtomBelongsToDeletedTargetCluster source cluster atom ↔
      Definition57AtomBelongsToDeletedTargetCluster target
        (iso.incidenceIso.deletedClusterEquiv cluster)
        (iso.incidenceIso.atomEquiv atom) := by
  constructor
  · rintro ⟨port, hAtom, hCluster⟩
    refine ⟨iso.incidenceIso.portEquiv port, ?_, ?_⟩
    · rw [iso.incidenceIso.portAtom_map, hAtom]
    · rw [iso.incidenceIso.portEdge_map,
        ← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge, hCluster]
  · rintro ⟨targetPort, hAtom, hCluster⟩
    let sourcePort := iso.incidenceIso.portEquiv.symm targetPort
    have hPort : iso.incidenceIso.portEquiv sourcePort = targetPort :=
      iso.incidenceIso.portEquiv.apply_symm_apply targetPort
    refine ⟨sourcePort, ?_, ?_⟩
    · apply iso.incidenceIso.atomEquiv.injective
      rw [← iso.incidenceIso.portAtom_map, hPort, hAtom]
    · apply iso.incidenceIso.deletedClusterEquiv.injective
      rw [iso.incidenceIso.deletedClusterEquiv_clusterOfEdge,
        ← iso.incidenceIso.portEdge_map, hPort, hCluster]

/-- Raw-atom fiber transport over the exact quotient cluster image. -/
def deletedClusterAtomEquivOfDataIso {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterAtom source cluster ≃
      Definition57DeletedTargetClusterAtom target
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.atomEquiv
    (atomBelongsToDeletedCluster_dataIso_iff iso cluster)

@[simp] theorem deletedClusterAtomEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (atom : Definition57DeletedTargetClusterAtom source cluster) :
    (deletedClusterAtomEquivOfDataIso iso cluster atom).1 =
      iso.incidenceIso.atomEquiv atom.1 :=
  rfl

/-- The bottom-end definition of a line's deleted-cluster owner commutes with
an exact ambient isomorphism; the two well-formedness proofs are identified
only by proof irrelevance. -/
theorem deletedTargetClusterOfLine_dataIso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (line : source.incidence.Line) :
    definition57DeletedTargetClusterOfLine target targetWellFormed
        (iso.incidenceIso.lineEquiv line) =
      iso.incidenceIso.deletedClusterEquiv
        (definition57DeletedTargetClusterOfLine source sourceWellFormed
          line) := by
  have hEnds :
      iso.incidenceIso.lineEndWellFormed
          sourceWellFormed.lineEndWellFormed =
        targetWellFormed.lineEndWellFormed :=
    Subsingleton.elim _ _
  unfold definition57DeletedTargetClusterOfLine
  rw [← hEnds, iso.incidenceIso.bottomEndOf_map,
    RawIncidenceIso.coe_bottomEndEquiv,
    ← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge]

/-- Particle-line fiber transport over the exact quotient cluster image. -/
def deletedClusterLineEquivOfDataIso {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterLine source sourceWellFormed cluster ≃
      Definition57DeletedTargetClusterLine target targetWellFormed
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.lineEquiv fun line => by
    rw [deletedTargetClusterOfLine_dataIso iso sourceWellFormed
      targetWellFormed]
    exact iso.incidenceIso.deletedClusterEquiv.injective.eq_iff.symm

@[simp] theorem deletedClusterLineEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (cluster : source.incidence.DeletedCluster)
    (line : Definition57DeletedTargetClusterLine source sourceWellFormed
      cluster) :
    (deletedClusterLineEquivOfDataIso iso sourceWellFormed targetWellFormed
      cluster line).1 = iso.incidenceIso.lineEquiv line.1 :=
  rfl

/-- Internal initial-link membership in a deleted cluster is preserved and
reflected by an exact ambient molecule-data isomorphism. -/
theorem linkBelongsToDeletedCluster_dataIso_iff
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (link : source.incidence.Link) :
    Definition57LinkBelongsToDeletedTargetCluster source cluster link ↔
      Definition57LinkBelongsToDeletedTargetCluster target
        (iso.incidenceIso.deletedClusterEquiv cluster)
        (iso.incidenceIso.linkEquiv link) := by
  unfold Definition57LinkBelongsToDeletedTargetCluster
  constructor
  · intro hsource targetEnd htargetIncident
    change target.links.EndIncident
      (iso.incidenceIso.linkEquiv link) targetEnd at htargetIncident
    let sourceEnd := iso.incidenceIso.bottomEndEquiv.symm targetEnd
    have hEnd : iso.incidenceIso.bottomEndEquiv sourceEnd = targetEnd :=
      iso.incidenceIso.bottomEndEquiv.apply_symm_apply targetEnd
    have hsourceIncident : sourceEnd ∈ source.links.linkEnds link :=
      (iso.endIncident_iff link sourceEnd).mp (by
        simpa [hEnd] using htargetIncident)
    have howner := hsource sourceEnd hsourceIncident
    rw [← hEnd, RawIncidenceIso.coe_bottomEndEquiv,
      ← iso.incidenceIso.deletedClusterEquiv_clusterOfEdge, howner]
  · intro htarget sourceEnd hsourceIncident
    have htargetIncident :
        iso.incidenceIso.bottomEndEquiv sourceEnd ∈
          target.links.linkEnds (iso.incidenceIso.linkEquiv link) :=
      (iso.endIncident_iff link sourceEnd).mpr hsourceIncident
    have howner := htarget
      (iso.incidenceIso.bottomEndEquiv sourceEnd) htargetIncident
    apply iso.incidenceIso.deletedClusterEquiv.injective
    rw [iso.incidenceIso.deletedClusterEquiv_clusterOfEdge]
    simpa only [RawIncidenceIso.coe_bottomEndEquiv] using howner

/-- Internal initial-link fiber transport over the exact quotient cluster
image. -/
def deletedClusterLinkEquivOfDataIso {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterLink source cluster ≃
      Definition57DeletedTargetClusterLink target
        (iso.incidenceIso.deletedClusterEquiv cluster) :=
  Equiv.subtypeEquiv iso.incidenceIso.linkEquiv
    (linkBelongsToDeletedCluster_dataIso_iff iso cluster)

@[simp] theorem deletedClusterLinkEquivOfDataIso_val
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (cluster : source.incidence.DeletedCluster)
    (link : Definition57DeletedTargetClusterLink source cluster) :
    (deletedClusterLinkEquivOfDataIso iso cluster link).1 =
      iso.incidenceIso.linkEquiv link.1 :=
  rfl

/-- The transitive parent order is preserved and reflected by an exact raw
incidence isomorphism. -/
theorem precedes_dataIso_iff {source target : MoleculeData}
    (iso : MoleculeDataIso source target)
    (first second : source.incidence.Atom) :
    target.incidence.Precedes (iso.incidenceIso.atomEquiv first)
        (iso.incidenceIso.atomEquiv second) ↔
      source.incidence.Precedes first second := by
  constructor
  · intro htarget
    have pull : ∀ {lower upper : target.incidence.Atom},
        target.incidence.Precedes lower upper →
          source.incidence.Precedes
            (iso.incidenceIso.atomEquiv.symm lower)
            (iso.incidenceIso.atomEquiv.symm upper) := by
      intro lower upper h
      induction h with
      | single hparent =>
          exact Relation.TransGen.single
            (iso.incidenceIso.symm.parent hparent)
      | tail _ hparent ih =>
          exact Relation.TransGen.tail ih
            (iso.incidenceIso.symm.parent hparent)
    have hpulled := pull htarget
    simpa using hpulled
  · intro hsource
    have push : ∀ {lower upper : source.incidence.Atom},
        source.incidence.Precedes lower upper →
          target.incidence.Precedes
            (iso.incidenceIso.atomEquiv lower)
            (iso.incidenceIso.atomEquiv upper) := by
      intro lower upper h
      induction h with
      | single hparent =>
          exact Relation.TransGen.single (iso.incidenceIso.parent hparent)
      | tail _ hparent ih =>
          exact Relation.TransGen.tail ih (iso.incidenceIso.parent hparent)
    exact push hsource

/-- The seven raw carriers of one deleted cluster, transported through a
complete ambient `MoleculeDataIso`, together with all primitive laws needed
by the target half of `Definition57ExactClusterReconstruction`.  Link ends
are stated on the raw end carrier; every end of a source cluster link belongs
to the source cluster by definition. -/
structure DeletedClusterCarrierIso
    (source target : MoleculeData)
    (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (sourceCluster : source.incidence.DeletedCluster)
    (targetCluster : target.incidence.DeletedCluster) where
  atomEquiv : Definition57DeletedTargetClusterAtom source sourceCluster ≃
    Definition57DeletedTargetClusterAtom target targetCluster
  edgeEquiv : Definition57DeletedTargetClusterEdge source sourceCluster ≃
    Definition57DeletedTargetClusterEdge target targetCluster
  portEquiv : Definition57DeletedTargetClusterPort source sourceCluster ≃
    Definition57DeletedTargetClusterPort target targetCluster
  lineEquiv :
    Definition57DeletedTargetClusterLine source sourceWellFormed
        sourceCluster ≃
      Definition57DeletedTargetClusterLine target targetWellFormed
        targetCluster
  bottomEndEquiv :
    Definition57DeletedTargetClusterBottomEnd source sourceCluster ≃
      Definition57DeletedTargetClusterBottomEnd target targetCluster
  topEndEquiv : Definition57DeletedTargetClusterTopEnd source sourceCluster ≃
    Definition57DeletedTargetClusterTopEnd target targetCluster
  linkEquiv : Definition57DeletedTargetClusterLink source sourceCluster ≃
    Definition57DeletedTargetClusterLink target targetCluster
  targetCluster_eq : targetCluster =
    iso.incidenceIso.deletedClusterEquiv sourceCluster
  atomEquiv_val : ∀ atom,
    (atomEquiv atom).1 = iso.incidenceIso.atomEquiv atom.1
  edgeEquiv_val : ∀ edge,
    (edgeEquiv edge).1 = iso.incidenceIso.edgeEquiv edge.1
  portEquiv_val : ∀ port,
    (portEquiv port).1 = iso.incidenceIso.portEquiv port.1
  lineEquiv_val : ∀ line,
    (lineEquiv line).1 = iso.incidenceIso.lineEquiv line.1
  bottomEndEquiv_val : ∀ endEdge,
    (bottomEndEquiv endEdge).1 = iso.incidenceIso.bottomEndEquiv endEdge.1
  topEndEquiv_val : ∀ endEdge,
    (topEndEquiv endEdge).1 = iso.incidenceIso.topEndEquiv endEdge.1
  linkEquiv_val : ∀ link,
    (linkEquiv link).1 = iso.incidenceIso.linkEquiv link.1
  atomKind_map : ∀ atom,
    target.incidence.atomKind (atomEquiv atom).1 =
      source.incidence.atomKind atom.1
  edgeForm_map : ∀ edge,
    target.incidence.edgeForm (edgeEquiv edge).1 =
      source.incidence.edgeForm edge.1
  portEdge_map : ∀ port,
    target.incidence.portEdge (portEquiv port).1 =
      (edgeEquiv ⟨source.incidence.portEdge port.1, port.2⟩).1
  portAtom_map : ∀ port,
    target.incidence.portAtom (portEquiv port).1 =
      (atomEquiv ⟨source.incidence.portAtom port.1, by
        rcases port.2 with hcluster
        refine ⟨port.1, rfl, hcluster⟩⟩).1
  portSide_map : ∀ port,
    target.incidence.portSide (portEquiv port).1 =
      source.incidence.portSide port.1
  lineOfEdge_map : ∀ edge,
    target.incidence.lineOfEdge (edgeEquiv edge).1 =
      (lineEquiv ⟨source.incidence.lineOfEdge edge.1, by
        unfold definition57DeletedTargetClusterOfLine
        refine (RawIncidence.deletedClusterOfEdge_eq_of_lineOfEdge_eq
          source.incidence sourceWellFormed.linePathWellFormed ?_).trans
            edge.2
        exact sourceWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf
          (source.incidence.lineOfEdge edge.1)⟩).1
  bounds_eq : source.layers.bounds = target.layers.bounds
  atomLayer_map : ∀ atom,
    (target.layers.atomLayer (atomEquiv atom).1).1 =
      (source.layers.atomLayer atom.1).1
  startLayer_map : ∀ line,
    (target.layers.startLayer (lineEquiv line).1).1 =
      (source.layers.startLayer line.1).1
  finishLayer_map : ∀ line,
    FinishLayer.exactCode
        (target.layers.finishLayer (lineEquiv line).1) =
      FinishLayer.exactCode (source.layers.finishLayer line.1)
  bottomEnd_edge_map : ∀ endEdge,
    (bottomEndEquiv endEdge).1.1 = (edgeEquiv ⟨endEdge.1.1, endEdge.2⟩).1
  topEnd_edge_map : ∀ endEdge,
    (topEndEquiv endEdge).1.1 = (edgeEquiv ⟨endEdge.1.1, endEdge.2⟩).1
  linkEnds_map : ∀ link,
    target.links.linkEnds (linkEquiv link).1 =
      Sym2.map iso.incidenceIso.bottomEndEquiv
        (source.links.linkEnds link.1)
  precedes_iff : ∀ first second,
    target.incidence.Precedes (atomEquiv first).1 (atomEquiv second).1 ↔
      source.incidence.Precedes first.1 second.1
  isRootLine_iff : ∀ line,
    target.layers.IsRootLine (lineEquiv line).1 ↔
      source.layers.IsRootLine line.1

/-- Every exact ambient molecule-data isomorphism restricts to the complete
seven-carrier deleted-cluster package, with all primitive incidence, layer,
end, link, order, and root laws. -/
def deletedClusterCarrierIsoOfDataIso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (sourceWellFormed : source.WellFormed)
    (targetWellFormed : target.WellFormed)
    (cluster : source.incidence.DeletedCluster) :
    DeletedClusterCarrierIso source target iso sourceWellFormed
      targetWellFormed cluster
        (iso.incidenceIso.deletedClusterEquiv cluster) where
  atomEquiv := deletedClusterAtomEquivOfDataIso iso cluster
  edgeEquiv := deletedClusterEdgeEquivOfDataIso iso cluster
  portEquiv := deletedClusterPortEquivOfDataIso iso cluster
  lineEquiv := deletedClusterLineEquivOfDataIso iso sourceWellFormed
    targetWellFormed cluster
  bottomEndEquiv := deletedClusterBottomEndEquivOfDataIso iso cluster
  topEndEquiv := deletedClusterTopEndEquivOfDataIso iso cluster
  linkEquiv := deletedClusterLinkEquivOfDataIso iso cluster
  targetCluster_eq := rfl
  atomEquiv_val atom := deletedClusterAtomEquivOfDataIso_val iso cluster atom
  edgeEquiv_val edge := deletedClusterEdgeEquivOfDataIso_val iso cluster edge
  portEquiv_val port := deletedClusterPortEquivOfDataIso_val iso cluster port
  lineEquiv_val line := deletedClusterLineEquivOfDataIso_val iso
    sourceWellFormed targetWellFormed cluster line
  bottomEndEquiv_val endEdge :=
    deletedClusterBottomEndEquivOfDataIso_val iso cluster endEdge
  topEndEquiv_val endEdge :=
    deletedClusterTopEndEquivOfDataIso_val iso cluster endEdge
  linkEquiv_val link := deletedClusterLinkEquivOfDataIso_val iso cluster link
  atomKind_map atom := by
    change target.incidence.atomKind
        (iso.incidenceIso.atomEquiv atom.1) =
      source.incidence.atomKind atom.1
    exact iso.incidenceIso.atomKind_map atom.1
  edgeForm_map edge := by
    change target.incidence.edgeForm
        (iso.incidenceIso.edgeEquiv edge.1) =
      source.incidence.edgeForm edge.1
    exact iso.incidenceIso.edgeForm_map edge.1
  portEdge_map port := by
    change target.incidence.portEdge
        (iso.incidenceIso.portEquiv port.1) =
      iso.incidenceIso.edgeEquiv
        (source.incidence.portEdge port.1)
    exact iso.incidenceIso.portEdge_map port.1
  portAtom_map port := by
    change target.incidence.portAtom
        (iso.incidenceIso.portEquiv port.1) =
      iso.incidenceIso.atomEquiv
        (source.incidence.portAtom port.1)
    exact iso.incidenceIso.portAtom_map port.1
  portSide_map port := by
    change target.incidence.portSide
        (iso.incidenceIso.portEquiv port.1) =
      source.incidence.portSide port.1
    exact iso.incidenceIso.portSide_map port.1
  lineOfEdge_map edge := by
    change target.incidence.lineOfEdge
        (iso.incidenceIso.edgeEquiv edge.1) =
      iso.incidenceIso.lineEquiv
        (source.incidence.lineOfEdge edge.1)
    exact iso.incidenceIso.lineOfEdge_map edge.1
  bounds_eq := iso.bounds_eq
  atomLayer_map atom := iso.atomLayer_map atom.1
  startLayer_map line := iso.startLayer_map line.1
  finishLayer_map line := iso.finishLayer_map line.1
  bottomEnd_edge_map endEdge := by
    exact RawIncidenceIso.coe_bottomEndEquiv iso.incidenceIso endEdge.1
  topEnd_edge_map endEdge := by
    exact RawIncidenceIso.coe_topEndEquiv iso.incidenceIso endEdge.1
  linkEnds_map link := iso.linkEnds_map link.1
  precedes_iff first second :=
    precedes_dataIso_iff iso first.1 second.1
  isRootLine_iff line := iso.isRootLine_iff line.1

end Definition57TerminalReconstruction

open Definition57TerminalReconstruction

/-! ## Exact target-cluster fibers of the canonical terminal union -/

/-- The complete seven-carrier cluster package from the canonical terminal
disjoint union to the actual recursively selected terminal target.  This is
unconditional for the explicit recursion used by
`AllODeletion.disjointUnionToCMolecule`; no deletion-order diamond criterion
is needed. -/
def definition57DisjointUnionTerminalClusterCarrierIso
    {leftSource leftTarget rightSource rightTarget : MoleculeData}
    (leftDeletion : AllODeletion leftSource leftTarget)
    (rightDeletion : AllODeletion rightSource rightTarget)
    (boundsEq : leftSource.layers.bounds = rightSource.layers.bounds)
    (cluster :
      (MoleculeData.disjointUnionData leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion
          boundsEq)).incidence.DeletedCluster) :
    DeletedClusterCarrierIso
      (MoleculeData.disjointUnionData leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion
          boundsEq))
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).target
      (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
        rightDeletion boundsEq)
      (MoleculeData.disjointUnionData_wellFormed leftTarget rightTarget
        (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion
          boundsEq)
        leftDeletion.target_wellFormed rightDeletion.target_wellFormed)
      (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
        boundsEq).deletion.target_wellFormed
      cluster
      ((AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
        rightDeletion boundsEq).incidenceIso.deletedClusterEquiv cluster) :=
  deletedClusterCarrierIsoOfDataIso
    (AllODeletion.disjointUnionToCMoleculeTargetIso leftDeletion
      rightDeletion boundsEq)
    (MoleculeData.disjointUnionData_wellFormed leftTarget rightTarget
      (AllODeletion.terminalDisjointBoundsEq leftDeletion rightDeletion
        boundsEq)
      leftDeletion.target_wellFormed rightDeletion.target_wellFormed)
    (AllODeletion.disjointUnionToCMolecule leftDeletion rightDeletion
      boundsEq).deletion.target_wellFormed
    cluster

/-- Raw edges of a left terminal deleted cluster are exactly the raw edges
of its injected cluster in the canonical terminal disjoint union. -/
def definition57TerminalDisjointUnionClusterEdgeEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterEdge left cluster ≃
      Definition57DeletedTargetClusterEdge
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionEdgeEquiv left.incidence right.incidence)
    (fun edge => left.incidence.deletedClusterOfEdge edge = cluster)
    (fun edge =>
      (RawIncidence.disjointUnion left.incidence right.incidence).deletedClusterOfEdge
          edge =
        RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster)
    (fun edge => by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence edge) =
            RawIncidence.disjointUnionDeletedClusterInl
              left.incidence right.incidence cluster ↔
          left.incidence.deletedClusterOfEdge edge = cluster
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInl_injective
        left.incidence right.incidence).eq_iff)
    (fun edge h => by
      change
        ((RawIncidence.disjointUnion left.incidence right.incidence).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence edge) =
          RawIncidence.disjointUnionDeletedClusterInl
            left.incidence right.incidence cluster) at h
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge] at h
      exact (RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence cluster
        (right.incidence.deletedClusterOfEdge edge)) h.symm)

/-- Right-cluster raw-edge counterpart. -/
def definition57TerminalDisjointUnionClusterEdgeEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterEdge right cluster ≃
      Definition57DeletedTargetClusterEdge
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionEdgeEquiv left.incidence right.incidence)
    (fun edge => right.incidence.deletedClusterOfEdge edge = cluster)
    (fun edge =>
      (RawIncidence.disjointUnion left.incidence right.incidence).deletedClusterOfEdge
          edge =
        RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster)
    (fun edge => by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence).deletedClusterOfEdge
            (RawIncidence.inrEdge left.incidence right.incidence edge) =
            RawIncidence.disjointUnionDeletedClusterInr
              left.incidence right.incidence cluster ↔
          right.incidence.deletedClusterOfEdge edge = cluster
      rw [← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInr_injective
        left.incidence right.incidence).eq_iff)
    (fun edge h => by
      change
        ((RawIncidence.disjointUnion left.incidence right.incidence).deletedClusterOfEdge
            (RawIncidence.inlEdge left.incidence right.incidence edge) =
          RawIncidence.disjointUnionDeletedClusterInr
            left.incidence right.incidence cluster) at h
      rw [← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge] at h
      exact (RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence
        (left.incidence.deletedClusterOfEdge edge) cluster) h)

/-- Raw ports of a left terminal deleted cluster are exactly the raw ports
of its injected cluster in the canonical terminal disjoint union. -/
def definition57TerminalDisjointUnionClusterPortEquiv_inl
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : left.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterPort left cluster ≃
      Definition57DeletedTargetClusterPort
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster) :=
  leftSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionPortEquiv left.incidence right.incidence)
    (fun port => left.incidence.deletedClusterOfEdge
      (left.incidence.portEdge port) = cluster)
    (fun port =>
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          ((RawIncidence.disjointUnion left.incidence right.incidence
            ).portEdge port) =
        RawIncidence.disjointUnionDeletedClusterInl
          left.incidence right.incidence cluster)
    (fun port => by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            ((RawIncidence.disjointUnion left.incidence right.incidence
              ).portEdge
                (RawIncidence.inlPort left.incidence right.incidence port)) =
            RawIncidence.disjointUnionDeletedClusterInl
              left.incidence right.incidence cluster ↔
          left.incidence.deletedClusterOfEdge
            (left.incidence.portEdge port) = cluster
      rw [RawIncidence.disjointUnion_portEdge_inl,
        ← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInl_injective
        left.incidence right.incidence).eq_iff)
    (fun port h => by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            ((RawIncidence.disjointUnion left.incidence right.incidence
              ).portEdge
                (RawIncidence.inrPort left.incidence right.incidence port)) =
            RawIncidence.disjointUnionDeletedClusterInl
              left.incidence right.incidence cluster at h
      rw [RawIncidence.disjointUnion_portEdge_inr,
        ← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge] at h
      exact (RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence cluster
        (right.incidence.deletedClusterOfEdge
          (right.incidence.portEdge port))) h.symm)

/-- Right-cluster raw-port counterpart. -/
def definition57TerminalDisjointUnionClusterPortEquiv_inr
    (left right : MoleculeData)
    (boundsEq : left.layers.bounds = right.layers.bounds)
    (cluster : right.incidence.DeletedCluster) :
    Definition57DeletedTargetClusterPort right cluster ≃
      Definition57DeletedTargetClusterPort
        (MoleculeData.disjointUnionData left right boundsEq)
        (RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster) :=
  rightSubtypeEquivOfSumEquiv
    (RawIncidence.disjointUnionPortEquiv left.incidence right.incidence)
    (fun port => right.incidence.deletedClusterOfEdge
      (right.incidence.portEdge port) = cluster)
    (fun port =>
      (RawIncidence.disjointUnion left.incidence right.incidence
        ).deletedClusterOfEdge
          ((RawIncidence.disjointUnion left.incidence right.incidence
            ).portEdge port) =
        RawIncidence.disjointUnionDeletedClusterInr
          left.incidence right.incidence cluster)
    (fun port => by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            ((RawIncidence.disjointUnion left.incidence right.incidence
              ).portEdge
                (RawIncidence.inrPort left.incidence right.incidence port)) =
            RawIncidence.disjointUnionDeletedClusterInr
              left.incidence right.incidence cluster ↔
          right.incidence.deletedClusterOfEdge
            (right.incidence.portEdge port) = cluster
      rw [RawIncidence.disjointUnion_portEdge_inr,
        ← RawIncidence.disjointUnionDeletedClusterInr_clusterOfEdge]
      exact (RawIncidence.disjointUnionDeletedClusterInr_injective
        left.incidence right.incidence).eq_iff)
    (fun port h => by
      change
        (RawIncidence.disjointUnion left.incidence right.incidence
          ).deletedClusterOfEdge
            ((RawIncidence.disjointUnion left.incidence right.incidence
              ).portEdge
                (RawIncidence.inlPort left.incidence right.incidence port)) =
            RawIncidence.disjointUnionDeletedClusterInr
              left.incidence right.incidence cluster at h
      rw [RawIncidence.disjointUnion_portEdge_inl,
        ← RawIncidence.disjointUnionDeletedClusterInl_clusterOfEdge] at h
      exact (RawIncidence.disjointUnionDeletedClusterInl_ne_inr
        left.incidence right.incidence
        (left.incidence.deletedClusterOfEdge
          (left.incidence.portEdge port)) cluster) h)

end

end Boltzmann.HardSphere
