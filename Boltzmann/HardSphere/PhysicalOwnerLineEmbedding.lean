module

public import Boltzmann.HardSphere.PhysicalOwnerSourceDeletedEdge
public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports

/-!
# Literal physical owner line embedding and source-edge ownership

The actual retained owner molecule and the sparse ORIGINAL-base restriction
have different carriers. The supplied original line embedding factors
through that base restriction: exact retained-cluster ancestry proves line
membership in the rooted owner region. Its inverse reader and physical
label law keep the SAME original labels, including atom-free lines.

The local source-deleted-edge lift lies on precisely the embedded local
line. This is an on-line compatibility statement, not a claim that the
supplied original source map agrees with a creation-trace serial edge.
The existing physical split link stays explicit. No local dynamics,
independent associated transport or complete local boundary is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

private theorem restrictionDeletedEdge_on_sourceLine
    {ell : ℕ} {source target : Definition57OneLayerMolecule ell}
    {components : Finset source.molecule.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source.molecule.data
      target.molecule.data components)
    (segment : target.molecule.data.incidence.CSkeletonEdge)
    (line : target.molecule.data.incidence.Line)
    (onLine : Definition57DeletedEdgeOnLine target.molecule.data segment line) :
    Definition57DeletedEdgeOnLine source.molecule.data
      (restriction.cSkeletonEdgeEquivSelectedSource segment).1
      (restriction.lineEquiv.symm line).1 := by
  obtain ⟨edge, member, owner⟩ := onLine
  refine ⟨(restriction.edgeEquiv.symm edge).1, ?_, ?_⟩
  · rw [restriction.cSkeletonEdgeEquivSelectedSource_apply,
      restriction.cSkeletonEdgeMapSelectedSource_eq_maximalOvSegmentOf_of_mem segment member]
    exact source.molecule.data.incidence.mem_maximalOvSegmentOf _
  · have mapped := restriction.lineOfEdge_map (restriction.edgeEquiv.symm edge)
    rw [restriction.edgeEquiv.apply_symm_apply, owner] at mapped
    exact congrArg Subtype.val
      (restriction.lineEquiv.injective
        (mapped.symm.trans (restriction.lineEquiv.apply_symm_apply line).symm))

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
local notation "Retained" => link.realization.retained
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "LocalM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "RetainedRestriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part
local notation "BaseRestriction" => canonicalComponentRestrictionRealization
  (LabeledMolecule.wellFormed (definition510BaseLabeledMolecule Base)) Region

/-- The original physical ancestor of EVERY actual owner line belongs to
the exact rooted owner BASE region. No local line-coverage premise is added. -/
theorem physicalOwnerLineEmbedding_source_mem
    (line : (LocalM).molecule.data.incidence.Line) :
    link.realization.lineEmbedding ((RetainedRestriction).lineEquiv.symm line).1 ∈
      (Base).1.data.linesInMoleculeComponents
        (Base).1.wellFormed.lineEndWellFormed Region := by
  let sourceLine := (RetainedRestriction).lineEquiv.symm line
  have selected := ((Retained).molecule.data.mem_linesInMoleculeComponents_iff
    (Retained).molecule.wellFormed.lineEndWellFormed
    (definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part)
    sourceLine.1).mp sourceLine.2
  have readerMember := (link.retainedClusterBaseReader_mem_region_iff Hprev part
    (definition57ExactClusterOfLine (Retained).molecule sourceLine.1)).mpr selected
  apply ((Base).1.data.mem_linesInMoleculeComponents_iff
    (Base).1.wellFormed.lineEndWellFormed Region _).mpr
  change (Base).1.data.incidence.moleculeComponentOfLine
    (Base).1.wellFormed.lineEndWellFormed
    (link.realization.lineEmbedding sourceLine.1) ∈ Region
  rw [link.lineEmbedding_eq_actualTrace sourceLine.1]
  exact (link.retainedClusterBaseReader_clusterOfLine sourceLine.1) ▸ readerMember

/-- The existing original line embedding, factored through the canonical
sparse owner BASE with its inherited physical labels. -/
def physicalOwnerLineEmbedding :
    (LocalM).molecule.data.incidence.Line ↪
      (link.physicalOwnerBaseMolecule Hprev part).data.incidence.Line where
  toFun line := (BaseRestriction).lineEquiv
    ⟨link.realization.lineEmbedding ((RetainedRestriction).lineEquiv.symm line).1,
      link.physicalOwnerLineEmbedding_source_mem Hprev part line⟩
  inj' first second equal := by
    have decoded := congrArg
      (fun line => ((BaseRestriction).lineEquiv.symm line).1) equal
    simp only [Equiv.symm_apply_apply] at decoded
    apply (RetainedRestriction).lineEquiv.symm.injective
    apply Subtype.ext
    exact link.realization.lineEmbedding.injective decoded

/-- The full BASE inverse line reader recovers the SAME supplied original
physical ancestor of the actual retained restriction's decoded line. -/
theorem physicalOwnerLineEmbedding_decode
    (line : (LocalM).molecule.data.incidence.Line) :
    ((BaseRestriction).lineEquiv.symm
        (link.physicalOwnerLineEmbedding Hprev part line)).1 =
      link.realization.lineEmbedding ((RetainedRestriction).lineEquiv.symm line).1 := by
  exact congrArg Subtype.val ((BaseRestriction).lineEquiv.symm_apply_apply
    ⟨link.realization.lineEmbedding ((RetainedRestriction).lineEquiv.symm line).1,
      link.physicalOwnerLineEmbedding_source_mem Hprev part line⟩)

/-- Physical labels are unchanged; neither carrier is renumbered by its
cardinality or by its intrinsic roots. -/
theorem physicalOwnerLineEmbedding_label
    (line : (LocalM).molecule.data.incidence.Line) :
    (LocalM).molecule.labels line =
      (link.physicalOwnerBaseMolecule Hprev part).labels
        (link.physicalOwnerLineEmbedding Hprev part line) := by
  calc
    (LocalM).molecule.labels line =
        (Retained).molecule.labels ((RetainedRestriction).lineEquiv.symm line).1 := by
      rw [definition514ActualComponentRestriction_line_source]
      exact (definition514ComponentLineEmbedding_label
        link.realization.retainedExactFAtRoot Hprev part line).symm
    _ = definition510BaseLineLabeling Base
        (link.realization.lineEmbedding ((RetainedRestriction).lineEquiv.symm line).1) :=
      link.realization.lineLabel_eq _
    _ = _ := (componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule Base) Region
      ⟨link.realization.lineEmbedding ((RetainedRestriction).lineEquiv.symm line).1,
        link.physicalOwnerLineEmbedding_source_mem Hprev part line⟩).symm

/-- The literal lifted source edge is on exactly the embedded local line.
Only line ownership is asserted; the original raw edge remains unchanged. -/
theorem physicalOwnerSourceDeletedEdge_on_line
    (segment : (LocalM).molecule.data.incidence.CSkeletonEdge)
    (line : (LocalM).molecule.data.incidence.Line)
    (onLine : Definition57DeletedEdgeOnLine (LocalM).molecule.data segment line) :
    (link.physicalOwnerBaseMolecule Hprev part).data.incidence.lineOfEdge
        (link.physicalOwnerSourceDeletedEdge Hprev part segment) =
      link.physicalOwnerLineEmbedding Hprev part line := by
  have original := link.realization.sourceDeletedEdge_on_line
    ((RetainedRestriction).cSkeletonEdgeEquivSelectedSource segment).1
    ((RetainedRestriction).lineEquiv.symm line).1
    (restrictionDeletedEdge_on_sourceLine
      (source := Retained) (target := LocalM) RetainedRestriction segment line onLine)
  unfold physicalOwnerSourceDeletedEdge physicalOwnerLineEmbedding
  rw [(BaseRestriction).lineOfEdge_map]
  apply congrArg (BaseRestriction).lineEquiv
  exact Subtype.ext original

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
