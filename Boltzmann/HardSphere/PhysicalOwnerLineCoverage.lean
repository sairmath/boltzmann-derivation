module

public import Boltzmann.HardSphere.PhysicalOwnerRootLabels
public import Boltzmann.HardSphere.Definition529ActualComponentCarrierBoundary

/-!
# Full physical particle coverage of an actual retained owner

The existing physical owner line embedding is onto the ENTIRE sparse
original-base restriction, not only its surviving external root lines.
The exact rooted owner region, the actual creation trace, and the actual
retained restriction prove coverage. No line-surjectivity or further
retained-molecule alignment premise is supplied. Atom-free lines and empty
residual components use the same complete-component argument.

Consequently the actual retained owner and its sparse base have exactly
the same original physical label set. The already constructed actual
equation-(5.10) boundary's particle subset is exactly this set inside the
original `[N]`. The line equivalence has the literal existing embedding
as its forward map; no particle or root labels are renumbered.

The supplied physical split/retained link remains explicit. Nothing here
identifies serial source edges, assumes an inverse source-deleted-edge
map, constructs local associated dynamics, or asserts semantic
restriction closure or a complete local equation-(5.29) boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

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
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "PhysicalBase" => link.physicalOwnerBaseMolecule Hprev part
local notation "OwnerM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "OwnerRestriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part
local notation "BaseRestriction" => canonicalComponentRestrictionRealization
  (LabeledMolecule.wellFormed (definition510BaseLabeledMolecule Base)) Region

private theorem rootedBaseLine_label_mem_retained
    (line : (Base).1.data.incidence.Line)
    (rooted : (Base).1.data.incidence.moleculeComponentOfLine
      (Base).1.wellFormed.lineEndWellFormed line ∈
        (Data).rootedComponentUnion (Forest).1) :
    definition510BaseLineLabeling Base line ∈ (Retained).molecule.labels.labelSet := by
  let targetLine := split.trace.chain.lineToStartEquiv.symm line
  have clusterRetained :
      definition57ExactClusterOfLine split.source.2.2.1 targetLine ∈
        split.trace.targetRetainedDeletedClusters s_le_N := by
    apply (split.trace.mem_targetRetainedDeletedClusters_iff_base_mem_rootedComponentUnion
      s_le_N _).mpr
    rw [split.trace.baseClusterEquivTargetDeletedCluster_symm_clusterOfLine]
    simpa only [targetLine, Equiv.apply_symm_apply] using rooted
  have lineRetained : targetLine ∈ split.trace.targetRetainedLines s_le_N := by
    apply (split.trace.mem_targetRetainedLines_iff s_le_N targetLine).mpr
    have componentRetained := (split.trace.mem_targetRetainedDeletedClusters_iff
      s_le_N (definition57ExactClusterOfLine split.source.2.2.1 targetLine)).mp
        clusterRetained
    rwa [definition57ExactComponentOfCluster_clusterOfLine] at componentRetained
  have targetLabel : split.source.2.2.1.labels targetLine =
      definition510BaseLineLabeling Base line := by
    calc
      split.source.2.2.1.labels targetLine =
          definition510BaseLineLabeling Base
            (split.trace.chain.lineToStartEquiv targetLine) :=
        split.trace.chain.label_lineToStartEquiv targetLine
      _ = _ := congrArg (definition510BaseLineLabeling Base)
        (split.trace.chain.lineToStartEquiv.apply_symm_apply line)
  have labelMember : definition510BaseLineLabeling Base line ∈
      split.realization.retained.labels.labelSet :=
    (split.realization.mem_retainedLabelSet_iff _).mpr
      ⟨targetLine, lineRetained, targetLabel⟩
  have labelsEqual := congrArg
    (fun molecule : Definition57OneLayerMolecule ell => molecule.molecule.labels.labelSet)
    link.retained_eq
  change (Retained).molecule.labels.labelSet =
    split.realization.retained.labels.labelSet at labelsEqual
  rw [labelsEqual]
  exact labelMember

/-- EVERY sparse physical base line is the literal ancestor of an actual
retained owner line. Coverage is proved, including nonroot and atom-free lines. -/
theorem physicalOwnerLineEmbedding_surjective :
    Function.Surjective (link.physicalOwnerLineEmbedding Hprev part) := by
  intro line
  let sourceLine := (BaseRestriction).lineEquiv.symm line
  have regionMember : (Base).1.data.incidence.moleculeComponentOfLine
      (Base).1.wellFormed.lineEndWellFormed sourceLine.1 ∈ Region :=
    (BaseRestriction).sourceComponentOf_targetLine_mem line
  have rooted := (link.mem_retainedOwnerBaseRegion_iff Hprev part _).mp regionMember
  have labelMember := rootedBaseLine_label_mem_retained link sourceLine.1 rooted.1
  obtain ⟨originalLine, originalLabel⟩ :=
    ((Retained).molecule.labels.mem_labelSet _).mp labelMember
  have sourceEqual : link.realization.lineEmbedding originalLine = sourceLine.1 := by
    apply (definition510BaseLineLabeling Base).injective
    exact (link.realization.lineLabel_eq originalLine).symm.trans originalLabel
  have readerMember : link.retainedClusterBaseReader
      (definition57ExactClusterOfLine (Retained).molecule originalLine) ∈ Region := by
    rw [link.retainedClusterBaseReader_clusterOfLine,
      ← link.lineEmbedding_eq_actualTrace originalLine, sourceEqual]
    exact regionMember
  have selected : definition57ExactComponentOfLine (Retained).molecule originalLine ∈
      definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part := by
    have owner := (link.retainedClusterBaseReader_mem_region_iff Hprev part
      (definition57ExactClusterOfLine (Retained).molecule originalLine)).mp readerMember
    change definition57ExactComponentOfCluster (Retained).molecule
      (definition57ExactClusterOfLine (Retained).molecule originalLine) ∈
        definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part
      at owner
    rwa [definition57ExactComponentOfCluster_clusterOfLine] at owner
  let ownerSourceLine : ComponentRestrictionLine (Retained).molecule.data
      (Retained).molecule.wellFormed.lineEndWellFormed
      (definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part) :=
    ⟨originalLine, ((Retained).molecule.data.mem_linesInMoleculeComponents_iff
      (Retained).molecule.wellFormed.lineEndWellFormed _ originalLine).mpr selected⟩
  refine ⟨(OwnerRestriction).lineEquiv ownerSourceLine, ?_⟩
  apply (PhysicalBase).labels.injective
  calc
    (PhysicalBase).labels (link.physicalOwnerLineEmbedding Hprev part
        ((OwnerRestriction).lineEquiv ownerSourceLine)) =
        (OwnerM).molecule.labels ((OwnerRestriction).lineEquiv ownerSourceLine) :=
      (link.physicalOwnerLineEmbedding_label Hprev part _).symm
    _ = (Retained).molecule.labels
        ((OwnerRestriction).lineEquiv.symm ((OwnerRestriction).lineEquiv ownerSourceLine)).1 := by
      rw [definition514ActualComponentRestriction_line_source]
      exact (definition514ComponentLineEmbedding_label
        link.realization.retainedExactFAtRoot Hprev part _).symm
    _ = (Retained).molecule.labels originalLine := by
      rw [Equiv.symm_apply_apply]
    _ = definition510BaseLineLabeling Base sourceLine.1 := originalLabel
    _ = (PhysicalBase).labels line :=
      (definition510RestrictionLineLabel_source
        (base := Base) (target := PhysicalBase) (selected := Region)
        BaseRestriction
        (fun source => componentRestrictionLabeling_naming
          (definition510BaseLabeledMolecule Base) Region source) line).symm

/-- The full line equivalence has the ALREADY EXISTING literal physical
embedding as its forward map; only the inverse's existence is newly proved. -/
def physicalOwnerLineEquiv :
    (OwnerM).molecule.data.incidence.Line ≃ (PhysicalBase).data.incidence.Line :=
  Equiv.ofBijective (link.physicalOwnerLineEmbedding Hprev part)
    ⟨(link.physicalOwnerLineEmbedding Hprev part).injective,
      link.physicalOwnerLineEmbedding_surjective Hprev part⟩

/-- The forward line reader is unchanged. -/
theorem physicalOwnerLineEquiv_apply
    (line : (OwnerM).molecule.data.incidence.Line) :
    link.physicalOwnerLineEquiv Hprev part line =
      link.physicalOwnerLineEmbedding Hprev part line := rfl

/-- Every inverse line reads back to the SAME given sparse base line. -/
theorem physicalOwnerLineEquiv_symm_apply
    (line : (PhysicalBase).data.incidence.Line) :
    link.physicalOwnerLineEmbedding Hprev part
        ((link.physicalOwnerLineEquiv Hprev part).symm line) = line :=
  (link.physicalOwnerLineEquiv Hprev part).apply_symm_apply line

/-- The ENTIRE physical label set, not merely its external roots, is the
same on the actual retained owner and its sparse original-base restriction. -/
theorem physicalOwner_labelSet :
    (OwnerM).molecule.labels.labelSet = (PhysicalBase).labels.labelSet := by
  ext label
  rw [(OwnerM).molecule.labels.mem_labelSet, (PhysicalBase).labels.mem_labelSet]
  constructor
  · rintro ⟨line, labelEqual⟩
    exact ⟨link.physicalOwnerLineEmbedding Hprev part line,
      (link.physicalOwnerLineEmbedding_label Hprev part line).symm.trans labelEqual⟩
  · rintro ⟨line, labelEqual⟩
    obtain ⟨ownerLine, reader⟩ := link.physicalOwnerLineEmbedding_surjective Hprev part line
    refine ⟨ownerLine, ?_⟩
    rw [link.physicalOwnerLineEmbedding_label Hprev part ownerLine, reader]
    exact labelEqual

/-- The actual equation-(5.10) ambient subset is precisely the full sparse
base's inherited physical support INSIDE the original `[N]`. -/
theorem mem_physicalOwnerAmbientParticleSet_iff
    (label : Definition46ParticleLabel N) :
    label ∈ (link.realization.retainedActualComponentCarrierBoundary Hprev part).ambient.particleSet ↔
      label.1 ∈ (PhysicalBase).labels.labelSet := by
  let ambient := (link.realization.retainedActualComponentCarrierBoundary Hprev part).ambient
  rw [← link.physicalOwner_labelSet Hprev part]
  change label ∈ ambient.particleSet ↔ label.1 ∈ (OwnerM).molecule.labels.labelSet
  constructor
  · intro member
    obtain ⟨line, reader⟩ := ambient.lineLabelEquiv.surjective ⟨label, member⟩
    exact ((OwnerM).molecule.labels.mem_labelSet label.1).mpr
      ⟨line, (ambient.label_eq line).symm.trans
        (congrArg (fun value : Definition51SubsetLabel ambient.particleSet => value.1.1)
          reader)⟩
  · intro member
    obtain ⟨line, labelEqual⟩ := ((OwnerM).molecule.labels.mem_labelSet label.1).mp member
    have reader : (ambient.lineLabelEquiv line).1 = label :=
      Subtype.ext ((ambient.label_eq line).trans labelEqual)
    rw [← reader]
    exact (ambient.lineLabelEquiv line).2

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
