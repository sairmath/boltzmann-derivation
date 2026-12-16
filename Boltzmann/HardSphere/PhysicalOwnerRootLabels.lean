module

public import Boltzmann.HardSphere.PhysicalOwnerLineEmbedding
public import Boltzmann.HardSphere.Definition514CanonicalComponentRegularity

/-!
# Exact roots of an actual physical owner component

The intrinsic root lines of the actual retained Definition-5.14 component
correspond to the external physical root lines of its sparse ORIGINAL-base
restriction. The forward line map is exactly `physicalOwnerLineEmbedding`.
Surjectivity is proved from original retained root coverage and the exact
retained-cluster/base-region reader; it is not an additional premise.

The complete retained root-label set is the intersection of the physical
base's actual label set with the ORIGINAL `[s]`. Neither particle labels nor
root labels are renumbered. The existing canonical component regularity
therefore holds at precisely that sparse external root set, with unchanged
capacity and recollision bounds. Empty residual slots are included.

The base C-restriction remains distinct from its O-joined retained component.
The supplied physical split/retained link remains explicit. No source-edge
injectivity, local associated transport, semantic restriction closure or
complete local equation-(5.29) boundary is assumed or constructed.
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
local notation "Retained" => link.realization.retained
local notation "Region" => link.retainedOwnerBaseRegion Hprev part
local notation "PhysicalBase" => link.physicalOwnerBaseMolecule Hprev part
local notation "OwnerM" => definition514ActualComponentOneLayerMolecule
  link.realization.retainedExactFAtRoot Hprev part
local notation "OwnerRestriction" => definition514ActualComponentRestriction
  link.realization.retainedExactFAtRoot Hprev part
local notation "BaseRestriction" => canonicalComponentRestrictionRealization
  (LabeledMolecule.wellFormed (definition510BaseLabeledMolecule Base)) Region

private theorem retainedRootLine_iff_label_mem
    (line : (Retained).molecule.data.incidence.Line) :
    (Retained).molecule.data.layers.IsRootLine line ↔
      (Retained).molecule.labels line ∈ Finset.Icc 1 s := by
  have roots : (Retained).molecule.labels.rootLabelSet (Retained).molecule.data.layers =
      Finset.Icc 1 s := link.realization.retained_isF.1.2.2.1
  constructor
  · intro root
    rw [← roots]
    exact ((Retained).molecule.labels.mem_rootLabelSet _ _).mpr ⟨line, root, rfl⟩
  · intro member
    rw [← roots] at member
    obtain ⟨root, isRoot, labelEqual⟩ :=
      ((Retained).molecule.labels.mem_rootLabelSet _ _).mp member
    have equal : root = line := (Retained).molecule.labels.injective labelEqual
    exact equal ▸ isRoot

private theorem ownerRootLine_source_label
    (line : (OwnerM).molecule.data.incidence.Line) :
    (OwnerM).molecule.labels line =
      (Retained).molecule.labels ((OwnerRestriction).lineEquiv.symm line).1 := by
  rw [definition514ActualComponentRestriction_line_source]
  exact (definition514ComponentLineEmbedding_label
    link.realization.retainedExactFAtRoot Hprev part line).symm

/-- Intrinsic root status in the actual retained component is exactly the
original external root-label test, not a test using a compressed local index. -/
theorem physicalOwner_isRootLine_iff_label_mem
    (line : (OwnerM).molecule.data.incidence.Line) :
    (OwnerM).molecule.data.layers.IsRootLine line ↔
      (OwnerM).molecule.labels line ∈ Finset.Icc 1 s := by
  have rootIff := (OwnerRestriction).isRootLine_iff
    ((OwnerRestriction).lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at rootIff
  change (OwnerM).molecule.data.layers.IsRootLine line ↔
    (Retained).molecule.data.layers.IsRootLine
      ((OwnerRestriction).lineEquiv.symm line).1 at rootIff
  rw [ownerRootLine_source_label link Hprev part line]
  exact rootIff.trans (retainedRootLine_iff_label_mem link _)

private theorem physicalOwnerRootLine_preimage
    (root : Definition510ExternalRootLine PhysicalBase s) :
    ∃ line : (OwnerM).molecule.data.incidence.Line,
      (OwnerM).molecule.data.layers.IsRootLine line ∧
        link.physicalOwnerLineEmbedding Hprev part line = root.1 := by
  have roots : (Retained).molecule.labels.rootLabelSet (Retained).molecule.data.layers =
      Finset.Icc 1 s := link.realization.retained_isF.1.2.2.1
  have member : (PhysicalBase).labels root.1 ∈
      (Retained).molecule.labels.rootLabelSet (Retained).molecule.data.layers := by
    rw [roots]
    exact root.2
  obtain ⟨originalRoot, originalIsRoot, originalLabel⟩ :=
    ((Retained).molecule.labels.mem_rootLabelSet _ _).mp member
  have sourceEqual : link.realization.lineEmbedding originalRoot =
      ((BaseRestriction).lineEquiv.symm root.1).1 := by
    apply (definition510BaseLineLabeling Base).injective
    calc
      definition510BaseLineLabeling Base (link.realization.lineEmbedding originalRoot) =
          (Retained).molecule.labels originalRoot :=
        (link.realization.lineLabel_eq originalRoot).symm
      _ = (PhysicalBase).labels root.1 := originalLabel
      _ = _ := definition510RestrictionLineLabel_source
        (base := Base) (target := PhysicalBase) (selected := Region)
        BaseRestriction
        (fun line => componentRestrictionLabeling_naming
          (definition510BaseLabeledMolecule Base) Region line) root.1
  have readerMember : link.retainedClusterBaseReader
      (definition57ExactClusterOfLine (Retained).molecule originalRoot) ∈ Region := by
    rw [link.retainedClusterBaseReader_clusterOfLine,
      ← link.lineEmbedding_eq_actualTrace originalRoot, sourceEqual]
    exact (BaseRestriction).sourceComponentOf_targetLine_mem root.1
  have selected : definition57ExactComponentOfLine (Retained).molecule originalRoot ∈
      definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part := by
    have owner := (link.retainedClusterBaseReader_mem_region_iff Hprev part
      (definition57ExactClusterOfLine (Retained).molecule originalRoot)).mp readerMember
    change definition57ExactComponentOfCluster (Retained).molecule
      (definition57ExactClusterOfLine (Retained).molecule originalRoot) ∈
        definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part
      at owner
    rwa [definition57ExactComponentOfCluster_clusterOfLine] at owner
  let sourceRoot : ComponentRestrictionLine (Retained).molecule.data
      (Retained).molecule.wellFormed.lineEndWellFormed
      (definition514ActualComponentSet link.realization.retainedExactFAtRoot Hprev part) :=
    ⟨originalRoot, ((Retained).molecule.data.mem_linesInMoleculeComponents_iff
      (Retained).molecule.wellFormed.lineEndWellFormed _ originalRoot).mpr selected⟩
  refine ⟨(OwnerRestriction).lineEquiv sourceRoot,
    ((OwnerRestriction).isRootLine_iff sourceRoot).mpr originalIsRoot, ?_⟩
  apply (PhysicalBase).labels.injective
  calc
    (PhysicalBase).labels (link.physicalOwnerLineEmbedding Hprev part
        ((OwnerRestriction).lineEquiv sourceRoot)) =
        (OwnerM).molecule.labels ((OwnerRestriction).lineEquiv sourceRoot) :=
      (link.physicalOwnerLineEmbedding_label Hprev part _).symm
    _ = (Retained).molecule.labels
        ((OwnerRestriction).lineEquiv.symm ((OwnerRestriction).lineEquiv sourceRoot)).1 :=
      ownerRootLine_source_label link Hprev part _
    _ = (Retained).molecule.labels originalRoot := by
      rw [Equiv.symm_apply_apply]
    _ = (PhysicalBase).labels root.1 := originalLabel

/-- The full actual root-line equivalence uses the existing physical line
embedding and the proved coverage of every surviving original root. -/
def physicalOwnerRootLineEquiv :
    {line : (OwnerM).molecule.data.incidence.Line //
      (OwnerM).molecule.data.layers.IsRootLine line} ≃
      Definition510ExternalRootLine PhysicalBase s :=
  Equiv.ofBijective
    (fun root => ⟨link.physicalOwnerLineEmbedding Hprev part root.1, by
      rw [← link.physicalOwnerLineEmbedding_label Hprev part root.1]
      exact (link.physicalOwner_isRootLine_iff_label_mem Hprev part root.1).mp root.2⟩)
    ⟨by
      intro first second equal
      apply Subtype.ext
      exact (link.physicalOwnerLineEmbedding Hprev part).injective
        (congrArg Subtype.val equal), by
      intro root
      obtain ⟨line, isRoot, reader⟩ := physicalOwnerRootLine_preimage link Hprev part root
      exact ⟨⟨line, isRoot⟩, Subtype.ext reader⟩⟩

/-- The forward root map is literally the already constructed physical
owner line embedding. -/
theorem physicalOwnerRootLineEquiv_apply_line
    (root : {line : (OwnerM).molecule.data.incidence.Line //
      (OwnerM).molecule.data.layers.IsRootLine line}) :
    (link.physicalOwnerRootLineEquiv Hprev part root).1 =
      link.physicalOwnerLineEmbedding Hprev part root.1 := rfl

/-- The inverse returns an actual retained root whose SAME physical line
embedding is exactly the supplied local external root line. -/
theorem physicalOwnerRootLineEquiv_symm_apply_line
    (root : Definition510ExternalRootLine PhysicalBase s) :
    link.physicalOwnerLineEmbedding Hprev part
        ((link.physicalOwnerRootLineEquiv Hprev part).symm root).1 = root.1 := by
  exact congrArg Subtype.val
    ((link.physicalOwnerRootLineEquiv Hprev part).apply_symm_apply root)

/-- Both root carriers read the same original physical label. -/
theorem physicalOwnerRootLineEquiv_label
    (root : {line : (OwnerM).molecule.data.incidence.Line //
      (OwnerM).molecule.data.layers.IsRootLine line}) :
    (PhysicalBase).labels (link.physicalOwnerRootLineEquiv Hprev part root).1 =
      (OwnerM).molecule.labels root.1 :=
  (link.physicalOwnerLineEmbedding_label Hprev part root.1).symm

/-- The inverse root map also keeps the exact original numeric label. -/
theorem physicalOwnerRootLineEquiv_symm_label
    (root : Definition510ExternalRootLine PhysicalBase s) :
    (OwnerM).molecule.labels
        ((link.physicalOwnerRootLineEquiv Hprev part).symm root).1 =
      (PhysicalBase).labels root.1 := by
  rw [link.physicalOwnerLineEmbedding_label Hprev part,
    link.physicalOwnerRootLineEquiv_symm_apply_line Hprev part root]

/-- The complete intrinsic root-label set of the actual owner molecule is
the sparse base label set intersected with the original `[s]`. -/
theorem physicalOwner_rootLabelSet :
    (OwnerM).molecule.labels.rootLabelSet (OwnerM).molecule.data.layers =
      (PhysicalBase).labels.labelSet ∩ Finset.Icc 1 s := by
  ext label
  rw [(OwnerM).molecule.labels.mem_rootLabelSet,
    Finset.mem_inter, (PhysicalBase).labels.mem_labelSet]
  constructor
  · rintro ⟨line, isRoot, labelEqual⟩
    refine ⟨⟨link.physicalOwnerLineEmbedding Hprev part line,
      (link.physicalOwnerLineEmbedding_label Hprev part line).symm.trans labelEqual⟩, ?_⟩
    rw [← labelEqual]
    exact (link.physicalOwner_isRootLine_iff_label_mem Hprev part line).mp isRoot
  · rintro ⟨⟨line, labelEqual⟩, member⟩
    let root : Definition510ExternalRootLine PhysicalBase s := ⟨line, by
      rw [labelEqual]
      exact member⟩
    let actual := (link.physicalOwnerRootLineEquiv Hprev part).symm root
    exact ⟨actual.1, actual.2,
      (link.physicalOwnerRootLineEquiv_symm_label Hprev part root).trans labelEqual⟩

/-- Existing exact component regularity holds at the PROVED sparse
external root set, not merely at a separately chosen intrinsic root set. -/
theorem physicalOwner_isFAtExternalRoots :
    Definition57ExactIsFRepresentativeAtRoot parameters ell
      ((PhysicalBase).labels.labelSet ∩ Finset.Icc 1 s) (OwnerM).molecule := by
  have intrinsic : Definition57ExactIsFRepresentativeAtRoot parameters ell
      ((OwnerM).molecule.labels.rootLabelSet (OwnerM).molecule.data.layers)
      (OwnerM).molecule := by
    cases part with
    | none =>
      exact definition57ExactFAtRoot_canonicalComponentRestriction
        link.realization.retainedExactFAtRoot
        (definition514CanonicalResidualComponents
          link.realization.retainedExactFAtRoot.1 Hprev)
    | some root =>
      exact definition57ExactFAtRoot_canonicalComponentRestriction
        link.realization.retainedExactFAtRoot
        {definition57ExactComponentOfLine link.realization.retainedExactFAtRoot.1 root.1}
  rw [link.physicalOwner_rootLabelSet Hprev part] at intrinsic
  exact intrinsic

end Definition510Equation529PhysicalRegularSplitRetainedBoundaryLink

end

end Boltzmann.HardSphere
