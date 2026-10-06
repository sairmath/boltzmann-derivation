module

public import Boltzmann.Molecule.ActualTerminalClassFamily
public import Boltzmann.Molecule.OriginalUnionStarSource

/-!
# The whole original STAR source for actual terminal-split classes

The actual terminal atom partition selects original maximal classes.
Only BONDS of these classes enter their independently defined chain factors;
every other original STAR coordinate remains native and untouched, including
nonbond free and empty ends in those same classes. Original fixed ends are
glued from the supplied original tuple and are never integrated again.

The carrier equivalence is proved by literal original-edge readback and
maximal-class uniqueness. Its measurable chart does not assert preservation
of ambient STAR volume. The independent untouched-volume / chain source is
then normalized to one native root per original class by the proved family
law. No terminal native-kernel, consumed-mask, singular-contact or operation
inequality is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalClassStarSource

open Classical MeasureTheory
open ActualProfileCutTree ActualTerminalAtomPartition ActualTerminalClassFamily
open RawIncidence.OvSegment AffectedSegmentPorts
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- Only actual split-class BONDS are replaced by original chain blocks. -/
def IsSplitBond (edge : data.incidence.Edge) : Prop :=
  data.incidence.edgeForm edge = .bond ∧
    OriginalClassSplit tree (data.incidence.maximalOvSegmentOf edge)

/-- All remaining original STAR edges, including every nonbond end. -/
abbrev UntouchedStar :=
  {edge : Definition73StarEdge data.incidence // ¬ IsSplitBond tree edge.val}

abbrev StarBlocks :=
  UntouchedStar tree ⊕
    (Σ edgeClass : OriginalSplitClass tree,
      OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val))

private theorem canonicalBond_class (edgeClass : data.incidence.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass)) :
    data.incidence.maximalOvSegmentOf bond.val.val = edgeClass := by
  have member : bond.val.val ∈ edgeClass.val := by
    rw [← canonicalOriginalSegment_edges wf.linePathWellFormed edgeClass]
    exact List.mem_toFinset.mpr
      ((mem_bondsInSegment (canonicalOriginalSegment wf.linePathWellFormed edgeClass)
        bond.val).mp bond.property)
  exact (data.incidence.existsUnique_maximalOvSegment bond.val.val).unique
    (data.incidence.mem_maximalOvSegmentOf bond.val.val) member

private def canonicalSplitBond (edge : data.incidence.Edge)
    (splitBond : IsSplitBond tree edge) :
    OriginalBond (canonicalOriginalSegment wf.linePathWellFormed
      (data.incidence.maximalOvSegmentOf edge)) := by
  let bond : data.incidence.BondEdge := ⟨edge, splitBond.1⟩
  refine ⟨bond, ?_⟩
  apply (mem_bondsInSegment _ bond).mpr
  apply List.mem_toFinset.mp
  rw [canonicalOriginalSegment_edges]
  exact data.incidence.mem_maximalOvSegmentOf edge

private def blockDecode : StarBlocks tree → Definition73StarEdge data.incidence
  | Sum.inl edge => edge.val
  | Sum.inr block =>
      ⟨block.2.val.val,
        (data.incidence.mem_starEdges _).mpr (Or.inl block.2.val.property)⟩

private def blockEncode (edge : Definition73StarEdge data.incidence) : StarBlocks tree :=
  if splitBond : IsSplitBond tree edge.val then
    Sum.inr ⟨⟨data.incidence.maximalOvSegmentOf edge.val, splitBond.2⟩,
      canonicalSplitBond tree edge.val splitBond⟩
  else Sum.inl ⟨edge, splitBond⟩

private theorem blockDecode_encode (edge : Definition73StarEdge data.incidence) :
    blockDecode tree (blockEncode tree edge) = edge := by
  unfold blockEncode
  split_ifs <;> apply Subtype.ext <;> rfl

private theorem blockEncode_decode (block : StarBlocks tree) :
    blockEncode tree (blockDecode tree block) = block := by
  rcases block with untouched | ⟨⟨edgeClass, classSplit⟩, ⟨⟨edge, isBond⟩, member⟩⟩
  · unfold blockDecode blockEncode
    rw [dite_eq_right untouched.property]
  · have classEq : data.incidence.maximalOvSegmentOf edge = edgeClass :=
      canonicalBond_class (wf := wf) edgeClass ⟨⟨edge, isBond⟩, member⟩
    have splitBond : IsSplitBond tree edge := by
      refine ⟨isBond, ?_⟩
      rw [classEq]
      exact classSplit
    change blockEncode tree
      ⟨edge, (data.incidence.mem_starEdges _).mpr (Or.inl isBond)⟩ = _
    rw [blockEncode, dite_eq_left splitBond]
    subst edgeClass
    rfl

/-- The complete original STAR partition, proved rather than assumed. -/
def starBlockEquiv : StarBlocks tree ≃ Definition73StarEdge data.incidence where
  toFun := blockDecode tree
  invFun := blockEncode tree
  left_inv := blockEncode_decode tree
  right_inv := blockDecode_encode tree

variable (d : ℕ)

abbrev PhaseBlocks :=
  (UntouchedStar tree → PhasePoint d) × ClassPhases tree d

def starReader (block : PhaseBlocks tree d) :
    Definition73StarPhaseConfiguration d data.incidence :=
  fun edge => Sum.elim block.1 (fun entry => block.2 entry.1 entry.2)
    ((starBlockEquiv tree).symm edge)

theorem starReader_block (block : PhaseBlocks tree d) (entry : StarBlocks tree) :
    starReader tree d block (starBlockEquiv tree entry) =
      Sum.elim block.1 (fun entry => block.2 entry.1 entry.2) entry := by
  unfold starReader
  rw [Equiv.symm_apply_apply]

/-- Literal phase reindexing only; no ambient-volume claim is hidden here. -/
def starPhaseEquiv :
    PhaseBlocks tree d ≃ᵐ Definition73StarPhaseConfiguration d data.incidence where
  toFun := starReader tree d
  invFun source :=
    (fun edge => source (starBlockEquiv tree (Sum.inl edge)),
      fun edgeClass bond => source (starBlockEquiv tree (Sum.inr ⟨edgeClass, bond⟩)))
  left_inv block := by
    apply Prod.ext
    · funext edge
      exact starReader_block tree d block (Sum.inl edge)
    · funext edgeClass bond
      exact starReader_block tree d block (Sum.inr ⟨edgeClass, bond⟩)
  right_inv source := by
    funext edge
    obtain ⟨entry, rfl⟩ := (starBlockEquiv tree).surjective edge
    cases entry with
    | inl untouched => exact starReader_block tree d _ (Sum.inl untouched)
    | inr splitClass => exact starReader_block tree d _ (Sum.inr splitClass)
  measurable_toFun := by
    change Measurable (starReader tree d)
    refine measurable_pi_iff.mpr fun edge => ?_
    unfold starReader
    cases (starBlockEquiv tree).symm edge with
    | inl untouched =>
        change Measurable (fun block : PhaseBlocks tree d => block.1 untouched)
        exact (measurable_pi_apply untouched).comp measurable_fst
    | inr splitClass =>
        change Measurable (fun block : PhaseBlocks tree d =>
          block.2 splitClass.1 splitClass.2)
        exact (measurable_pi_apply splitClass.2).comp
          ((measurable_pi_apply splitClass.1).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

/-- Original fixed phases are supplied unchanged, not resampled. -/
def allEdgeReader (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : PhaseBlocks tree d) : Definition73AllEdgePhaseConfiguration d data.incidence :=
  definition73GlueFixedPhase d data.incidence fixed (starReader tree d block)

theorem measurable_allEdgeReader
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
    Measurable (allEdgeReader tree d fixed) :=
  (measurable_definition73GlueFixedPhase d data.incidence fixed).comp
    (starPhaseEquiv tree d).measurable

theorem allEdgeReader_bond (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : PhaseBlocks tree d) (edgeClass : OriginalSplitClass tree)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)) :
    allEdgeReader tree d fixed block bond.val.val = block.2 edgeClass bond := by
  have evaluate := definition73GlueFixedPhase_apply_star d data.incidence fixed
    (starReader tree d block) (starBlockEquiv tree (Sum.inr ⟨edgeClass, bond⟩))
  rw [starReader_block] at evaluate
  exact evaluate

theorem allEdgeReader_untouched (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : PhaseBlocks tree d) (edge : UntouchedStar tree) :
    allEdgeReader tree d fixed block edge.val.val = block.1 edge := by
  have evaluate := definition73GlueFixedPhase_apply_star d data.incidence fixed
    (starReader tree d block) (starBlockEquiv tree (Sum.inl edge))
  rw [starReader_block] at evaluate
  exact evaluate

theorem allEdgeReader_fixed (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : PhaseBlocks tree d) (edge : Definition73FixedEdge data.incidence) :
    allEdgeReader tree d fixed block edge.val = fixed edge :=
  definition73GlueFixedPhase_apply_fixed d data.incidence fixed (starReader tree d block) edge

/-- Independent original source: untouched native volume and genuine chains. -/
def blockMeasure : Measure (PhaseBlocks tree d) :=
  (volume : Measure (UntouchedStar tree → PhasePoint d)).prod (familyMeasure tree d)

abbrev RootBlocks :=
  (UntouchedStar tree → PhasePoint d) × (OriginalSplitClass tree → PhasePoint d)

/-- One native root per original split class, plus every untouched STAR. -/
def rootBlockMeasure : Measure (RootBlocks tree d) :=
  (volume : Measure (UntouchedStar tree → PhasePoint d)).prod
    (volume : Measure (OriginalSplitClass tree → PhasePoint d))

def rootBlockReader (roots : RootBlocks tree d) : PhaseBlocks tree d :=
  (roots.1, rootPhases tree d roots.2)

theorem measurable_rootBlockReader : Measurable (rootBlockReader tree d) :=
  measurable_fst.prodMk ((measurable_rootPhases tree d).comp measurable_snd)

/-- Proven native-root normalization of the independent whole block source. -/
theorem measurePreserving_rootBlockReader :
    MeasurePreserving (rootBlockReader tree d) (rootBlockMeasure tree d)
      (blockMeasure tree d) := by
  classical
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (UntouchedStar tree → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (OriginalSplitClass tree → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have classRoots : MeasurePreserving (rootPhases tree d)
      (volume : Measure (OriginalSplitClass tree → PhasePoint d))
      (familyMeasure tree d) :=
    ⟨measurable_rootPhases tree d, (familyMeasure_eq_root_map tree d).symm⟩
  exact (MeasurePreserving.id
    (volume : Measure (UntouchedStar tree → PhasePoint d))).prod classRoots

theorem blockMeasure_eq_root_map :
    blockMeasure tree d = (rootBlockMeasure tree d).map (rootBlockReader tree d) :=
  (measurePreserving_rootBlockReader tree d).map_eq.symm

/-- The complete jointly measurable observable survives root normalization. -/
theorem lintegral_blockMeasure_roots
    (Q : PhaseBlocks tree d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ block, Q block ∂blockMeasure tree d) =
      ∫⁻ roots, Q (rootBlockReader tree d roots) ∂rootBlockMeasure tree d := by
  rw [blockMeasure_eq_root_map]
  exact lintegral_map hQ (measurable_rootBlockReader tree d)

end

end Boltzmann.Molecule.ActualTerminalClassStarSource
