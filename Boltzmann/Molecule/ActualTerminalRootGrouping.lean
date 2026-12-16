module

public import Boltzmann.Molecule.ActualTerminalClassStarSource
public import Boltzmann.HardSphere.Proposition516Equation590LayeredConfiguration

/-!
# Group original roots by their actual first owning terminal

Each actual terminal-split ORIGINAL class has one native root, assigned to
the first complete terminal containing one of its original bonds. Taking the
fibers of this actual owner map partitions those roots without duplication.
All terminal indices remain, including terminals with no owned classes.

The dependent coordinate chart preserves the independently defined native
product volume, using the existing finite-product currying theorem. Composing
its inverse with the proved original STAR root normalization gives the SAME-Q
whole original source in grouped root coordinates. This does not identify
these coordinates with terminal canonical-chain or native fixed-end kernels,
and does not resample a root for a later copy of its original class.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalRootGrouping

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalClassFamily
open ActualTerminalClassStarSource ActualTerminalStarOrigin
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- The first occupied terminal, with positivity discharged by actual splitting. -/
def classOwner (edgeClass : OriginalSplitClass tree) : TerminalComponent tree :=
  owner tree edgeClass.val (splitClass_bondCount_positive tree edgeClass)

/-- The ORIGINAL classes whose single root belongs to this actual terminal. -/
abbrev OwnedClass (terminal : TerminalComponent tree) :=
  {edgeClass : OriginalSplitClass tree // classOwner tree edgeClass = terminal}

/-- All fibers of the actual owner map form exactly the original class carrier. -/
def ownedClassSigmaEquiv :
    (Σ terminal : TerminalComponent tree, OwnedClass tree terminal) ≃ OriginalSplitClass tree :=
  Equiv.sigmaFiberEquiv (classOwner tree)

theorem ownedClassSigmaEquiv_apply (terminal : TerminalComponent tree)
    (edgeClass : OwnedClass tree terminal) :
    ownedClassSigmaEquiv tree ⟨terminal, edgeClass⟩ = edgeClass.val := rfl

theorem ownedClassSigmaEquiv_symm (edgeClass : OriginalSplitClass tree) :
    (ownedClassSigmaEquiv tree).symm edgeClass =
      ⟨classOwner tree edgeClass, edgeClass, rfl⟩ := rfl

/-- Every untouched original STAR retains its literal actual terminal. -/
def untouchedOwner (edge : UntouchedStar tree) : TerminalComponent tree :=
  ((terminalStarSigmaEquiv tree).symm edge.val).1

abbrev UntouchedOwned (terminal : TerminalComponent tree) :=
  {edge : UntouchedStar tree // untouchedOwner tree edge = terminal}

def untouchedSigmaEquiv :
    (Σ terminal : TerminalComponent tree, UntouchedOwned tree terminal) ≃ UntouchedStar tree :=
  Equiv.sigmaFiberEquiv (untouchedOwner tree)

theorem untouchedSigmaEquiv_apply (terminal : TerminalComponent tree)
    (edge : UntouchedOwned tree terminal) :
    untouchedSigmaEquiv tree ⟨terminal, edge⟩ = edge.val := rfl

variable (d : ℕ)

abbrev GroupedRoots :=
  ∀ terminal : TerminalComponent tree, OwnedClass tree terminal → PhasePoint d

/-- Native volume on ALL actual terminal root blocks, including empty blocks. -/
def groupedRootMeasure : Measure (GroupedRoots tree d) :=
  Measure.pi fun terminal : TerminalComponent tree =>
    (volume : Measure (OwnedClass tree terminal → PhasePoint d))

/-- Literal root reindexing followed by dependent currying. -/
def rootGrouping :
    (OriginalSplitClass tree → PhasePoint d) ≃ᵐ GroupedRoots tree d :=
  (MeasurableEquiv.piCongrLeft (fun _ : OriginalSplitClass tree => PhasePoint d)
    (ownedClassSigmaEquiv tree)).symm.trans
      (MeasurableEquiv.piCurry
        (fun terminal (_ : OwnedClass tree terminal) => PhasePoint d))

theorem rootGrouping_apply (roots : OriginalSplitClass tree → PhasePoint d)
    (terminal : TerminalComponent tree) (edgeClass : OwnedClass tree terminal) :
    rootGrouping tree d roots terminal edgeClass = roots edgeClass.val := rfl

theorem rootGrouping_symm_apply (roots : GroupedRoots tree d)
    (edgeClass : OriginalSplitClass tree) :
    (rootGrouping tree d).symm roots edgeClass =
      roots (classOwner tree edgeClass) ⟨edgeClass, rfl⟩ := rfl

theorem rootGrouping_symm_owned (roots : GroupedRoots tree d)
    (terminal : TerminalComponent tree) (edgeClass : OwnedClass tree terminal) :
    (rootGrouping tree d).symm roots edgeClass.val = roots terminal edgeClass := by
  have readback := congrFun
    (congrFun ((rootGrouping tree d).apply_symm_apply roots) terminal) edgeClass
  simpa only [rootGrouping_apply] using readback

/-- The native finite-product chart has scalar one, also for empty owner fibers. -/
theorem measurePreserving_rootGrouping :
    MeasurePreserving (rootGrouping tree d)
      (volume : Measure (OriginalSplitClass tree → PhasePoint d))
      (groupedRootMeasure tree d) := by
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : OriginalSplitClass tree => PhasePoint d) (ownedClassSigmaEquiv tree)
  have curry := measurePreserving_finitePiCurry
    (fun terminal (_ : OwnedClass tree terminal) => (volume : Measure (PhasePoint d)))
  exact curry.comp (MeasurePreserving.symm _ reindex)

abbrev GroupedUntouched :=
  ∀ terminal : TerminalComponent tree, UntouchedOwned tree terminal → PhasePoint d

def groupedUntouchedMeasure : Measure (GroupedUntouched tree d) :=
  Measure.pi fun terminal : TerminalComponent tree =>
    (volume : Measure (UntouchedOwned tree terminal → PhasePoint d))

def untouchedGrouping :
    (UntouchedStar tree → PhasePoint d) ≃ᵐ GroupedUntouched tree d :=
  (MeasurableEquiv.piCongrLeft (fun _ : UntouchedStar tree => PhasePoint d)
    (untouchedSigmaEquiv tree)).symm.trans
      (MeasurableEquiv.piCurry
        (fun terminal (_ : UntouchedOwned tree terminal) => PhasePoint d))

theorem untouchedGrouping_apply (phases : UntouchedStar tree → PhasePoint d)
    (terminal : TerminalComponent tree) (edge : UntouchedOwned tree terminal) :
    untouchedGrouping tree d phases terminal edge = phases edge.val := rfl

theorem untouchedGrouping_symm_apply (phases : GroupedUntouched tree d)
    (edge : UntouchedStar tree) :
    (untouchedGrouping tree d).symm phases edge =
      phases (untouchedOwner tree edge) ⟨edge, rfl⟩ := rfl

theorem measurePreserving_untouchedGrouping :
    MeasurePreserving (untouchedGrouping tree d)
      (volume : Measure (UntouchedStar tree → PhasePoint d))
      (groupedUntouchedMeasure tree d) := by
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : UntouchedStar tree => PhasePoint d) (untouchedSigmaEquiv tree)
  have curry := measurePreserving_finitePiCurry
    (fun terminal (_ : UntouchedOwned tree terminal) => (volume : Measure (PhasePoint d)))
  exact curry.comp (MeasurePreserving.symm _ reindex)

abbrev GroupedRootBlocks :=
  GroupedUntouched tree d × GroupedRoots tree d

/-- Independent native per-terminal untouched STAR and original root blocks. -/
def groupedRootBlockMeasure : Measure (GroupedRootBlocks tree d) :=
  (groupedUntouchedMeasure tree d).prod (groupedRootMeasure tree d)

def groupedRootJoin : GroupedRootBlocks tree d ≃ᵐ RootBlocks tree d :=
  MeasurableEquiv.prodCongr (untouchedGrouping tree d).symm (rootGrouping tree d).symm

theorem groupedRootJoin_untouched (block : GroupedRootBlocks tree d)
    (edge : UntouchedStar tree) :
    (groupedRootJoin tree d block).1 edge =
      block.1 (untouchedOwner tree edge) ⟨edge, rfl⟩ := rfl

theorem groupedRootJoin_class (block : GroupedRootBlocks tree d)
    (edgeClass : OriginalSplitClass tree) :
    (groupedRootJoin tree d block).2 edgeClass =
      block.2 (classOwner tree edgeClass) ⟨edgeClass, rfl⟩ := rfl

theorem measurePreserving_groupedRootJoin :
    MeasurePreserving (groupedRootJoin tree d) (groupedRootBlockMeasure tree d)
      (rootBlockMeasure tree d) := by
  classical
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d)))
    infer_instance
  letI (terminal : TerminalComponent tree) :
      SigmaFinite (volume : Measure (UntouchedOwned tree terminal → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI (terminal : TerminalComponent tree) :
      SigmaFinite (volume : Measure (OwnedClass tree terminal → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (groupedUntouchedMeasure tree d) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (groupedRootMeasure tree d) := Measure.pi.sigmaFinite _
  exact (MeasurePreserving.symm (untouchedGrouping tree d)
    (measurePreserving_untouchedGrouping tree d)).prod
    (MeasurePreserving.symm (rootGrouping tree d) (measurePreserving_rootGrouping tree d))

/-- Only regroup roots; retain the same full original STAR source reader. -/
def groupedBlockReader (block : GroupedRootBlocks tree d) : PhaseBlocks tree d :=
  rootBlockReader tree d (groupedRootJoin tree d block)

theorem measurable_groupedBlockReader : Measurable (groupedBlockReader tree d) :=
  (measurable_rootBlockReader tree d).comp (groupedRootJoin tree d).measurable

theorem measurePreserving_groupedBlockReader :
    MeasurePreserving (groupedBlockReader tree d) (groupedRootBlockMeasure tree d)
      (blockMeasure tree d) :=
  (measurePreserving_rootBlockReader tree d).comp (measurePreserving_groupedRootJoin tree d)

/-- Every original bond of a split class reads its one actual owner root. -/
theorem allEdgeReader_grouped_bond
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : GroupedRootBlocks tree d) (edgeClass : OriginalSplitClass tree)
    (bond : RawIncidence.OvSegment.OriginalBond
      (RawIncidence.OvSegment.AffectedSegmentPorts.canonicalOriginalSegment
        wf.linePathWellFormed edgeClass.val)) :
    allEdgeReader tree d fixed (groupedBlockReader tree d block) bond.val.val =
      block.2 (classOwner tree edgeClass) ⟨edgeClass, rfl⟩ :=
  allEdgeReader_bond tree d fixed (groupedBlockReader tree d block) edgeClass bond

theorem allEdgeReader_grouped_untouched
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : GroupedRootBlocks tree d) (edge : UntouchedStar tree) :
    allEdgeReader tree d fixed (groupedBlockReader tree d block) edge.val.val =
      block.1 (untouchedOwner tree edge) ⟨edge, rfl⟩ :=
  allEdgeReader_untouched tree d fixed (groupedBlockReader tree d block) edge

theorem allEdgeReader_grouped_fixed
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (block : GroupedRootBlocks tree d) (edge : Definition73FixedEdge data.incidence) :
    allEdgeReader tree d fixed (groupedBlockReader tree d block) edge.val = fixed edge :=
  allEdgeReader_fixed tree d fixed (groupedBlockReader tree d block) edge

/-- SAME jointly measurable whole-source test, with native grouped roots. -/
theorem lintegral_blockMeasure_groupedRoots
    (Q : PhaseBlocks tree d → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ block, Q block ∂blockMeasure tree d) =
      ∫⁻ grouped, Q (groupedBlockReader tree d grouped) ∂groupedRootBlockMeasure tree d := by
  rw [← (measurePreserving_groupedBlockReader tree d).map_eq]
  exact lintegral_map hQ (measurable_groupedBlockReader tree d)

end

end Boltzmann.Molecule.ActualTerminalRootGrouping
