module

public import Boltzmann.Molecule.ActualLaterStarCreatedPair
public import Boltzmann.Molecule.ActualDeepCopiedClassRoot
public import Boltzmann.Molecule.ActualTerminalStarBlocks

/-!
# Actual nonowner bonds use their own native terminal fixed boundaries

The already partitioned original split-class bonds at one terminal are
nonowners precisely when the original class root belongs to another actual
terminal. Its first owner bond is strictly earlier. Apply the actual
later-STAR creation producer, reflect its native simple pair to the SAME
original class, and read the chosen fixed boundary at that class root.

This replaces a genuine finite product of residual Diracs on the SAME
grouped ancestor source, with the same original fixed tuple and all signed
clocks. A joint-test consumer retains that source and that test literally.
Original nonbond FREE/empty STARs are not added to the copy carrier. No
native contact/kernel law, global coverage premise, or P8.18 closure is
asserted. Ignored draft; ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNonownerNativeCopyFactor

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalStarOrigin ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalRootGrouping
open ActualTerminalClassStarSource ActualTerminalStarBlocks
open ActualCreatedEventOrigin ActualCreatedClassSplit ActualDeepCopiedClassRoot
open ActualTerminalClassReflection ActualTerminalOriginalForms ActualTerminalAllEdgeOrigin
open ActualLaterStarCreatedPair
open RawIncidence.OvSegment AffectedSegmentPorts
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

/-- Only original split-class bonds at this actual terminal, whose single
root is owned by another terminal. Target STARs may now be FREE ends. -/
abbrev NonOwnerBondAt :=
  Sigma (fun c : {c : OriginalSplitClass tree // classOwner tree c ≠ terminal} =>
    BondAt tree terminal c.val)

/-- The literal terminal STAR, not a newly chosen carrier or bond filter. -/
def nativeStar (entry : NonOwnerBondAt tree terminal) :
    Definition73StarEdge (terminalData tree terminal).incidence :=
  terminalStarBlocksEquiv tree terminal (Sum.inr ⟨entry.1.val, entry.2⟩)

private theorem canonicalBond_class (edgeClass : data.incidence.MaximalOvSegment)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass)) :
    data.incidence.maximalOvSegmentOf bond.val.val = edgeClass := by
  apply (data.incidence.existsUnique_maximalOvSegment bond.val.val).unique
    (data.incidence.mem_maximalOvSegmentOf bond.val.val)
  rw [← canonicalOriginalSegment_edges wf.linePathWellFormed edgeClass]
  exact List.mem_toFinset.mpr ((mem_bondsInSegment _ _).mp bond.property)

private theorem own_geometry (entry : NonOwnerBondAt tree terminal) :
    ∃ (fixed : Definition73FixedEdge (terminalData tree terminal).incidence)
      (event : CreatedEvent tree) (atom : (terminalData tree terminal).incidence.Atom),
      createdOriginalClass tree event = entry.1.val ∧
      createdFixedLocation tree event = ⟨terminal, fixed⟩ ∧
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (terminalData tree terminal).incidence.SimplePairAt atom fixed.val
        (nativeStar tree terminal entry).val ∧
      (terminalData tree terminal).incidence.SameMaximalOvSegment fixed.val
        (nativeStar tree terminal entry).val := by
  let c := entry.1.val
  let positive := splitClass_bondCount_positive tree c
  let anchor := ownerAnchor tree c.val positive
  let first := starBlockEquiv tree (Sum.inr ⟨c, anchor.val⟩)
  let second := starBlockEquiv tree (Sum.inr ⟨c, entry.2.val⟩)
  have firstClass : data.incidence.maximalOvSegmentOf first.val = c.val :=
    canonicalBond_class (wf := wf) c.val anchor.val
  have secondClass : data.incidence.maximalOvSegmentOf second.val = c.val :=
    canonicalBond_class (wf := wf) c.val entry.2.val
  have same : data.incidence.SameMaximalOvSegment first.val second.val := by
    apply (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
    exact congrArg Subtype.val (firstClass.trans secondClass.symm)
  have firstNonempty : data.incidence.edgeForm first.val ≠ .emptyEnd := by
    change data.incidence.edgeForm anchor.val.val.val ≠ .emptyEnd
    rw [anchor.val.val.property]
    simp
  have secondNonempty : data.incidence.edgeForm second.val ≠ .emptyEnd := by
    change data.incidence.edgeForm entry.2.val.val.val ≠ .emptyEnd
    rw [entry.2.val.val.property]
    simp
  have firstTerminal : ((terminalStarSigmaEquiv tree).symm first).1 = classOwner tree c := by
    change bondTerminal tree c.val anchor.val = classOwner tree c
    exact (mem_terminalBonds tree c.val _ anchor.val).mp anchor.property
  have secondTerminal : ((terminalStarSigmaEquiv tree).symm second).1 = terminal := by
    exact entry.2.property
  have before : terminalEquivFin tree ((terminalStarSigmaEquiv tree).symm first).1 <
      terminalEquivFin tree ((terminalStarSigmaEquiv tree).symm second).1 := by
    rw [firstTerminal, secondTerminal]
    have weak := owner_le_of_mem tree c.val positive terminal entry.2.val
      ((mem_terminalBonds tree c.val terminal entry.2.val).mpr entry.2.property)
    apply lt_of_le_of_ne weak
    intro equal
    exact entry.1.property ((terminalEquivFin tree).injective equal)
  obtain ⟨event, foundTerminal, star, fixed, atom, readback, location, kind, pair, native⟩ :=
    later_star_has_created_pair tree first second firstNonempty secondNonempty same before
  have actualLocation : (terminalStarSigmaEquiv tree).symm second =
      (⟨terminal, nativeStar tree terminal entry⟩ :
        Σ place : TerminalComponent tree, Definition73StarEdge (terminalData tree place).incidence) := by
    apply (terminalStarSigmaEquiv tree).injective
    rw [Equiv.apply_symm_apply]
    exact (terminalStarBlocks_bond tree terminal entry.1.val entry.2).symm
  have located : (⟨foundTerminal, star⟩ :
      Σ place : TerminalComponent tree, Definition73StarEdge (terminalData tree place).incidence) =
      ⟨terminal, nativeStar tree terminal entry⟩ := readback.symm.trans actualLocation
  have terminalEq : foundTerminal = terminal := congrArg Sigma.fst located
  subst foundTerminal
  have starEq : star = nativeStar tree terminal entry :=
    (sigma_mk_injective (β := fun place : TerminalComponent tree =>
      Definition73StarEdge (terminalData tree place).incidence)) located
  subst star
  have originalSame := terminalOriginalEdge_sameClass tree terminal fixed.val
    (nativeStar tree terminal entry).val native
  have fixedRead : terminalOriginalEdge tree terminal fixed.val =
      (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val := by
    have read := createdEvent_originalEdge tree event
    rw [location] at read
    exact read
  rw [fixedRead, terminalOriginalEdge_star] at originalSame
  have starRead : terminalStarSigmaEquiv tree ⟨terminal, nativeStar tree terminal entry⟩ =
      second := terminalStarBlocks_bond tree terminal entry.1.val entry.2
  rw [starRead] at originalSame
  have originalClass : createdOriginalClass tree event = entry.1.val := by
    apply Subtype.ext
    change data.incidence.maximalOvSegmentOf
      (terminalStarSigmaEquiv tree (createdStarLocation tree event)).val = c.val
    calc
      _ = data.incidence.maximalOvSegmentOf second.val := by
        apply Subtype.ext
        exact (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mpr originalSame
      _ = c.val := secondClass
  exact ⟨fixed, event, atom, originalClass, location, kind, pair, native⟩

/-- The own fixed edge is in this SAME actual terminal and is constructed
from actual created-event geometry, independently of every phase value. -/
def nativeFixed (entry : NonOwnerBondAt tree terminal) :
    Definition73FixedEdge (terminalData tree terminal).incidence :=
  Classical.choose (own_geometry tree terminal entry)

/-- Literal event location, SAME original class and native O simple pair.
No class-alignment or coverage premise is supplied by the caller. -/
theorem nativeFixed_spec (entry : NonOwnerBondAt tree terminal) :
    ∃ (event : CreatedEvent tree) (atom : (terminalData tree terminal).incidence.Atom),
      createdOriginalClass tree event = entry.1.val ∧
      createdFixedLocation tree event = ⟨terminal, nativeFixed tree terminal entry⟩ ∧
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (terminalData tree terminal).incidence.SimplePairAt atom
        (nativeFixed tree terminal entry).val (nativeStar tree terminal entry).val ∧
      (terminalData tree terminal).incidence.SameMaximalOvSegment
        (nativeFixed tree terminal entry).val (nativeStar tree terminal entry).val :=
  Classical.choose_spec (own_geometry tree terminal entry)

/-- Pointwise on the SAME original grouped source and complete signed
clock tuple, this own native fixed boundary reads exactly its owner's root. -/
theorem nativeFixed_eq_classRoot (entry : NonOwnerBondAt tree terminal) (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    terminalFixedParameters tree d originalFixed
      (terminalMeasurableEquiv tree d
        (starReader tree d (groupedBlockReader tree d grouped), times))
      terminal (nativeFixed tree terminal entry) =
      grouped.2 (classOwner tree entry.1.val) ⟨entry.1.val, rfl⟩ := by
  obtain ⟨event, _atom, classEq, location, _kind, _pair, _native⟩ :=
    nativeFixed_spec tree terminal entry
  have read := createdFixed_eq_originalClassRoot tree event d originalFixed grouped times
  rw [location, classEq] at read
  exact read

/-- Original-root copy product on the literal nonowner bond carrier. -/
def groupedCopyProduct (d : ℕ) (grouped : GroupedRootBlocks tree d) :
    Measure (NonOwnerBondAt tree terminal → PhasePoint d) :=
  Measure.pi fun entry : NonOwnerBondAt tree terminal =>
    definition814SerialResidualDirac
      (grouped.2 (classOwner tree entry.1.val) ⟨entry.1.val, rfl⟩)

/-- Independent product at each actual STAR's own native fixed boundary. -/
def nativeCopyProduct (d : ℕ)
    (fixed : Definition73FixedPhaseConfiguration d (terminalData tree terminal).incidence) :
    Measure (NonOwnerBondAt tree terminal → PhasePoint d) :=
  Measure.pi fun entry : NonOwnerBondAt tree terminal =>
    definition814SerialResidualDirac (fixed (nativeFixed tree terminal entry))

/-- Equality of genuine finite Dirac products, not an inference from their
support. The original fixed tuple and complete signed clocks are unchanged. -/
theorem groupedCopyProduct_eq_nativeCopyProduct (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (grouped : GroupedRootBlocks tree d) (times : data.incidence.Atom → ℝ) :
    groupedCopyProduct tree terminal d grouped =
      nativeCopyProduct tree terminal d
        (terminalFixedParameters tree d originalFixed
          (terminalMeasurableEquiv tree d
            (starReader tree d (groupedBlockReader tree d grouped), times)) terminal) := by
  unfold groupedCopyProduct nativeCopyProduct
  congr 1
  funext entry
  rw [nativeFixed_eq_classRoot tree terminal entry d originalFixed grouped times]

/-- Replace precisely this copy factor under the SAME grouped ancestor
law and original signed-clock volume, for the SAME arbitrary joint Q.
No measurable descent, event factorization or source-law premise is added. -/
theorem lintegral_groupedSource_nativeCopyProduct (d : ℕ)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : GroupedRootBlocks tree d → (data.incidence.Atom → ℝ) →
      (NonOwnerBondAt tree terminal → PhasePoint d) → ℝ≥0∞) :
    (∫⁻ grouped, ∫⁻ times : data.incidence.Atom → ℝ, ∫⁻ copies,
      Q grouped times copies ∂groupedCopyProduct tree terminal d grouped
        ∂volume ∂groupedRootBlockMeasure tree d) =
      ∫⁻ grouped, ∫⁻ times : data.incidence.Atom → ℝ, ∫⁻ copies,
        Q grouped times copies ∂nativeCopyProduct tree terminal d
          (terminalFixedParameters tree d originalFixed
            (terminalMeasurableEquiv tree d
              (starReader tree d (groupedBlockReader tree d grouped), times)) terminal)
          ∂volume ∂groupedRootBlockMeasure tree d := by
  apply lintegral_congr
  intro grouped
  apply lintegral_congr
  intro times
  rw [groupedCopyProduct_eq_nativeCopyProduct tree terminal d originalFixed grouped times]

end

end Boltzmann.Molecule.ActualNonownerNativeCopyFactor
