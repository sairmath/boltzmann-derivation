module

public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin
public import Boltzmann.Molecule.Definition814SelectedBondConditionalMeasure
public import Boltzmann.Molecule.Definition83AffectedSegmentPorts
public import Mathlib.Data.Finset.Max

/-!
# One original chain owned by its first actual terminal

The existing CutTree partitions every original canonical bond by its
literal terminal STAR location. The first nonempty block owns the single
native root; all complementary bonds use the same selected anchor.
The two measures are genuine selected-chain / residual-copy constructions,
and their equality to the original ordered chain is proved afterward.

Positive bond count is the local indexing input, supplied for actual
terminal-split classes by their separate geometric producer. There is no
new P8.18 premise, tree abstraction, contact law or joint tree conclusion.
All original labels, empty terminal components and dimension zero remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalOwnedChain

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open RawIncidence.OvSegment AffectedSegmentPorts SelectedBondConditionalMeasure
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (edgeClass : data.incidence.MaximalOvSegment)

local notation "S" => canonicalOriginalSegment wf.linePathWellFormed edgeClass

/-- Literal actual terminal containing this original canonical bond STAR. -/
def bondTerminal (bond : OriginalBond S) : TerminalComponent tree :=
  ((terminalStarSigmaEquiv tree).symm
    ⟨bond.val.val, (data.incidence.mem_starEdges _).mpr (Or.inl bond.val.property)⟩).1

/-- Every original bond is allocated by the existing actual STAR equivalence. -/
def terminalBonds (terminal : TerminalComponent tree) : Finset (OriginalBond S) :=
  Finset.univ.filter fun bond => bondTerminal tree edgeClass bond = terminal

theorem mem_terminalBonds (terminal : TerminalComponent tree) (bond : OriginalBond S) :
    bond ∈ terminalBonds tree edgeClass terminal ↔
      bondTerminal tree edgeClass bond = terminal := by
  simp only [terminalBonds, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The complete family covers each original bond exactly once. -/
theorem existsUnique_terminal (bond : OriginalBond S) :
    ∃! terminal, bond ∈ terminalBonds tree edgeClass terminal := by
  refine ⟨bondTerminal tree edgeClass bond, (mem_terminalBonds tree edgeClass _ bond).mpr rfl, ?_⟩
  intro terminal member
  exact ((mem_terminalBonds tree edgeClass terminal bond).mp member).symm

theorem terminalBonds_disjoint (left right : TerminalComponent tree) (different : left ≠ right) :
    Disjoint (terminalBonds tree edgeClass left) (terminalBonds tree edgeClass right) := by
  apply Finset.disjoint_left.mpr
  intro bond leftMember rightMember
  exact different (((mem_terminalBonds tree edgeClass left bond).mp leftMember).symm.trans
    ((mem_terminalBonds tree edgeClass right bond).mp rightMember))

theorem biUnion_terminalBonds :
    Finset.univ.biUnion (terminalBonds tree edgeClass) = Finset.univ := by
  ext bond
  constructor
  · intro _
    exact Finset.mem_univ bond
  · intro _
    exact Finset.mem_biUnion.mpr ⟨bondTerminal tree edgeClass bond, Finset.mem_univ _,
      (mem_terminalBonds tree edgeClass _ bond).mpr rfl⟩

private def occupiedRanks : Finset (Fin (terminalCount tree)) :=
  Finset.univ.image fun bond : OriginalBond S =>
    terminalEquivFin tree (bondTerminal tree edgeClass bond)

private theorem occupiedRanks_nonempty (positive : 0 < (bondEdgesHighToLow S).length) :
    (occupiedRanks tree edgeClass).Nonempty := by
  let bond : OriginalBond S := bondIndexEquiv S ⟨0, positive⟩
  exact ⟨terminalEquivFin tree (bondTerminal tree edgeClass bond),
    Finset.mem_image.mpr ⟨bond, Finset.mem_univ _, rfl⟩⟩

/-- The first actual complete terminal with an original bond of this class. -/
def owner (positive : 0 < (bondEdgesHighToLow S).length) : TerminalComponent tree :=
  (terminalEquivFin tree).symm
    ((occupiedRanks tree edgeClass).min' (occupiedRanks_nonempty tree edgeClass positive))

theorem owner_nonempty (positive : 0 < (bondEdgesHighToLow S).length) :
    (terminalBonds tree edgeClass (owner tree edgeClass positive)).Nonempty := by
  have member := Finset.min'_mem (occupiedRanks tree edgeClass)
    (occupiedRanks_nonempty tree edgeClass positive)
  obtain ⟨bond, _, rank⟩ := Finset.mem_image.mp member
  refine ⟨bond, (mem_terminalBonds tree edgeClass _ bond).mpr ?_⟩
  apply (terminalEquivFin tree).injective
  simpa only [owner, Equiv.apply_symm_apply] using rank

theorem owner_le_of_mem (positive : 0 < (bondEdgesHighToLow S).length)
    (terminal : TerminalComponent tree) (bond : OriginalBond S)
    (member : bond ∈ terminalBonds tree edgeClass terminal) :
    terminalEquivFin tree (owner tree edgeClass positive) ≤ terminalEquivFin tree terminal := by
  have rankMember : terminalEquivFin tree terminal ∈ occupiedRanks tree edgeClass := by
    refine Finset.mem_image.mpr ⟨bond, Finset.mem_univ _, ?_⟩
    exact congrArg (terminalEquivFin tree)
      ((mem_terminalBonds tree edgeClass terminal bond).mp member)
  simpa only [owner, Equiv.apply_symm_apply] using
    Finset.min'_le (occupiedRanks tree edgeClass) (terminalEquivFin tree terminal) rankMember

/-- Earlier terminals contain no original bond of this class; they still
remain in the actual complete-component carrier. -/
theorem terminalBonds_eq_empty_of_before (positive : 0 < (bondEdgesHighToLow S).length)
    (terminal : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree (owner tree edgeClass positive)) :
    terminalBonds tree edgeClass terminal = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro bond member
  exact (not_lt_of_ge (owner_le_of_mem tree edgeClass positive terminal bond member)) before

def ownerBonds (positive : 0 < (bondEdgesHighToLow S).length) : Finset (OriginalBond S) :=
  terminalBonds tree edgeClass (owner tree edgeClass positive)

theorem ownerBonds_nonempty (positive : 0 < (bondEdgesHighToLow S).length) :
    (ownerBonds tree edgeClass positive).Nonempty := owner_nonempty tree edgeClass positive

abbrev OwnerBond (positive : 0 < (bondEdgesHighToLow S).length) :=
  SelectedBond S (ownerBonds tree edgeClass positive)

abbrev OtherBond (positive : 0 < (bondEdgesHighToLow S).length) :=
  ComplementBond S (ownerBonds tree edgeClass positive)

/-- A literal original bond of the owner, chosen without phase data. -/
def ownerAnchor (positive : 0 < (bondEdgesHighToLow S).length) :
    OwnerBond tree edgeClass positive :=
  ⟨Classical.choose (ownerBonds_nonempty tree edgeClass positive),
    Classical.choose_spec (ownerBonds_nonempty tree edgeClass positive)⟩

theorem otherBond_owner_before (positive : 0 < (bondEdgesHighToLow S).length)
    (bond : OtherBond tree edgeClass positive) :
    terminalEquivFin tree (owner tree edgeClass positive) <
      terminalEquivFin tree (bondTerminal tree edgeClass bond.val) := by
  have weak := owner_le_of_mem tree edgeClass positive _ bond.val
    ((mem_terminalBonds tree edgeClass _ bond.val).mpr rfl)
  have different : owner tree edgeClass positive ≠ bondTerminal tree edgeClass bond.val := by
    intro same
    apply bond.property
    exact (mem_terminalBonds tree edgeClass _ bond.val).mpr same.symm
  exact lt_of_le_of_ne weak (fun same => different ((terminalEquivFin tree).injective same))

/-- Original ordered residual chain: not defined as an image of the target law. -/
def originalChainMeasure (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ) :
    Measure (OriginalBond S → PhasePoint d) :=
  definition814ChainMeasureOnCarrier (chainBondIndexEquiv S
    ((bondEdgesHighToLow S).length - 1) (by omega))

/-- Proved normalization of the original recursive chain, for the later
finite class product. There is exactly one native root per class. -/
theorem originalChainMeasure_eq_root_map
    (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ) :
    originalChainMeasure (wf := wf) edgeClass positive d =
      (volume : Measure (PhasePoint d)).map
        (fun root : PhasePoint d => fun _ : OriginalBond S => root) :=
  definition814ChainMeasureOnCarrier_eq_diagonal _

/-- A literal original bond recovers the root even in dimension zero. -/
theorem measurableEmbedding_constantOriginal
    (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ) :
    MeasurableEmbedding (fun root : PhasePoint d => fun _ : OriginalBond S => root) := by
  apply (continuous_pi fun _ => continuous_id).measurableEmbedding
  intro left right same
  exact congrFun same (bondIndexEquiv S ⟨0, positive⟩)

/-- Native chain in the stable original order of the actual owner's subset. -/
def ownerChainMeasure (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ) :
    Measure (OwnerBond tree edgeClass positive → PhasePoint d) :=
  selectedChainMeasure S (ownerBonds tree edgeClass positive) d
    (ownerBonds_nonempty tree edgeClass positive)

/-- Every other terminal's original bonds retain this SAME owner's anchor. -/
def ownerCopyFiber (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ)
    (free : OwnerBond tree edgeClass positive → PhasePoint d) :
    Measure (OtherBond tree edgeClass positive → PhasePoint d) :=
  complementCopyFiber S (ownerBonds tree edgeClass positive) d
    (ownerAnchor tree edgeClass positive) free

def ownerSplit (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ) :
    (OriginalBond S → PhasePoint d) ≃ᵐ
      ((OwnerBond tree edgeClass positive → PhasePoint d) ×
        (OtherBond tree edgeClass positive → PhasePoint d)) :=
  bondSplit S (ownerBonds tree edgeClass positive) d

theorem ownerSplit_selected (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ)
    (phases : OriginalBond S → PhasePoint d) (bond : OwnerBond tree edgeClass positive) :
    (ownerSplit tree edgeClass positive d phases).1 bond = phases bond.val := rfl

theorem ownerSplit_other (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ)
    (phases : OriginalBond S → PhasePoint d) (bond : OtherBond tree edgeClass positive) :
    (ownerSplit tree edgeClass positive d phases).2 bond = phases bond.val := rfl

/-- Equality to the independently constructed chain-then-copy measure.
The actual owner/anchor are derived; no source identity is assumed. -/
theorem map_originalChain_ownerSplit (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ) :
    (originalChainMeasure (wf := wf) edgeClass positive d).map
      (ownerSplit tree edgeClass positive d) =
    selectedComplementJointMeasure S (ownerBonds tree edgeClass positive) d
      (ownerBonds_nonempty tree edgeClass positive) (ownerAnchor tree edgeClass positive) :=
  originalChain_map_bondSplit_eq_joint S (ownerBonds tree edgeClass positive) d
    ((bondEdgesHighToLow S).length - 1) (by omega)
    (ownerBonds_nonempty tree edgeClass positive) (ownerAnchor tree edgeClass positive)

/-- SAME arbitrary joint test, with genuine owner-outer and copy-inner laws. -/
theorem lintegral_originalChain_ownerSplit
    (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ)
    (Q : (OwnerBond tree edgeClass positive → PhasePoint d) ×
      (OtherBond tree edgeClass positive → PhasePoint d) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ phases, Q (ownerSplit tree edgeClass positive d phases)
      ∂originalChainMeasure (wf := wf) edgeClass positive d) =
      ∫⁻ free, ∫⁻ copies, Q (free, copies)
        ∂ownerCopyFiber tree edgeClass positive d free
        ∂ownerChainMeasure tree edgeClass positive d := by
  calc
    _ = ∫⁻ pair, Q pair ∂(originalChainMeasure (wf := wf) edgeClass positive d).map
        (ownerSplit tree edgeClass positive d) :=
      (lintegral_map hQ (ownerSplit tree edgeClass positive d).measurable).symm
    _ = _ := by
      rw [map_originalChain_ownerSplit]
      exact lintegral_selectedComplementJointMeasure S (ownerBonds tree edgeClass positive) d
        (ownerBonds_nonempty tree edgeClass positive) (ownerAnchor tree edgeClass positive) hQ

/-- Original observable consumer through literal bond reassembly. -/
theorem lintegral_originalChain_ownerJoin
    (positive : 0 < (bondEdgesHighToLow S).length) (d : ℕ)
    (Q : (OriginalBond S → PhasePoint d) → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ phases, Q phases ∂originalChainMeasure (wf := wf) edgeClass positive d) =
      ∫⁻ free, ∫⁻ copies, Q ((ownerSplit tree edgeClass positive d).symm (free, copies))
        ∂ownerCopyFiber tree edgeClass positive d free
        ∂ownerChainMeasure tree edgeClass positive d := by
  have transported := lintegral_originalChain_ownerSplit tree edgeClass positive d
    (fun pair => Q ((ownerSplit tree edgeClass positive d).symm pair))
    (hQ.comp (ownerSplit tree edgeClass positive d).symm.measurable)
  simpa only [MeasurableEquiv.symm_apply_apply] using transported

end

end Boltzmann.Molecule.ActualTerminalOwnedChain
