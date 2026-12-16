module

public import Boltzmann.Molecule.ActualTerminalRootGrouping

/-!
# Literal terminal STAR blocks of the original split-class source

Restrict the exact original STAR partition to one actual complete terminal.
The result contains that terminal's untouched original STAR coordinates and
the original bonds from each original split class located there. The latter
are terminal STAR coordinates, not asserted to be terminal canonical bonds:
a cut original bond may now be a terminal free end.

The phase chart and the grouped-root readback are pointwise coordinate laws.
They retain empty blocks, ALL actual terminals and the original edge labels.
No terminal native-kernel equality, same-class copied-boundary geometry,
singular measure law or profile-limit assertion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalStarBlocks

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalStarOrigin
open ActualTerminalAtomPartition ActualTerminalOwnedChain
open ActualTerminalClassStarSource ActualTerminalRootGrouping
open RawIncidence.OvSegment AffectedSegmentPorts

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- Original bonds located at this actual terminal, regardless of target form. -/
abbrev BondAt (terminal : TerminalComponent tree) (edgeClass : OriginalSplitClass tree) :=
  {bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val) //
    bondTerminal tree edgeClass.val bond = terminal}

abbrev TerminalStarBlocks (terminal : TerminalComponent tree) :=
  UntouchedOwned tree terminal ⊕ (Σ edgeClass : OriginalSplitClass tree, BondAt tree terminal edgeClass)

private def blockSubtypeEquiv (terminal : TerminalComponent tree) :
    TerminalStarBlocks tree terminal ≃
      {block : StarBlocks tree //
        ((terminalStarSigmaEquiv tree).symm (starBlockEquiv tree block)).1 = terminal} where
  toFun
    | Sum.inl edge => ⟨Sum.inl edge.val, edge.property⟩
    | Sum.inr ⟨edgeClass, bond⟩ => ⟨Sum.inr ⟨edgeClass, bond.val⟩, bond.property⟩
  invFun
    | ⟨Sum.inl edge, located⟩ => Sum.inl ⟨edge, located⟩
    | ⟨Sum.inr ⟨edgeClass, bond⟩, located⟩ => Sum.inr ⟨edgeClass, ⟨bond, located⟩⟩
  left_inv := by rintro (edge | ⟨edgeClass, bond⟩) <;> rfl
  right_inv := by rintro ⟨edge | ⟨edgeClass, bond⟩, located⟩ <;> rfl

private def blockOriginalSubtypeEquiv (terminal : TerminalComponent tree) :
    TerminalStarBlocks tree terminal ≃
      {edge : Definition73StarEdge data.incidence //
        ((terminalStarSigmaEquiv tree).symm edge).1 = terminal} :=
  (blockSubtypeEquiv tree terminal).trans
    ((starBlockEquiv tree).subtypeEquiv (fun _ => Iff.rfl))

private def terminalOriginalSubtypeEquiv (terminal : TerminalComponent tree) :
    Definition73StarEdge (terminalData tree terminal).incidence ≃
      {edge : Definition73StarEdge data.incidence //
        ((terminalStarSigmaEquiv tree).symm edge).1 = terminal} :=
  Equiv.ofBijective
    (fun edge => ⟨terminalStarSigmaEquiv tree ⟨terminal, edge⟩,
      congrArg Sigma.fst
        ((terminalStarSigmaEquiv tree).symm_apply_apply ⟨terminal, edge⟩)⟩) (by
      constructor
      · intro left right same
        exact (sigma_mk_injective
          (β := fun place : TerminalComponent tree =>
            Definition73StarEdge (terminalData tree place).incidence))
          ((terminalStarSigmaEquiv tree).injective (congrArg Subtype.val same))
      · intro source
        cases locatedEq : (terminalStarSigmaEquiv tree).symm source.val with
        | mk place edge =>
            have atTerminal : place = terminal := by
              have readback := source.property
              rw [locatedEq] at readback
              exact readback
            subst place
            refine ⟨edge, Subtype.ext ?_⟩
            have readback := (terminalStarSigmaEquiv tree).apply_symm_apply source.val
            rw [locatedEq] at readback
            exact readback)

/-- The literal terminal carrier is the fiber of two already proved charts. -/
def terminalStarBlocksEquiv (terminal : TerminalComponent tree) :
    TerminalStarBlocks tree terminal ≃
      Definition73StarEdge (terminalData tree terminal).incidence :=
  (blockOriginalSubtypeEquiv tree terminal).trans
    (terminalOriginalSubtypeEquiv tree terminal).symm

private theorem original_readback (terminal : TerminalComponent tree)
    (block : TerminalStarBlocks tree terminal) :
    terminalStarSigmaEquiv tree ⟨terminal, terminalStarBlocksEquiv tree terminal block⟩ =
      (blockOriginalSubtypeEquiv tree terminal block).val :=
  congrArg Subtype.val ((terminalOriginalSubtypeEquiv tree terminal).apply_symm_apply
    (blockOriginalSubtypeEquiv tree terminal block))

/-- Untouched labels are the very same original STAR labels. -/
theorem terminalStarBlocks_untouched (terminal : TerminalComponent tree)
    (edge : UntouchedOwned tree terminal) :
    terminalStarSigmaEquiv tree
      ⟨terminal, terminalStarBlocksEquiv tree terminal (Sum.inl edge)⟩ = edge.val.val :=
  original_readback tree terminal (Sum.inl edge)

/-- The original bond label survives even if its target is now a free end. -/
theorem terminalStarBlocks_bond (terminal : TerminalComponent tree)
    (edgeClass : OriginalSplitClass tree) (bond : BondAt tree terminal edgeClass) :
    terminalStarSigmaEquiv tree
      ⟨terminal, terminalStarBlocksEquiv tree terminal (Sum.inr ⟨edgeClass, bond⟩)⟩ =
      starBlockEquiv tree (Sum.inr ⟨edgeClass, bond.val⟩) :=
  original_readback tree terminal (Sum.inr ⟨edgeClass, bond⟩)

variable (d : ℕ)

abbrev TerminalPhaseBlocks (terminal : TerminalComponent tree) :=
  (UntouchedOwned tree terminal → PhasePoint d) ×
    (∀ edgeClass : OriginalSplitClass tree, BondAt tree terminal edgeClass → PhasePoint d)

def terminalStarReader (terminal : TerminalComponent tree)
    (block : TerminalPhaseBlocks tree d terminal) :
    Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence :=
  fun edge => Sum.elim block.1 (fun pair => block.2 pair.1 pair.2)
    ((terminalStarBlocksEquiv tree terminal).symm edge)

theorem terminalStarReader_block (terminal : TerminalComponent tree)
    (block : TerminalPhaseBlocks tree d terminal) (entry : TerminalStarBlocks tree terminal) :
    terminalStarReader tree d terminal block (terminalStarBlocksEquiv tree terminal entry) =
      Sum.elim block.1 (fun pair => block.2 pair.1 pair.2) entry := by
  unfold terminalStarReader
  rw [Equiv.symm_apply_apply]

/-- The full phase chart; this alone makes no assertion about chain measures. -/
def terminalPhaseEquiv (terminal : TerminalComponent tree) :
    TerminalPhaseBlocks tree d terminal ≃ᵐ
      Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence where
  toFun := terminalStarReader tree d terminal
  invFun phases :=
    (fun edge => phases (terminalStarBlocksEquiv tree terminal (Sum.inl edge)),
      fun edgeClass bond => phases
        (terminalStarBlocksEquiv tree terminal (Sum.inr ⟨edgeClass, bond⟩)))
  left_inv block := by
    apply Prod.ext
    · funext edge
      exact terminalStarReader_block tree d terminal block (Sum.inl edge)
    · funext edgeClass bond
      exact terminalStarReader_block tree d terminal block (Sum.inr ⟨edgeClass, bond⟩)
  right_inv phases := by
    funext edge
    obtain ⟨entry, rfl⟩ := (terminalStarBlocksEquiv tree terminal).surjective edge
    cases entry with
    | inl untouched => exact terminalStarReader_block tree d terminal _ (Sum.inl untouched)
    | inr selected => exact terminalStarReader_block tree d terminal _ (Sum.inr selected)
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun edge => ?_
    change Measurable (fun block : TerminalPhaseBlocks tree d terminal =>
      Sum.elim block.1 (fun pair => block.2 pair.1 pair.2)
        ((terminalStarBlocksEquiv tree terminal).symm edge))
    cases (terminalStarBlocksEquiv tree terminal).symm edge with
    | inl untouched =>
        exact (measurable_pi_apply untouched).comp measurable_fst
    | inr selected =>
        exact (measurable_pi_apply selected.2).comp
          ((measurable_pi_apply selected.1).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

theorem terminalPhaseEquiv_untouched (terminal : TerminalComponent tree)
    (block : TerminalPhaseBlocks tree d terminal) (edge : UntouchedOwned tree terminal) :
    terminalPhaseEquiv tree d terminal block
      (terminalStarBlocksEquiv tree terminal (Sum.inl edge)) = block.1 edge :=
  terminalStarReader_block tree d terminal block (Sum.inl edge)

theorem terminalPhaseEquiv_bond (terminal : TerminalComponent tree)
    (block : TerminalPhaseBlocks tree d terminal)
    (edgeClass : OriginalSplitClass tree) (bond : BondAt tree terminal edgeClass) :
    terminalPhaseEquiv tree d terminal block
      (terminalStarBlocksEquiv tree terminal (Sum.inr ⟨edgeClass, bond⟩)) =
        block.2 edgeClass bond :=
  terminalStarReader_block tree d terminal block (Sum.inr ⟨edgeClass, bond⟩)

/-- Actual untouched phases and the SAME once-owned root on every class piece. -/
def groupedPhases (terminal : TerminalComponent tree) (grouped : GroupedRootBlocks tree d) :
    TerminalPhaseBlocks tree d terminal :=
  (grouped.1 terminal, fun edgeClass _ =>
    grouped.2 (classOwner tree edgeClass) ⟨edgeClass, rfl⟩)

/-- The terminal chart reads the SAME complete original source, pointwise. -/
theorem terminalPhaseEquiv_grouped (terminal : TerminalComponent tree)
    (grouped : GroupedRootBlocks tree d) :
    terminalPhaseEquiv tree d terminal (groupedPhases tree d terminal grouped) =
      fun edge => starReader tree d (groupedBlockReader tree d grouped)
        (terminalStarSigmaEquiv tree ⟨terminal, edge⟩) := by
  funext edge
  obtain ⟨entry, rfl⟩ := (terminalStarBlocksEquiv tree terminal).surjective edge
  cases entry with
  | inl untouched =>
      rw [terminalPhaseEquiv_untouched, terminalStarBlocks_untouched]
      change grouped.1 terminal untouched =
        starReader tree d (groupedBlockReader tree d grouped)
          (starBlockEquiv tree (Sum.inl untouched.val))
      rw [starReader_block]
      have readback := congrFun
        (congrFun ((untouchedGrouping tree d).apply_symm_apply grouped.1) terminal) untouched
      exact readback.symm
  | inr selected =>
      rcases selected with ⟨edgeClass, bond⟩
      rw [terminalPhaseEquiv_bond, terminalStarBlocks_bond, starReader_block]
      rfl

end

end Boltzmann.Molecule.ActualTerminalStarBlocks
