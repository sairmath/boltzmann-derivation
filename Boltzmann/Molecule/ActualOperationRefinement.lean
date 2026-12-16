module

public import Boltzmann.Molecule.ActualOperationBranch
public import Boltzmann.Molecule.ActualSplittingOperationTree
public import Boltzmann.Molecule.Definition818ActualTerminalCoordinateChart
public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryCausality

/-!
# in-place refinement, the actual terminal readers, and cut-stage splittings

The legacy skeleton (`OperationTree`, `Branch.run`) is used by this scratch
group ONLY as an ordered cutting schedule: which atom block is cut, with which
selection, in which order.  Everything the paper's Definition 8.12 reads —
the actual output carriers, the copied fixed parameters, all star phases and
signed clocks, and the complete original-state reconstruction — lives in the
existing data-side `CutTree`, its output data `generalCutOutputData` and the
existing terminal chart `terminalMeasurableEquiv`.  This file connects the
schedule to that data-side execution.

1. `graftLeaf` is the in-place refinement of ONE leaf of an actual tree by
   the actual cut `generalCutOutputData … (leafSelection …)`; the index
   version `graftAt` of the graft module is the same tree
   (`graftAt_eq_graftLeaf`).  Hence `Branch.toCutTree` performs exactly the
   data-side cuts of the schedule.
2. `coarsen` reads the terminal coordinates of the coarser tree from those of
   the refined tree: identity on every terminal component of an untouched
   leaf (`coarsen_lift`), and the actual inverse cut chart on the refined
   leaf; `coarsen_eq` proves it IS the composite of the existing charts, so
   the complete original state reconstructed from the refined coordinates is
   the one reconstructed from the coarse coordinates (`symm_coarsen`).
3. A splitting decided during the cutting phase is specified on the terminal
   coordinates of the CURRENT actual tree; `terminalCell` reads it in the
   original variables through the actual chart of that tree, and
   `terminalCell_graftLeaf` shows a later refinement reads the same set
   through `coarsen`.
4. `CutStaged` is the actual cutting phase: cuts of an existing block by a
   subset of that block, and splittings on the current terminal coordinates.
   Its normal form `CutStaged.normalize` is the legacy `OperationTree`; the
   branch correspondence, the cumulative cells, the final actual tree of each
   branch (`toCutTree_toBranch`) and the legacy legality of every branch
   (`legal_toBranch`, PRODUCED from the staged data, not assumed) are proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProfileCutTree.P818

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalCoordinateChart
open ActualTerminalBoundaryCausality GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open RawIncidence RawIncidence.OperationTree RawIncidence.OperationTree.P818

noncomputable section

/-! ## 1. In-place refinement of one leaf -/

/-- Refine one leaf of an actual tree by the actual cut of the original atoms
`A` (read on that leaf by `leafSelection`). -/
def graftLeaf {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → LeafIndex tree → Finset data.incidence.Atom → CutTree data wf
  | .leaf data wf => fun _ A => .cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _)
  | .cut selection free fixed => fun ℓ A =>
      match ℓ with
      | Sum.inl ℓ =>
          .cut selection (graftLeaf free ℓ (childSelection _ _ selection true A)) fixed
      | Sum.inr ℓ =>
          .cut selection free (graftLeaf fixed ℓ (childSelection _ _ selection false A))

/-- The index graft of the schedule is the refinement of the leaf carrying
that block. -/
theorem graftAt_eq_graftLeaf {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (k : ℕ) (hk : k < (blocks tree).length)
      (A : Finset data.incidence.Atom),
      graftAt tree k A = graftLeaf tree (blockLeaf tree k hk) A
  | .leaf data wf, k, hk, A => by
      have hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅ := by
        intro h
        have : (blocks (.leaf data wf)).length = 0 := by
          show (optionalAtoms Finset.univ).length = 0
          rw [optionalAtoms_of_eq h]
          rfl
        omega
      have hk0 : k = 0 := by
        have : (blocks (.leaf data wf)).length = 1 := by
          show (optionalAtoms Finset.univ).length = 1
          rw [optionalAtoms_of_ne hne]
          rfl
        omega
      subst hk0
      show (if 0 = 0 ∧ (Finset.univ : Finset data.incidence.Atom) ≠ ∅ then
        CutTree.cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _) else .leaf data wf) =
        CutTree.cut (Finset.univ.filter (· ∈ A)) (.leaf _ _) (.leaf _ _)
      rw [ite_eq_left ⟨rfl, hne⟩]
  | .cut selection free fixed, k, hk, A => by
      by_cases hfree : k < (blocks free).length
      · have hgraft : graftAt (.cut selection free fixed) k A =
            .cut selection (graftAt free k (childSelection _ _ selection true A)) fixed := by
          simp [graftAt, hfree]
        have hleaf : blockLeaf (.cut selection free fixed) k hk =
            Sum.inl (blockLeaf free k hfree) := by
          simp only [blockLeaf, dite_eq_left hfree]
        rw [hgraft, hleaf]
        show CutTree.cut selection (graftAt free k (childSelection _ _ selection true A)) fixed =
          CutTree.cut selection
            (graftLeaf free (blockLeaf free k hfree) (childSelection _ _ selection true A)) fixed
        rw [graftAt_eq_graftLeaf free k hfree]
      · have hfixed : k - (blocks free).length < (blocks fixed).length := by
          rw [blocks_length_cut selection free fixed] at hk
          omega
        have hgraft : graftAt (.cut selection free fixed) k A =
            .cut selection free
              (graftAt fixed (k - (blocks free).length)
                (childSelection _ _ selection false A)) := by
          simp [graftAt, hfree]
        have hleaf : blockLeaf (.cut selection free fixed) k hk =
            Sum.inr (blockLeaf fixed (k - (blocks free).length) hfixed) := by
          simp only [blockLeaf, dite_eq_right hfree]
        rw [hgraft, hleaf]
        show CutTree.cut selection free
            (graftAt fixed (k - (blocks free).length) (childSelection _ _ selection false A)) =
          CutTree.cut selection free
            (graftLeaf fixed (blockLeaf fixed (k - (blocks free).length) hfixed)
              (childSelection _ _ selection false A))
        rw [graftAt_eq_graftLeaf fixed _ hfixed]

/-! ## 2. Terminal components of untouched leaves, and the coarse reader -/

/-- A terminal component on a leaf other than the refined one, as a terminal
component of the refined tree. -/
def liftTerminal {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) → (A : Finset data.incidence.Atom) →
      (terminal : TerminalComponent tree) → terminalLeaf tree terminal ≠ leaf →
      TerminalComponent (graftLeaf tree leaf A)
  | .leaf _ _ => fun _ _ _ h => absurd (Subsingleton.elim (α := Unit) _ _) h
  | .cut selection free fixed => fun ℓ A terminal h =>
      match ℓ, terminal, h with
      | Sum.inl ℓ, Sum.inl terminal, h =>
          Sum.inl (liftTerminal free ℓ (childSelection _ _ selection true A) terminal
            fun heq => h (congrArg Sum.inl heq))
      | Sum.inl _, Sum.inr terminal, _ => Sum.inr terminal
      | Sum.inr _, Sum.inl terminal, _ => Sum.inl terminal
      | Sum.inr ℓ, Sum.inr terminal, h =>
          Sum.inr (liftTerminal fixed ℓ (childSelection _ _ selection false A) terminal
            fun heq => h (congrArg Sum.inr heq))

/-- The lifted terminal component carries the same actual data. -/
theorem terminalData_liftTerminal {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
      (terminal : TerminalComponent tree) (h : terminalLeaf tree terminal ≠ leaf),
      terminalData (graftLeaf tree leaf A) (liftTerminal tree leaf A terminal h) =
        terminalData tree terminal
  | .leaf _ _, _, _, _, h => absurd (Subsingleton.elim (α := Unit) _ _) h
  | .cut _ free fixed, ℓ, A, terminal, h => by
      rcases ℓ with ℓ | ℓ <;> rcases terminal with terminal | terminal
      · exact terminalData_liftTerminal free ℓ _ terminal _
      · rfl
      · rfl
      · exact terminalData_liftTerminal fixed ℓ _ terminal _

/-- The lifted terminal component has the same original atoms. -/
theorem terminalAtoms_liftTerminal {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
      (terminal : TerminalComponent tree) (h : terminalLeaf tree terminal ≠ leaf),
      terminalAtoms (graftLeaf tree leaf A) (liftTerminal tree leaf A terminal h) =
        terminalAtoms tree terminal
  | .leaf _ _, _, _, _, h => absurd (Subsingleton.elim (α := Unit) _ _) h
  | .cut selection free fixed, ℓ, A, terminal, h => by
      rcases ℓ with ℓ | ℓ <;> rcases terminal with terminal | terminal
      · show terminalAtoms (.cut selection (graftLeaf free ℓ (childSelection _ _ selection true A))
            fixed)
            (Sum.inl (liftTerminal free ℓ (childSelection _ _ selection true A) terminal
              fun heq => h (congrArg Sum.inl heq))) =
          terminalAtoms (.cut selection free fixed) (Sum.inl terminal)
        rw [terminalAtoms_inl, terminalAtoms_inl,
          terminalAtoms_liftTerminal free ℓ (childSelection _ _ selection true A) terminal]
      · rfl
      · rfl
      · show terminalAtoms (.cut selection free
            (graftLeaf fixed ℓ (childSelection _ _ selection false A)))
            (Sum.inr (liftTerminal fixed ℓ (childSelection _ _ selection false A) terminal
              fun heq => h (congrArg Sum.inr heq))) =
          terminalAtoms (.cut selection free fixed) (Sum.inr terminal)
        rw [terminalAtoms_inr, terminalAtoms_inr,
          terminalAtoms_liftTerminal fixed ℓ (childSelection _ _ selection false A) terminal]

section Chart

variable (d : ℕ)

/-- **The coarse reader.**  Read the terminal coordinates of a tree from the
terminal coordinates of its refinement at one leaf: literally the same
coordinates on every untouched terminal component, and the actual inverse
cut chart followed by the leaf's component chart on the refined leaf. -/
def coarsen {data : MoleculeData} {wf : data.WellFormed} :
    (tree : CutTree data wf) → (leaf : LeafIndex tree) → (A : Finset data.incidence.Atom) →
      ((terminal : TerminalComponent (graftLeaf tree leaf A)) →
        Definition73RealAssociatedVariables d
          (terminalData (graftLeaf tree leaf A) terminal).incidence) →
      (terminal : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence
  | .leaf data wf => fun _ A input =>
      terminalMeasurableEquiv (.leaf data wf) d
        ((terminalMeasurableEquiv (graftLeaf (.leaf data wf) () A) d).symm input)
  | .cut selection free fixed => fun ℓ A input terminal =>
      match ℓ, terminal with
      | Sum.inl ℓ, Sum.inl terminal =>
          coarsen free ℓ (childSelection _ _ selection true A)
            (fun terminal => input (Sum.inl terminal)) terminal
      | Sum.inl _, Sum.inr terminal => input (Sum.inr terminal)
      | Sum.inr _, Sum.inl terminal => input (Sum.inl terminal)
      | Sum.inr ℓ, Sum.inr terminal =>
          coarsen fixed ℓ (childSelection _ _ selection false A)
            (fun terminal => input (Sum.inr terminal)) terminal

/-- **The coarse reader is the composite of the actual charts.** -/
theorem coarsen_eq {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
      (input : (terminal : TerminalComponent (graftLeaf tree leaf A)) →
        Definition73RealAssociatedVariables d
          (terminalData (graftLeaf tree leaf A) terminal).incidence),
      coarsen d tree leaf A input =
        terminalMeasurableEquiv tree d ((terminalMeasurableEquiv (graftLeaf tree leaf A) d).symm input)
  | .leaf _ _, _, _, _ => rfl
  | .cut selection free fixed, ℓ, A, input => by
      funext terminal
      rcases ℓ with ℓ | ℓ <;> rcases terminal with terminal | terminal
      · show coarsen d free ℓ _ (fun terminal => input (Sum.inl terminal)) terminal =
          terminalMeasurableEquiv free d
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
              ((generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).symm
                ((terminalMeasurableEquiv (graftLeaf free ℓ _) d).symm
                    (fun terminal => input (Sum.inl terminal)),
                  (terminalMeasurableEquiv fixed d).symm
                    (fun terminal => input (Sum.inr terminal))))).1 terminal
        rw [MeasurableEquiv.apply_symm_apply, coarsen_eq free ℓ _]
      · show input (Sum.inr terminal) =
          terminalMeasurableEquiv fixed d
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
              ((generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).symm
                ((terminalMeasurableEquiv (graftLeaf free ℓ _) d).symm
                    (fun terminal => input (Sum.inl terminal)),
                  (terminalMeasurableEquiv fixed d).symm
                    (fun terminal => input (Sum.inr terminal))))).2 terminal
        rw [MeasurableEquiv.apply_symm_apply]
        show input (Sum.inr terminal) =
          terminalMeasurableEquiv fixed d
            ((terminalMeasurableEquiv fixed d).symm (fun terminal => input (Sum.inr terminal)))
            terminal
        rw [MeasurableEquiv.apply_symm_apply]
      · show input (Sum.inl terminal) =
          terminalMeasurableEquiv free d
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
              ((generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).symm
                ((terminalMeasurableEquiv free d).symm
                    (fun terminal => input (Sum.inl terminal)),
                  (terminalMeasurableEquiv (graftLeaf fixed ℓ _) d).symm
                    (fun terminal => input (Sum.inr terminal))))).1 terminal
        rw [MeasurableEquiv.apply_symm_apply]
        show input (Sum.inl terminal) =
          terminalMeasurableEquiv free d
            ((terminalMeasurableEquiv free d).symm (fun terminal => input (Sum.inl terminal)))
            terminal
        rw [MeasurableEquiv.apply_symm_apply]
      · show coarsen d fixed ℓ _ (fun terminal => input (Sum.inr terminal)) terminal =
          terminalMeasurableEquiv fixed d
            (generalCutOutputRealAssociatedMeasurableEquiv data wf selection d
              ((generalCutOutputRealAssociatedMeasurableEquiv data wf selection d).symm
                ((terminalMeasurableEquiv free d).symm
                    (fun terminal => input (Sum.inl terminal)),
                  (terminalMeasurableEquiv (graftLeaf fixed ℓ _) d).symm
                    (fun terminal => input (Sum.inr terminal))))).2 terminal
        rw [MeasurableEquiv.apply_symm_apply, coarsen_eq fixed ℓ _]

/-- **Complete original-state reconstruction commutes with refinement.** -/
theorem symm_coarsen {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
    (input : (terminal : TerminalComponent (graftLeaf tree leaf A)) →
      Definition73RealAssociatedVariables d
        (terminalData (graftLeaf tree leaf A) terminal).incidence) :
    (terminalMeasurableEquiv tree d).symm (coarsen d tree leaf A input) =
      (terminalMeasurableEquiv (graftLeaf tree leaf A) d).symm input := by
  rw [coarsen_eq, MeasurableEquiv.symm_apply_apply]

/-- **Untouched terminal components are read identically** (heterogeneous
equality recording exactly the data equality `terminalData_liftTerminal`). -/
theorem coarsen_lift {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
      (input : (terminal : TerminalComponent (graftLeaf tree leaf A)) →
        Definition73RealAssociatedVariables d
          (terminalData (graftLeaf tree leaf A) terminal).incidence)
      (terminal : TerminalComponent tree) (h : terminalLeaf tree terminal ≠ leaf),
      HEq (coarsen d tree leaf A input terminal) (input (liftTerminal tree leaf A terminal h))
  | .leaf _ _, _, _, _, _, h => absurd (Subsingleton.elim (α := Unit) _ _) h
  | .cut _ free fixed, ℓ, A, input, terminal, h => by
      rcases ℓ with ℓ | ℓ <;> rcases terminal with terminal | terminal
      · exact coarsen_lift free ℓ _ (fun terminal => input (Sum.inl terminal)) terminal _
      · exact HEq.refl _
      · exact HEq.refl _
      · exact coarsen_lift fixed ℓ _ (fun terminal => input (Sum.inr terminal)) terminal _

/-- **The current inherited fixed parameters are unchanged by a refinement
elsewhere.**  On every untouched terminal component the copied fixed
parameters read from the refined coordinates are those read from the coarse
coordinates through `coarsen` (heterogeneous equality recording
`terminalData_liftTerminal`); on the fixed side of a cut whose free side is
refined this uses that the complete free state reconstructed from the refined
free coordinates is the one reconstructed from the coarse ones. -/
theorem terminalFixedParameters_lift {data : MoleculeData} {wf : data.WellFormed} :
    ∀ (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
      (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (input : (terminal : TerminalComponent (graftLeaf tree leaf A)) →
        Definition73RealAssociatedVariables d
          (terminalData (graftLeaf tree leaf A) terminal).incidence)
      (terminal : TerminalComponent tree) (h : terminalLeaf tree terminal ≠ leaf),
      HEq (terminalFixedParameters (graftLeaf tree leaf A) d originalFixed input
          (liftTerminal tree leaf A terminal h))
        (terminalFixedParameters tree d originalFixed (coarsen d tree leaf A input) terminal)
  | .leaf _ _, _, _, _, _, _, h => absurd (Subsingleton.elim (α := Unit) _ _) h
  | .cut selection free fixed, ℓ, A, originalFixed, input, terminal, h => by
      rcases ℓ with ℓ | ℓ <;> rcases terminal with terminal | terminal
      · exact terminalFixedParameters_lift free ℓ (childSelection _ _ selection true A)
          (generalCutFreeFixedParameters data wf selection d originalFixed)
          (fun terminal => input (Sum.inl terminal)) terminal _
      · show HEq
          (terminalFixedParameters fixed d
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d originalFixed
                ((terminalMeasurableEquiv
                  (graftLeaf free ℓ (childSelection _ _ selection true A)) d).symm
                  (fun part => input (Sum.inl part)))))
            (fun part => input (Sum.inr part)) terminal)
          (terminalFixedParameters fixed d
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d originalFixed
                ((terminalMeasurableEquiv free d).symm
                  (coarsen d free ℓ (childSelection _ _ selection true A)
                    (fun part => input (Sum.inl part))))))
            (fun part => input (Sum.inr part)) terminal)
        rw [symm_coarsen]
      · exact HEq.refl _
      · exact terminalFixedParameters_lift fixed ℓ (childSelection _ _ selection false A)
          (generalCutOutputFixedParameters data wf selection d false
            (generalCutAnchoredParameters data wf selection d originalFixed
              ((terminalMeasurableEquiv free d).symm (fun part => input (Sum.inl part)))))
          (fun terminal => input (Sum.inr terminal)) terminal _

theorem measurable_coarsen {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (leaf : LeafIndex tree) (A : Finset data.incidence.Atom) :
    Measurable (coarsen d tree leaf A) := by
  have : coarsen d tree leaf A = fun input =>
      terminalMeasurableEquiv tree d
        ((terminalMeasurableEquiv (graftLeaf tree leaf A) d).symm input) :=
    funext (coarsen_eq d tree leaf A)
  rw [this]
  exact (terminalMeasurableEquiv tree d).measurable.comp
    (terminalMeasurableEquiv (graftLeaf tree leaf A) d).symm.measurable

/-! ## 3. Splitting cells on the current terminal coordinates -/

/-- A cell specified on the terminal coordinates of the current actual tree,
read in the original variables through the actual chart of that tree. -/
def terminalCell {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
    (cell : Set ((terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)) :
    Set (Definition73RealAssociatedVariables d data.incidence) :=
  terminalMeasurableEquiv tree d ⁻¹' cell

theorem measurableSet_terminalCell {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf)
    {cell : Set ((terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)}
    (hcell : MeasurableSet cell) : MeasurableSet (terminalCell d tree cell) :=
  hcell.preimage (terminalMeasurableEquiv tree d).measurable

/-- **Cut → split → refinement.**  The cell of a splitting decided on the
current tree is the cell read on the refined tree through the coarse reader. -/
theorem terminalCell_graftLeaf {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (leaf : LeafIndex tree) (A : Finset data.incidence.Atom)
    (cell : Set ((terminal : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)) :
    terminalCell d (graftLeaf tree leaf A) (coarsen d tree leaf A ⁻¹' cell) =
      terminalCell d tree cell := by
  ext input
  simp only [terminalCell, Set.mem_preimage, coarsen_eq, MeasurableEquiv.symm_apply_apply]

end Chart

/-! ## 4. The actual cutting phase -/

/-- **The actual cutting phase.**  A cut removes a subset of an existing
block as free (the legacy legality condition, here part of the data); a
splitting is decided on the terminal coordinates of the current actual tree. -/
inductive CutStaged (d : ℕ) {data : MoleculeData} {wf : data.WellFormed} :
    CutTree data wf → Type
  | leaf {tree : CutTree data wf} : CutStaged d tree
  | cut {tree : CutTree data wf} (k : ℕ) (hk : k < (blocks tree).length)
      (A : Finset data.incidence.Atom) (hA : A ⊆ (blocks tree)[k])
      (next : CutStaged d (graftLeaf tree (blockLeaf tree k hk) A)) : CutStaged d tree
  | split {tree : CutTree data wf} (n : ℕ)
      (cells : Fin n → Set ((terminal : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence))
      (hwf : SplitWellFormed cells) (hmeas : ∀ j, MeasurableSet (cells j))
      (next : Fin n → CutStaged d tree) : CutStaged d tree

namespace CutStaged

variable {d : ℕ} {data : MoleculeData} {wf : data.WellFormed}

/-- The legacy schedule of an actual cutting phase. -/
def normalize : {tree : CutTree data wf} → CutStaged d tree →
    OperationTree data.incidence (Definition73RealAssociatedVariables d data.incidence)
  | _, .leaf => .leaf
  | _, .cut k _ A _ next => .cut k A (normalize next)
  | tree, .split n cells _ _ next =>
      .split n (fun j => terminalCell d tree (cells j)) (fun j => normalize (next j))

theorem splitCertified_normalize :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree), SplitCertified (normalize cs)
  | _, .leaf => trivial
  | _, .cut _ _ _ _ next => splitCertified_normalize next
  | tree, .split _ cells hwf hmeas next =>
      ⟨Staged_splitWellFormed_preimage cells hwf _,
        fun j => measurableSet_terminalCell d tree (hmeas j),
        fun j => splitCertified_normalize (next j)⟩
where
  Staged_splitWellFormed_preimage {V W : Type} {n : ℕ} (cells : Fin n → Set W)
      (hwf : SplitWellFormed cells) (f : V → W) : SplitWellFormed (fun j => f ⁻¹' cells j) := by
    intro v
    obtain ⟨j, hj, huniq⟩ := hwf (f v)
    exact ⟨j, hj, fun j' hj' => huniq j' hj'⟩

/-- A branch of the actual cutting phase. -/
inductive Branch : {tree : CutTree data wf} → CutStaged d tree → Type
  | leaf {tree : CutTree data wf} : Branch (CutStaged.leaf (tree := tree))
  | cut {tree : CutTree data wf} {k : ℕ} {hk : k < (blocks tree).length}
      {A : Finset data.incidence.Atom} {hA : A ⊆ (blocks tree)[k]}
      {next : CutStaged d (graftLeaf tree (blockLeaf tree k hk) A)} :
      Branch next → Branch (CutStaged.cut k hk A hA next)
  | split {tree : CutTree data wf} {n : ℕ}
      {cells : Fin n → Set ((terminal : TerminalComponent tree) →
        Definition73RealAssociatedVariables d (terminalData tree terminal).incidence)}
      {hwf : SplitWellFormed cells} {hmeas : ∀ j, MeasurableSet (cells j)}
      {next : Fin n → CutStaged d tree} (j : Fin n) :
      Branch (next j) → Branch (CutStaged.split n cells hwf hmeas next)

/-- The actual tree reached at the end of a branch. -/
def finalTree : {tree : CutTree data wf} → {cs : CutStaged d tree} → Branch cs → CutTree data wf
  | tree, .leaf, .leaf => tree
  | _, .cut _ _ _ _ _, .cut b => finalTree b
  | _, .split _ _ _ _ _, .split _ b => finalTree b

/-- The cumulative cell of a branch: every splitting read through the chart
of the tree current when it was decided. -/
def cumulativeCell : {tree : CutTree data wf} → {cs : CutStaged d tree} → Branch cs →
    Set (Definition73RealAssociatedVariables d data.incidence)
  | _, .leaf, .leaf => Set.univ
  | _, .cut _ _ _ _ _, .cut b => cumulativeCell b
  | tree, .split _ cells _ _ _, .split j b => terminalCell d tree (cells j) ∩ cumulativeCell b

/-- The legacy cuts performed along a branch. -/
def cutList : {tree : CutTree data wf} → {cs : CutStaged d tree} → Branch cs →
    List (ℕ × Finset data.incidence.Atom)
  | _, .leaf, .leaf => []
  | _, .cut k _ A _ _, .cut b => (k, A) :: cutList b
  | _, .split _ _ _ _ _, .split _ b => cutList b

def toBranch : {tree : CutTree data wf} → {cs : CutStaged d tree} → Branch cs →
    OperationTree.Branch (normalize cs)
  | _, .leaf, .leaf => OperationTree.Branch.leaf
  | _, .cut _ _ _ _ _, .cut b => OperationTree.Branch.cut (toBranch b)
  | _, .split _ _ _ _ _, .split j b => OperationTree.Branch.split j (toBranch b)

def ofBranch : {tree : CutTree data wf} → (cs : CutStaged d tree) →
    OperationTree.Branch (normalize cs) → Branch cs
  | _, .leaf, _ => Branch.leaf
  | _, .cut _ _ _ _ next, b =>
      match b with
      | OperationTree.Branch.cut b => Branch.cut (ofBranch next b)
  | _, .split _ _ _ _ next, b =>
      match b with
      | OperationTree.Branch.split j b => Branch.split j (ofBranch (next j) b)

theorem ofBranch_toBranch :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (β : Branch cs),
      ofBranch cs (toBranch β) = β
  | _, .leaf, .leaf => rfl
  | _, .cut _ _ _ _ _, .cut b => congrArg Branch.cut (ofBranch_toBranch b)
  | _, .split _ _ _ _ _, .split j b => congrArg (Branch.split j) (ofBranch_toBranch b)

theorem toBranch_ofBranch :
    ∀ {tree : CutTree data wf} (cs : CutStaged d tree) (b : OperationTree.Branch (normalize cs)),
      toBranch (ofBranch cs b) = b
  | _, .leaf, b => by cases b; rfl
  | _, .cut _ _ _ _ next, b => by
      cases b with
      | cut b => exact congrArg OperationTree.Branch.cut (toBranch_ofBranch next b)
  | _, .split _ _ _ _ next, b => by
      cases b with
      | split j b => exact congrArg (OperationTree.Branch.split j) (toBranch_ofBranch (next j) b)

/-- **Exact branch correspondence** with the legacy schedule. -/
def branchEquiv {tree : CutTree data wf} (cs : CutStaged d tree) :
    Branch cs ≃ OperationTree.Branch (normalize cs) where
  toFun := toBranch
  invFun := ofBranch cs
  left_inv := ofBranch_toBranch
  right_inv := toBranch_ofBranch cs

instance instFintypeBranch {tree : CutTree data wf} (cs : CutStaged d tree) :
    Fintype (Branch cs) :=
  Fintype.ofEquiv _ (branchEquiv cs).symm

theorem cutList_toBranch :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (β : Branch cs),
      OperationTree.P818.Branch.cutList (toBranch β) = cutList β
  | _, .leaf, .leaf => rfl
  | _, .cut _ _ _ _ _, .cut b => congrArg _ (cutList_toBranch b)
  | _, .split _ _ _ _ _, .split _ b => cutList_toBranch b

/-- **Every cumulative cell is read exactly by the schedule.** -/
theorem cells_toBranch :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (β : Branch cs),
      OperationTree.P818.Branch.cells (toBranch β) = cumulativeCell β
  | _, .leaf, .leaf => rfl
  | _, .cut _ _ _ _ _, .cut b => cells_toBranch b
  | tree, .split _ cells _ _ _, .split j b => by
      show terminalCell d tree (cells j) ∩ OperationTree.P818.Branch.cells (toBranch b) = _
      rw [cells_toBranch b]
      rfl

theorem cells_ofBranch {tree : CutTree data wf} (cs : CutStaged d tree)
    (b : OperationTree.Branch (normalize cs)) :
    OperationTree.P818.Branch.cells b = cumulativeCell (ofBranch cs b) := by
  conv_lhs => rw [← toBranch_ofBranch cs b]
  exact cells_toBranch _

/-- **The schedule grafted onto the current tree is the actual final tree.** -/
theorem graftFold_cutList :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (β : Branch cs),
      graftFold tree (cutList β) = finalTree β
  | _, .leaf, .leaf => rfl
  | tree, .cut k hk A _ _, .cut b => by
      show graftFold (graftAt tree k A) (cutList b) = _
      rw [graftAt_eq_graftLeaf tree k hk A]
      exact graftFold_cutList b
  | _, .split _ _ _ _ _, .split _ b => graftFold_cutList b

/-- **The actual tree of every branch of the cutting phase**, started from the
untouched tree, is the tree its schedule builds. -/
theorem toCutTree_toBranch {cs : CutStaged d (.leaf data wf)} (β : Branch cs) :
    Branch.toCutTree wf (toBranch β) = finalTree β := by
  show graftFold (.leaf data wf) (OperationTree.P818.Branch.cutList (toBranch β)) = _
  rw [cutList_toBranch]
  exact graftFold_cutList β

/-- **Legacy legality is produced by the actual cutting phase**: every cut of
the schedule is legal on the legacy molecule corresponding to the current
actual tree. -/
theorem legal_toBranch :
    ∀ {tree : CutTree data wf} {cs : CutStaged d tree} (β : Branch cs)
      (mol : data.incidence.CutMolecule) (restriction :
        Set (Definition73RealAssociatedVariables d data.incidence)),
      Corresponds tree mol → (toBranch β).Legal ⟨mol, restriction⟩
  | _, .leaf, .leaf, _, _, _ => trivial
  | tree, .cut k hk A hA next, .cut b, mol, restriction, hcorr => by
      have hk' : k < mol.length := by
        unfold Corresponds at hcorr
        rw [← hcorr, List.length_map] at hk
        exact hk
      have hmol : (mol.map CutComponent.atoms)[k]'(by simpa using hk') = (blocks tree)[k] :=
        List.getElem_of_eq hcorr _
      have hlegal : mol.LegalCut k A := by
        refine ⟨mol[k], List.getElem?_eq_getElem hk', ?_⟩
        have : (mol.map CutComponent.atoms)[k]'(by simpa using hk') = (mol[k]).atoms :=
          List.getElem_map _
        rw [this] at hmol
        rw [hmol]
        exact hA
      refine ⟨hlegal, ?_⟩
      have hcorr' : Corresponds (graftLeaf tree (blockLeaf tree k hk) A) (mol.cutAt k A) := by
        rw [← graftAt_eq_graftLeaf tree k hk A]
        exact corresponds_graftAt hcorr hlegal
      exact legal_toBranch b _ _ hcorr'
  | tree, .split _ cells hwf _ _, .split j b, mol, restriction, hcorr =>
      ⟨splitCertified_normalize.Staged_splitWellFormed_preimage cells hwf _,
        legal_toBranch b mol _ hcorr⟩

/-- Legality from the untouched tree, for a molecule with at least one atom. -/
theorem legal_toBranch_initial {cs : CutStaged d (.leaf data wf)} (β : Branch cs)
    (hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅) :
    (toBranch β).Legal (initialState data.incidence _) :=
  legal_toBranch β _ _ (corresponds_leaf hne)

/-- Hence the block correspondence holds for every branch of the cutting phase
with no legality premise. -/
theorem corresponds_finalTree {cs : CutStaged d (.leaf data wf)} (β : Branch cs)
    (hne : (Finset.univ : Finset data.incidence.Atom) ≠ ∅) :
    Corresponds (finalTree β)
      (OperationTree.Branch.run (toBranch β) (initialState data.incidence _)).molecule := by
  rw [← toCutTree_toBranch β]
  exact corresponds_toCutTree wf (toBranch β) hne (legal_toBranch_initial β hne)

end CutStaged

end

end Boltzmann.Molecule.ActualProfileCutTree.P818
