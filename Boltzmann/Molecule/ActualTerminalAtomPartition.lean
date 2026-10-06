module

public import Boltzmann.Molecule.Definition818ActualTerminalStarOrigin
public import Boltzmann.Molecule.Definition818ActualTerminalLocalLaws
public import Boltzmann.Molecule.Definition812GeneralCutAnchors

/-!
# Original atom ownership in every actual terminal component

Definition 8.16 and the cutting induction in Proposition 8.18, locked
arXiv:2408.07818v3, printed pp. 73--74. This uses the existing CutTree and
ALL its TerminalComponent indices, including atom-empty components.
Original atoms are partitioned through actual singleton-component and cut
decoders. Original maximal classes are split when two of their original
incident atoms belong to different terminal components, not when two bond
labels differ. This retains the genuine single-bond affected case.

A split class supplies an actual affected-selection witness from one
terminal's original atom fiber. Positive original bond count follows from
the existing mixed-class theorem, without a caller witness or positivity
premise. No measure, root normalization or whole-tree source law is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalAtomPartition

open Classical ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualComponentCarrierPartition ActualComponentProfileDensity
open ActualTerminalLocalLaws
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment RawIncidence.OvSegment.AffectedSegmentPorts
open RawIncidence.OvSegment.GeneralCutAnchors
open scoped ENNReal

noncomputable section

/-- Every actual terminal atom has its unique literal original atom.
Atom-empty terminals remain in the dependent sigma's index. -/
def terminalAtomSigmaEquiv {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    (Σ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.Atom) ≃ data.incidence.Atom :=
  match tree with
  | .leaf data wf => atomSigmaEquiv data wf
  | .cut selection free fixed =>
      (Equiv.sumSigmaDistrib
        (α := TerminalComponent free) (β := TerminalComponent fixed)
        (fun terminal : TerminalComponent free ⊕ TerminalComponent fixed =>
          (terminalData (.cut selection free fixed) terminal).incidence.Atom)).trans
        ((Equiv.sumCongr (terminalAtomSigmaEquiv free)
          (terminalAtomSigmaEquiv fixed)).trans
          (generalCutOutputAtomSumEquiv data wf selection))

/-- Leaves use the existing complete-component partition, not an atom list. -/
theorem terminalAtomSigmaEquiv_leaf (data : MoleculeData) (wf : data.WellFormed) :
    terminalAtomSigmaEquiv (.leaf data wf) = atomSigmaEquiv data wf := rfl

section Cut

variable {data : MoleculeData} {wf : data.WellFormed}
  (selection : Finset data.incidence.Atom)
  (free : CutTree (generalCutOutputData data wf selection true)
    (generalCutOutputData_wellFormed data wf selection true))
  (fixed : CutTree (generalCutOutputData data wf selection false)
    (generalCutOutputData_wellFormed data wf selection false))

/-- Free descendants use the actual free-output original atom decoder. -/
theorem terminalAtomSigmaEquiv_inl (terminal : TerminalComponent free)
    (atom : (terminalData free terminal).incidence.Atom) :
    terminalAtomSigmaEquiv (.cut selection free fixed) ⟨Sum.inl terminal, atom⟩ =
      (generalCutOutputAtomEquiv data wf selection true
        (terminalAtomSigmaEquiv free ⟨terminal, atom⟩)).val := rfl

/-- Fixed descendants use the actual fixed-output original atom decoder. -/
theorem terminalAtomSigmaEquiv_inr (terminal : TerminalComponent fixed)
    (atom : (terminalData fixed terminal).incidence.Atom) :
    terminalAtomSigmaEquiv (.cut selection free fixed) ⟨Sum.inr terminal, atom⟩ =
      (generalCutOutputAtomEquiv data wf selection false
        (terminalAtomSigmaEquiv fixed ⟨terminal, atom⟩)).val := rfl

end Cut

/-- The existing terminal profile reads precisely this original atom,
pointwise and for arbitrary profiles, without measurability or AE premises. -/
theorem terminalProfiles_atom_readback
    {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ) :
    ∀ (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
      (terminal : TerminalComponent tree) (atom : (terminalData tree terminal).incidence.Atom)
      (point : Definition73LocalPhaseTimeOutput d),
      terminalProfiles tree d profiles terminal atom point =
        profiles (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) point := by
  induction tree with
  | leaf data wf =>
      intro profiles terminal atom point
      rfl
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro profiles terminal atom point
      cases terminal with
      | inl terminal =>
          exact ihFree
            (fun original => profiles
              (generalCutOutputAtomEquiv data wf selection true original).val)
            terminal atom point
      | inr terminal =>
          exact ihFixed
            (fun original => profiles
              (generalCutOutputAtomEquiv data wf selection false original).val)
            terminal atom point

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)

/-- The actual terminal owner of an original atom, obtained by the inverse
of the literal partition, not chosen from a coverage assumption. -/
def terminalOfOriginalAtom (atom : data.incidence.Atom) : TerminalComponent tree :=
  ((terminalAtomSigmaEquiv tree).symm atom).1

/-- The original decoder followed by ownership recovers the same terminal. -/
theorem terminalOfOriginalAtom_sigma (terminal : TerminalComponent tree)
    (atom : (terminalData tree terminal).incidence.Atom) :
    terminalOfOriginalAtom tree (terminalAtomSigmaEquiv tree ⟨terminal, atom⟩) =
      terminal :=
  congrArg (fun located : Σ terminal : TerminalComponent tree,
      (terminalData tree terminal).incidence.Atom => located.1)
    ((terminalAtomSigmaEquiv tree).symm_apply_apply ⟨terminal, atom⟩)

/-- Original atoms belonging to one actual complete terminal component. -/
def terminalAtomFiber (terminal : TerminalComponent tree) : Finset data.incidence.Atom := by
  classical
  exact Finset.univ.filter (fun atom => terminalOfOriginalAtom tree atom = terminal)

theorem mem_terminalAtomFiber (terminal : TerminalComponent tree)
    (atom : data.incidence.Atom) :
    atom ∈ terminalAtomFiber tree terminal ↔ terminalOfOriginalAtom tree atom = terminal := by
  classical
  simp only [terminalAtomFiber, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A maximal original class is split exactly when two of its incident
ORIGINAL atoms have different actual terminal owners. -/
def OriginalClassSplit (edgeClass : data.incidence.MaximalOvSegment) : Prop :=
  ∃ first ∈ data.incidence.segmentAtoms
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass).firstEdge,
    ∃ second ∈ data.incidence.segmentAtoms
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass).firstEdge,
      terminalOfOriginalAtom tree first ≠ terminalOfOriginalAtom tree second

/-- One copy of each split ORIGINAL class, including single-bond classes. -/
abbrev OriginalSplitClass :=
  {edgeClass : data.incidence.MaximalOvSegment // OriginalClassSplit tree edgeClass}

/-- Splitting supplies, and is detected by, an actual mixed original class
for one literal terminal's atom fiber. No bond-terminal test is substituted. -/
theorem originalClassSplit_iff_exists_affected
    (edgeClass : data.incidence.MaximalOvSegment) :
    OriginalClassSplit tree edgeClass ↔
      ∃ terminal : TerminalComponent tree,
        OriginalClassAffected wf.linePathWellFormed (terminalAtomFiber tree terminal) edgeClass := by
  constructor
  · rintro ⟨first, firstIncident, second, secondIncident, different⟩
    refine ⟨terminalOfOriginalAtom tree first, ?_⟩
    constructor
    · exact ⟨first, firstIncident,
        (mem_terminalAtomFiber tree _ first).mpr rfl⟩
    · refine ⟨second, secondIncident, ?_⟩
      intro member
      exact different ((mem_terminalAtomFiber tree _ second).mp member).symm
  · rintro ⟨terminal, ⟨first, firstIncident, firstMember⟩,
      ⟨second, secondIncident, secondNotMember⟩⟩
    refine ⟨first, firstIncident, second, secondIncident, ?_⟩
    intro sameOwner
    apply secondNotMember
    exact (mem_terminalAtomFiber tree terminal second).mpr
      (sameOwner.symm.trans ((mem_terminalAtomFiber tree terminal first).mp firstMember))

/-- Every split class has a genuine positive ORIGINAL bond count, derived
from its actual terminal atom partition and existing well-formedness. -/
theorem splitClass_bondCount_positive (edgeClass : OriginalSplitClass tree) :
    0 < (bondEdgesHighToLow
      (canonicalOriginalSegment wf.linePathWellFormed edgeClass.val)).length := by
  obtain ⟨terminal, affected⟩ :=
    (originalClassSplit_iff_exists_affected tree edgeClass.val).mp edgeClass.property
  exact affectedOriginalBondCount_positive wf.linePathWellFormed wf.parentAcyclic
    (terminalAtomFiber tree terminal) ⟨edgeClass.val, affected⟩

end

end Boltzmann.Molecule.ActualTerminalAtomPartition
