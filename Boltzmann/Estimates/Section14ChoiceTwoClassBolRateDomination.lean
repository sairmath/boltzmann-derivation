module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateAllocation
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateSpine
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateCore

/-!
# Pointwise domination of the weighted branch tests (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Points 1--5 (printed pp. 175--177).

At a state reassembled from terminal inputs with the constant root tuple
`z = freeTransport (-query) phase` (the input of the ordered integral of a
branch, `maxwell_density_eq_branch_ordered`), a nonzero branch test lies in its
branch region, the recovered root-boundary state is the copied regular-contact
state it came from, its clocks lie in the strict time domain, its speeds below
the cap and its positions in the localization balls, and the output-weighted
branch test is at most `B` times the product of the supported terminal factors
(`branch_domination`, from `piece_weighted_le_terminal_product`). The root
weight is read at the root top end of the recovered state, which is the fixed
root tuple (`stateRecover_root_eq`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule RetainedFixedTopDisintegration
open ActualProfileCutTree ActualCutTreeFinalComponentOrder Section14CausalNearEnvelope
open Section14SelectedNativeIntegration ActualTerminalLocalLaws
open scoped ENNReal

noncomputable section

section Domination

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
  (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

local notation "Bd" => M.section14RootBoundary uniqueRoot connected hasAtom
local notation "Root" => M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
local notation "Reg" => M.section14RegularizedData uniqueRoot connected hasAtom noLinks
local notation "regWf" => M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer

/-- The root top end of a recovered reassembled state carries the constant
root tuple. -/
theorem stateRecover_root_eq {d : ℕ} (tree : CutTree (Reg) (regWf)) (z : Boltzmann.PhasePoint d)
    (x : Inputs tree d) :
    (Section14RootSegment.stateRecover (Root) (originalState tree d (fun _ => z) x)).1 (Root).1.1 = z := by
  have fixedForm : (Bd).data.incidence.edgeForm (Root).1.1 = .nonemptyEnd .fixed :=
    ((Bd).data.incidence.mem_fixedEndEdges _).mp (Root).2
  have notSplit : ¬ Section14RootSegment.SplitAt (Root) (Root).1.1 := by
    intro split
    have bond := split.1
    rw [fixedForm] at bond
    cases bond
  have fixedMem : Section14RootSegment.edgeNaming (Root) (.inl ⟨(Root).1.1, notSplit⟩) ∈
      (Reg).incidence.fixedEndEdges := by
    apply ((Reg).incidence.mem_fixedEndEdges _).mpr
    exact (Section14RootSegment.raw_edgeForm_named (Root) (.inl ⟨(Root).1.1, notSplit⟩)).trans fixedForm
  change (if split : Section14RootSegment.SplitAt (Root) (Root).1.1 then
      (originalState tree d (fun _ => z) x).1
        (Section14RootSegment.edgeNaming (Root) (.inr (⟨(Root).1.1, split⟩, .bottom)))
    else (originalState tree d (fun _ => z) x).1
        (Section14RootSegment.edgeNaming (Root) (.inl ⟨(Root).1.1, split⟩))) = z
  rw [dite_eq_right notSplit]
  exact definition73GlueFixedPhase_apply_fixed d (Reg).incidence (fun _ => z) _ ⟨_, fixedMem⟩

/-- The product of the supported terminal factors of a cut tree of the
regularized molecule, read on a regularized state. -/
def regularizedTerminalProduct
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tree : CutTree (Reg) (regWf)) {d : ℕ} (tau : PositiveLayerWidth) (epsilon beta : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (Reg).incidence) : ℝ≥0∞ :=
  ∏ terminal : TerminalComponent tree,
    ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor (terminalData tree terminal)
      (terminalPresentations tree (Section14RootSegment.presentations (Root)
        (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
          (presentations atom))) terminal) tau epsilon (beta / 8)
      (originalRead tree d terminal state))

/-- **The allocation at a copied contact state** in the form of the terminal
product: the root weight read at the fixed root tuple. -/
theorem copied_allocation
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonnegative : 0 ≤ beta)
    {ell : ℕ} (positive : 1 ≤ ell) (inRange : ell - 1 ≤ L)
    (V : Finset (Bd).data.incidence.Edge) (subset : V ⊆ (Bd).data.incidence.bottomEndEdges)
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞)
    (gaussian : ∀ state, q state ≤ ∏ edge : (Bd).data.incidence.BottomEnd, ENNReal.ofReal (Real.exp
      (-(if edge.1 ∈ V then Boltzmann.layerBeta L beta (ell - 1) - (beta / (100000 * (L : ℝ))) / 2
        else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2)))
    {B speed : ℝ} (one : 1 ≤ B)
    (velocity : ∀ v : M.data.incidence.Edge → Velocity d,
      (∀ edge, ‖v edge‖ ≤ speed) →
      (∀ atom : M.data.incidence.Atom,
        ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
          ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
      (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
        v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot)) →
      (∏ atom : M.data.incidence.Atom,
        (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
        B * Real.exp ((beta / (100000 * (L : ℝ))) *
          ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2))
    (tree : CutTree (Reg) (regWf)) (tau : PositiveLayerWidth) {epsilon : ℝ}
    (original : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence)
    (domain : original.2 ∈ definition73RealAssociatedTimeDomain (Bd).data.layers tau)
    (contact : ∀ atom, original ∈ (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
      (presentations atom)).definition73RegularContactStateSet epsilon)
    (cutoff : ∀ edge, ‖(original.1 edge).2‖ ≤ speed)
    (phase : Boltzmann.PhasePoint d) (rootSpeed : ‖(original.1 (Root).1.1).2‖ = ‖phase.2‖) :
    maxwellianWeight (Boltzmann.layerBeta L beta ell) phase * q original ≤
      ENNReal.ofReal B * regularizedTerminalProduct M uniqueRoot connected hasAtom noLinks singleLayer
        presentations tree tau epsilon beta (Section14RootSegment.stateCopy (Root) original) := by
  have allocation := piece_weighted_le_terminal_product M uniqueRoot connected hasAtom presentations
    positiveLayers betaNonnegative inRange V subset q gaussian one velocity noLinks singleLayer tree tau
    original domain contact cutoff
  have previous : ell - 1 + 1 = ell := by omega
  have weight : maxwellianWeight (Boltzmann.layerBeta L beta ell) phase =
      ENNReal.ofReal (Real.exp (Boltzmann.layerBeta L beta (ell - 1 + 1) * ‖(original.1 (Root).1.1).2‖ ^ 2)) := by
    rw [previous, rootSpeed]
    rfl
  rw [weight]
  exact allocation

/-- **A nonzero branch test comes from a copied contact state** in the
support of the recovered piece. -/
theorem branch_support
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} {epsilon : ℝ}
    (q : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence → ℝ≥0∞)
    {I : Type} [Fintype I]
    (pkg : Section14GainPackage (Reg) epsilon
      (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d) epsilon) I)
    (qCase : (I → Fin 2) → Definition73AllEdgeRealAssociatedVariables d (Reg).incidence → ℝ≥0∞)
    (branch : I → Fin 2)
    (dominated : ∀ state, qCase branch state ≤ q (Section14RootSegment.stateRecover (Root) state))
    (caseSupport : ∀ state, qCase branch state ≠ 0 → state ∈ pkg.caseRegion branch)
    (state : Definition73AllEdgeRealAssociatedVariables d (Reg).incidence) (nonzero : qCase branch state ≠ 0) :
    state ∈ pkg.caseRegion branch ∧
      ∃ original : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence,
        (∀ atom, original ∈ (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom
          (presentations atom)).definition73RegularContactStateSet epsilon) ∧
        Section14RootSegment.stateCopy (Root) original = state ∧
        Section14RootSegment.stateRecover (Root) state = original ∧ q original ≠ 0 := by
  have region := caseSupport state nonzero
  refine ⟨region, ?_⟩
  obtain ⟨original, contact, copied⟩ := region.1
  have recovered : Section14RootSegment.stateRecover (Root) state = original := by
    rw [← copied, Section14RootSegment.stateRecover_stateCopy]
  refine ⟨original, contact, copied, recovered, ?_⟩
  intro zero
  apply nonzero
  have bound := dominated state
  rw [recovered, zero] at bound
  exact le_antisymm bound bot_le

/-- The copied state reads the original phases through the root segment. -/
theorem stateCopy_apply {d : ℕ} (original : Definition73AllEdgeRealAssociatedVariables d (Bd).data.incidence)
    (edge : (Reg).incidence.Edge) :
    (Section14RootSegment.stateCopy (Root) original).1 edge =
      original.1 (Section14RootSegment.originalEdge (Root) ((Section14RootSegment.edgeNaming (Root)).symm edge)) :=
  rfl

end Domination

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
