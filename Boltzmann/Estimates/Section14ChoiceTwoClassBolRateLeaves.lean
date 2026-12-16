module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFarInner

/-!
# The leaf bounds of the tally sided spine (node B5)

Locked arXiv:2408.07818v3, Proposition 9.1 ((9.2)--(9.5), the one-atom `{2}`
and `{3}` integrals, printed pp. 75--76), Section 9.2 Part 3 ((9.66)) and
Section 14.3 Point 5.

For a terminal of a sided spine certified as a `ThreeLeaf` or a `TwoLeaf`
(`Section14ChoiceTwoClassBolRateLeafKinds`), the single-atom leaf factories of
node B5r give, at EVERY boundary tuple, for the localized leaf factor
`section14LeafFactor` (the supported terminal factor times the localization
indicator):

* `threeLeaf_facts`: the kernel is carried by the boundary, and the clock bound
  `ε-factor * ∫ G(t_atom) E ≤ (∫ G) * mass` (a normal `{3}` step of the fold);
* `threeLeaf_window`: without a clock test, `ε-factor * ∫ E ≤ τ * mass` (the
  clock of an omitted `{3}`-shaped atom paid in its own layer window);
* `twoLeaf_facts`: the kernel is carried by the boundary, and
  `ε-factor * ∫ E ≤ 1` (one-sided or pinned).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory ProbabilityTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualNativeFreeSpine MixedFixedRootComposition Section14FixedTopCutStepLaw
open Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

/-- The localized leaf factor is at most the absolute supported factor. -/
theorem leafFactor_le_abs_factor (L : MoleculeData)
    (family : L.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (epsilon beta : ℝ) {d : ℕ}
    (centers : L.incidence.Edge → Position d) (radius speed : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d L.incidence) :
    section14LeafFactor L family tau epsilon beta centers radius speed state ≤
      ENNReal.ofReal |Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8) state| := by
  unfold section14LeafFactor
  calc
    _ ≤ ENNReal.ofReal (Section14SupportedTerminalAmplitude.factor L family tau epsilon (beta / 8) state) *
        1 := by
      gcongr
      by_cases located : state ∈ section14LeafLocalization L centers radius speed
      · rw [Set.indicator_of_mem located, Pi.one_apply]
      · rw [Set.indicator_of_notMem located]
        exact zero_le_one
    _ ≤ _ := by
      rw [mul_one]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- **Readback and clock bound of a single-atom whole `{3}` target** (C or O)
on its one-sided native law. -/
theorem three_target_facts (target : MoleculeData) (twf : target.WellFormed)
    (noEmpty : ∀ edge : target.incidence.Edge, target.incidence.edgeForm edge ≠ .emptyEnd)
    (shape : target.incidence.PieceIsThree Finset.univ Finset.univ)
    (atom : target.incidence.Atom) (side : Side) (sided : FixedEndsOnSide target side)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    (∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
      ∀ᵐ state ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed,
        definition73RestrictFixedPhase d target.incidence state.1 = fixed) ∧
    (∀ (family : target.incidence.Definition73AtomBranchPresentationFamily)
        (tau : PositiveLayerWidth) (beta : ℝ) (G : ℝ → ℝ≥0∞),
      Measurable G → ∀ fixed : Definition73FixedPhaseConfiguration d target.incidence,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d target.incidence epsilon) *
          (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
            |Section14SupportedTerminalAmplitude.factor target family tau epsilon (beta / 8) state|
            ∂fixedSideKernel target twf (canonicalFamily twf) side d epsilon fixed) ≤
          (∫⁻ time : ℝ, G time ∂volume) * collisionLocalizationMass (beta / 8) d) := by
  have onlyAtom : ∀ other : target.incidence.Atom, other = atom := by
    obtain ⟨chosen, allAtoms, _⟩ := shape
    exact fun other => Section14SingleAtomLeafFactory.onlyAtom_of_univ_eq_singleton allAtoms atom other
  cases kind : target.incidence.atomKind atom with
  | C =>
      have hC : target.incidence.IsCMolecule := fun other => by rw [onlyAtom other]; exact kind
      obtain ⟨_, _, _, _, _, _, _, _, facts⟩ :=
        section14_single_atom_C_three_leaf_clock_and_event_gain target twf noEmpty shape hC atom side sided
      exact ⟨(facts d hd epsilon he).1, (facts d hd epsilon he).2.1⟩
  | O =>
      have hO : ∀ other : target.incidence.Atom, target.incidence.atomKind other = .O :=
        fun other => by rw [onlyAtom other]; exact kind
      obtain ⟨_, _, _, _, _, _, _, _, facts⟩ :=
        section14_single_atom_O_three_leaf_clock_and_event_gain target twf noEmpty shape hO atom side sided
      exact ⟨(facts d hd epsilon he).1, (facts d hd epsilon he).2.1⟩

section Spine

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- **A `{3}` leaf of a sided spine:** readback and the clock bound of the
localized leaf factor at every boundary tuple. -/
theorem threeLeaf_facts (spine : SidedSpine tree) (t : TerminalComponent tree) (leaf : ThreeLeaf spine t)
    (atom : (terminalData tree t).incidence.Atom) {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon) :
    (∀ fixed : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence,
      ∀ᵐ state ∂sidedSpineTerminalKernel spine d epsilon t fixed,
        definition73RestrictFixedPhase d (terminalData tree t).incidence state.1 = fixed) ∧
    (∀ (family : (terminalData tree t).incidence.Definition73AtomBranchPresentationFamily)
        (tau : PositiveLayerWidth) (beta : ℝ) (centers : (terminalData tree t).incidence.Edge → Position d)
        (radius speed : ℝ) (G : ℝ → ℝ≥0∞), Measurable G →
      ∀ fixed : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
          (∫⁻ state, G (state.2 atom) *
            section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state
            ∂sidedSpineTerminalKernel spine d epsilon t fixed) ≤
          (∫⁻ time : ℝ, G time ∂volume) * collisionLocalizationMass (beta / 8) d) := by
  obtain ⟨shape, side, sided, kernelEq⟩ := leaf
  have noEmpty := Section14SingleAtomLeafFactory.terminalData_noEmpty_of_atom tree t atom
  obtain ⟨readback, clock⟩ := three_target_facts (terminalData tree t) (terminalWellFormed tree t) noEmpty
    shape atom side sided hd he
  rw [kernelEq d epsilon]
  refine ⟨readback, ?_⟩
  intro family tau beta centers radius speed G measurableG fixed
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ state, G (state.2 atom) * ENNReal.ofReal
          |Section14SupportedTerminalAmplitude.factor (terminalData tree t) family tau epsilon (beta / 8) state|
          ∂fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
            (canonicalFamily (terminalWellFormed tree t)) side d epsilon fixed) := by
      gcongr with state
      exact leafFactor_le_abs_factor _ family tau epsilon beta centers radius speed state
    _ ≤ _ := clock family tau beta G measurableG fixed

/-- **A `{3}` leaf without clock test:** its clock is paid in its own layer
window, `ε-factor * ∫ E ≤ τ * mass`. -/
theorem threeLeaf_window (spine : SidedSpine tree) (t : TerminalComponent tree) (leaf : ThreeLeaf spine t)
    (atom : (terminalData tree t).incidence.Atom) {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (family : (terminalData tree t).incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) (beta : ℝ) (centers : (terminalData tree t).incidence.Edge → Position d)
    (radius speed : ℝ) (fixed : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ state, section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state
          ∂sidedSpineTerminalKernel spine d epsilon t fixed) ≤
      ENNReal.ofReal (tau.1 : ℝ) * collisionLocalizationMass (beta / 8) d := by
  let lower : ℝ := ((((terminalData tree t).layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ)
  let upper : ℝ := (((terminalData tree t).layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)
  let G : ℝ → ℝ≥0∞ := (Set.Ioo lower upper).indicator 1
  have measurableG : Measurable G := measurable_one.indicator measurableSet_Ioo
  have window (state : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence) :
      section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state =
        G (state.2 atom) *
          section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state := by
    by_cases zero : section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state = 0
    · rw [zero, mul_zero]
    · have support := (section14LeafFactor_support (terminalData tree t) family tau epsilon beta centers radius
        speed state zero).1.1
      have inside : state.2 atom ∈ Set.Ioo lower upper := support.1 atom
      have one : G (state.2 atom) = 1 := by
        simp only [G]
        rw [Set.indicator_of_mem inside, Pi.one_apply]
      rw [one, one_mul]
  have volumeWindow : (∫⁻ time : ℝ, G time ∂volume) = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
    congr 1
    ring
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
        (∫⁻ state, G (state.2 atom) *
          section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state
          ∂sidedSpineTerminalKernel spine d epsilon t fixed) := by
      congr 1
      exact lintegral_congr window
    _ ≤ (∫⁻ time : ℝ, G time ∂volume) * collisionLocalizationMass (beta / 8) d :=
      (threeLeaf_facts spine t leaf atom hd he).2 family tau beta centers radius speed G measurableG fixed
    _ = _ := by rw [volumeWindow]

/-- **A `{2}` leaf of a sided spine** (one-sided or pinned): readback and
`ε-factor * ∫ E ≤ 1` at every boundary tuple. -/
theorem twoLeaf_facts (spine : SidedSpine tree) (t : TerminalComponent tree) (leaf : TwoLeaf spine t)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    (∀ fixed : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence,
      ∀ᵐ state ∂sidedSpineTerminalKernel spine d epsilon t fixed,
        definition73RestrictFixedPhase d (terminalData tree t).incidence state.1 = fixed) ∧
    (∀ (family : (terminalData tree t).incidence.Definition73AtomBranchPresentationFamily)
        (tau : PositiveLayerWidth) (beta : ℝ) (centers : (terminalData tree t).incidence.Edge → Position d)
        (radius speed : ℝ) (fixed : Definition73FixedPhaseConfiguration d (terminalData tree t).incidence),
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
          (∫⁻ state, section14LeafFactor (terminalData tree t) family tau epsilon beta centers radius speed state
            ∂sidedSpineTerminalKernel spine d epsilon t fixed) ≤ 1) := by
  have shape := leaf.1
  have kinds := leaf.2
  obtain ⟨atom, allAtoms, _⟩ := leaf.1
  have onlyAtom : ∀ other : (terminalData tree t).incidence.Atom, other = atom :=
    fun other => Section14SingleAtomLeafFactory.onlyAtom_of_univ_eq_singleton allAtoms atom other
  have noEmpty := Section14SingleAtomLeafFactory.terminalData_noEmpty_of_atom tree t atom
  rcases kinds with ⟨side, sided, kernelEq⟩ | ⟨hasTop, hasBottom, kernelEq⟩
  · obtain ⟨_, _, facts⟩ := section14_single_atom_two_leaf_bound (terminalData tree t) (terminalWellFormed tree t)
      noEmpty shape atom side sided
    obtain ⟨readback, bound⟩ := facts d hd epsilon he
    rw [kernelEq d epsilon]
    refine ⟨readback, ?_⟩
    intro family tau beta centers radius speed fixed
    calc
      _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
          (∫⁻ state, ENNReal.ofReal
            |section14ThreeEndGaussianFactor (terminalData tree t) tau epsilon beta atom .bottom family state|
            ∂fixedSideKernel (terminalData tree t) (terminalWellFormed tree t)
              (canonicalFamily (terminalWellFormed tree t)) side d epsilon fixed) := by
        gcongr with state
        exact section14LeafFactor_le_endGaussian (terminalData tree t) family atom onlyAtom tau he beta .bottom
          centers radius speed state
      _ ≤ 1 := (bound family tau beta fixed).2.2
  · obtain ⟨_, _, facts⟩ := section14_single_atom_pinned_two_leaf_bound (terminalData tree t)
      (terminalWellFormed tree t) noEmpty shape atom hasTop hasBottom
    obtain ⟨readback, bound⟩ := facts d hd epsilon he
    rw [kernelEq d epsilon]
    refine ⟨readback, ?_⟩
    intro family tau beta centers radius speed fixed
    calc
      _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t).incidence epsilon) *
          (∫⁻ state, ENNReal.ofReal
            |section14ThreeEndGaussianFactor (terminalData tree t) tau epsilon beta atom .bottom family state|
            ∂pinnedOKernel (terminalData tree t) (terminalWellFormed tree t) d epsilon fixed) := by
        gcongr with state
        exact section14LeafFactor_le_endGaussian (terminalData tree t) family atom onlyAtom tau he beta .bottom
          centers radius speed state
      _ ≤ 1 := (bound family tau beta fixed).2.2

end Spine

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
