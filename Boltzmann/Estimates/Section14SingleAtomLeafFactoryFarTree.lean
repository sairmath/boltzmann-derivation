module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFar
public import Boltzmann.Molecule.ActualTerminalClassReflection

/-!
# The far `{33A}` pair bound on a sided spine, at the tree level (node B5r, H1)

Locked arXiv:2408.07818v3, Definition 8.12 (the copied fixed ends, printed pp. 71--72),
Definition 8.16 and (8.7) (printed pp. 72--74), Proposition 9.3(1) (printed pp. 78--79),
Section 14.3 Point 5 (printed pp. 176--177).

`section14_far_pair_tree_bound` is the `pairBound` of the Section 14.3 word fold
(`ordered_word_le`) for a far `{33A}` pair of a sided spine: a `ThreeLeaf` terminal `t₁`
executed first and a `TwoLeaf` terminal `t₂` executed second, each step carrying the localized
supported terminal factor read on the terminal's current state (`localFactor`), with the
terminal kernels of the spine (`sidedSpineTerminalKernel`) at their inherited boundaries
(`terminalFixedParameters`). At EVERY input `x` of the other terminals it is at most
`ε^υ |log ε|^((d+1) max 0 Cv + 4)`, provided

* `copySource`: the copy of the bond of `t₁` in `t₂` reads the SAME original coordinate as the
  bond edge of `t₁` (`ActualTerminalClassReflection.sourceEdge`);
* `ownStable`: the other fixed end of `t₂` is not moved by the input of `t₁`;
* `legal`: at an O atom the bond is not on the line of the fixed end of `t₁`;
* `far`: the two boundary values, the fixed end of `t₁` and the own fixed end of `t₂`, are
  farther apart than `nearThreshold d ε`.

Every boundary value is the original state read at a source edge
(`terminalFixedParameters_eq_sourceEdge`, from `terminalState_phase_eq_sourceEdge`), and the
step integrals of the local factors are the leaf integrals almost surely
(`localFactor_update_self_ae`), so the leaf-level bounds `section14_far_pair_outer_bound`
and `section14_(pinned_)two_leaf_contact_bound` apply. The smallness condition depends only on
`d` and the clock bound `T`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalBoundaryCausality
open Section14SelectedNativeIntegration Section14FixedTopCutStepLaw MixedFixedRootComposition
open ActualNativeFreeSpine Section14SingleAtomLeafFactory
open Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
open Boltzmann.Estimates.Section92ActualThirtyThreeAFoldSupport
open Boltzmann.Estimates.Section92ActualThirtyThreeATubeVolume
open scoped ENNReal

noncomputable section

/-! ## Terminal readers through the source edges -/

/-- The layer bounds of every terminal are the original ones. -/
theorem terminalData_layers_bounds {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (terminal : TerminalComponent tree) :
    (terminalData tree terminal).layers.bounds = data.layers.bounds := by
  induction tree with
  | leaf data wf => rfl
  | @cut data wf selection free fixed ihFree ihFixed =>
      cases terminal with
      | inl terminal => exact ihFree terminal
      | inr terminal => exact ihFixed terminal

private theorem glue_restrict_far (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

/-- The current state of a terminal reads the reassembled original state at the source edge. -/
theorem currentState_phase_eq_sourceEdge {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : Inputs tree d) (terminal : TerminalComponent tree)
    (edge : (terminalData tree terminal).incidence.Edge) :
    (currentState tree d fixed inputs terminal).1 edge =
      (originalState tree d fixed inputs).1
        (ActualTerminalClassReflection.sourceEdge tree terminal edge) := by
  rw [← originalRead_originalState tree d fixed inputs terminal]
  unfold Section14CausalNearEnvelope.originalRead
  rw [ActualTerminalClassReflection.terminalState_phase_eq_sourceEdge, glue_restrict_far]

/-- The inherited boundary of a terminal reads the reassembled original state at the source
edge of each fixed end. -/
theorem terminalFixedParameters_eq_sourceEdge {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : Inputs tree d) (terminal : TerminalComponent tree)
    (edge : Definition73FixedEdge (terminalData tree terminal).incidence) :
    terminalFixedParameters tree d fixed inputs terminal edge =
      (originalState tree d fixed inputs).1
        (ActualTerminalClassReflection.sourceEdge tree terminal edge.1) := by
  have read := currentState_phase_eq_sourceEdge tree d fixed inputs terminal edge.1
  unfold currentState at read
  dsimp only at read
  rw [definition73GlueFixedPhase_apply_fixed] at read
  exact read

/-! ## The pair bound -/

private theorem tube_log_succ_tree {d : ℕ} {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T) (Cv : ℝ) :
    ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 3)) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  obtain ⟨logBound, _⟩ := log_bound_of_le_tubeThreshold he hsmall
  have hL : 1 ≤ |Real.log epsilon| := (le_max_left _ _).trans logBound
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg he.le _)
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- **The far `{33A}` pair bound on a sided spine (tree level).** The `pairBound` of the word
fold for a `ThreeLeaf` terminal `t₁` followed by a `TwoLeaf` terminal `t₂`, at every input. -/
theorem section14_far_pair_tree_bound
    {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf} (spine : SidedSpine tree)
    (t₁ t₂ : TerminalComponent tree)
    (three : ThreeLeaf spine t₁) (two : TwoLeaf spine t₂)
    {d : ℕ} (hd : 2 ≤ d) (tau : PositiveLayerWidth) {T epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ tubeThreshold d T)
    (window : max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T)
    {beta : ℝ} (hbeta : 0 ≤ beta) (Cv speed : ℝ) (speedCap : speed ≤ |Real.log epsilon| ^ Cv)
    -- the edges of the first leaf
    (fixedEnd bondEdge : (terminalData tree t₁).incidence.Edge)
    (fixedEndMem : fixedEnd ∈ (terminalData tree t₁).incidence.fixedEndEdges)
    (bondNotFixed : bondEdge ≠ fixedEnd)
    (legal : ∀ atom : (terminalData tree t₁).incidence.Atom,
      (terminalData tree t₁).incidence.atomKind atom = .O →
        (terminalData tree t₁).incidence.lineOfEdge bondEdge ≠
          (terminalData tree t₁).incidence.lineOfEdge fixedEnd)
    -- the fixed ends of the second leaf
    (copyEdge ownEdge : (terminalData tree t₂).incidence.Edge)
    (copyMem : copyEdge ∈ (terminalData tree t₂).incidence.fixedEndEdges)
    (ownMem : ownEdge ∈ (terminalData tree t₂).incidence.fixedEndEdges)
    (distinct : copyEdge ≠ ownEdge)
    (copySource : ActualTerminalClassReflection.sourceEdge tree t₂ copyEdge =
      ActualTerminalClassReflection.sourceEdge tree t₁ bondEdge)
    -- the localized factors
    (firstFamily : (terminalData tree t₁).incidence.Definition73AtomBranchPresentationFamily)
    (firstCenters : (terminalData tree t₁).incidence.Edge → Position d)
    (secondFamily : (terminalData tree t₂).incidence.Definition73AtomBranchPresentationFamily)
    (secondCenters : (terminalData tree t₂).incidence.Edge → Position d) (radius : ℝ)
    -- the boundary
    (fixed : Definition73FixedPhaseConfiguration d data.incidence) (x : Inputs tree d)
    (own : PhasePoint d)
    (ownStable : ∀ y, terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂
      ⟨ownEdge, ownMem⟩ = own)
    (far : RawIncidence.nearThreshold d epsilon <
      dist ((terminalFixedParameters tree d fixed x t₁) ⟨fixedEnd, fixedEndMem⟩).1 own.1) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t₁).incidence epsilon) *
        (∫⁻ y, localFactor tree d fixed t₁
            (section14LeafFactor _ firstFamily tau epsilon beta firstCenters radius speed)
            (update tree d x t₁ y) *
          (ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t₂).incidence
              epsilon) *
            ∫⁻ y', localFactor tree d fixed t₂
                (section14LeafFactor _ secondFamily tau epsilon beta secondCenters radius speed)
                (update tree d (update tree d x t₁ y) t₂ y')
              ∂sidedSpineTerminalKernel spine d epsilon t₂
                (terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂))
          ∂sidedSpineTerminalKernel spine d epsilon t₁ (terminalFixedParameters tree d fixed x t₁)) ≤
      ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
        |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)) := by
  classical
  obtain ⟨threeShape, side₁, sided₁, kernel₁⟩ := three
  obtain ⟨twoShape, twoKind⟩ := two
  have noEmpty₁ : ∀ edge : (terminalData tree t₁).incidence.Edge,
      (terminalData tree t₁).incidence.edgeForm edge ≠ .emptyEnd := by
    obtain ⟨atom, _, _⟩ := threeShape
    exact terminalData_noEmpty_of_atom tree t₁ atom
  have noEmpty₂ : ∀ edge : (terminalData tree t₂).incidence.Edge,
      (terminalData tree t₂).incidence.edgeForm edge ≠ .emptyEnd := by
    obtain ⟨atom, _, _⟩ := twoShape
    exact terminalData_noEmpty_of_atom tree t₂ atom
  have window₁ : max 1 ((terminalData tree t₁).layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T := by
    rw [terminalData_layers_bounds]
    exact window
  have window₂ : max 1 ((terminalData tree t₂).layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T := by
    rw [terminalData_layers_bounds]
    exact window
  let g₁ := section14LeafFactor (terminalData tree t₁) firstFamily tau epsilon beta firstCenters
    radius speed
  let g₂ := section14LeafFactor (terminalData tree t₂) secondFamily tau epsilon beta secondCenters
    radius speed
  let c₂ := ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t₂).incidence
    epsilon)
  -- the second leaf: readback and contact bound for its kernel
  have secondFacts : (∀ boundary, ∀ᵐ state ∂sidedSpineTerminalKernel spine d epsilon t₂ boundary,
      definition73RestrictFixedPhase d (terminalData tree t₂).incidence state.1 = boundary) ∧
      ∀ boundary, c₂ * (∫⁻ state, g₂ state ∂sidedSpineTerminalKernel spine d epsilon t₂ boundary) ≤
        (lineContactPairs epsilon (-T) T ∩
            {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
          (boundary ⟨copyEdge, copyMem⟩, boundary ⟨ownEdge, ownMem⟩) := by
    rcases twoKind with ⟨side₂, sided₂, kernel₂⟩ | ⟨hasTop, hasBottom, kernel₂⟩
    · rw [kernel₂ d epsilon]
      exact ⟨fun boundary => fixedSideKernel_ae_readback _ _ _ side₂ sided₂ d epsilon boundary,
        fun boundary => section14_two_leaf_contact_bound (by omega) tau he beta speed _ _ noEmpty₂
          twoShape side₂ sided₂ window₂ copyEdge ownEdge copyMem ownMem distinct secondFamily
          secondCenters radius boundary⟩
    · rw [kernel₂ d epsilon]
      obtain ⟨atom, allAtoms, atAtom⟩ := twoShape
      have pinned := (section14_single_atom_pinned_two_leaf_bound (terminalData tree t₂)
        (terminalWellFormed tree t₂) noEmpty₂ ⟨atom, allAtoms, atAtom⟩ atom hasTop hasBottom).2.2
        d (by omega) epsilon he
      exact ⟨pinned.1,
        fun boundary => section14_pinned_two_leaf_contact_bound (by omega) tau he beta speed _ _
          noEmpty₂ ⟨atom, allAtoms, atAtom⟩ hasTop hasBottom window₂ copyEdge ownEdge copyMem ownMem
          distinct secondFamily secondCenters radius boundary⟩
  obtain ⟨readback₂, contact₂⟩ := secondFacts
  -- the first leaf: its kernel and readback
  let b₁ := terminalFixedParameters tree d fixed x t₁
  have readback₁ : ∀ᵐ state ∂sidedSpineTerminalKernel spine d epsilon t₁ b₁,
      definition73RestrictFixedPhase d (terminalData tree t₁).incidence state.1 = b₁ := by
    rw [kernel₁ d epsilon]
    exact fixedSideKernel_ae_readback _ _ _ side₁ sided₁ d epsilon b₁
  -- the inner step integral is the leaf integral at the inherited boundary
  let inner := fun y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t₁).incidence =>
    if definition73RestrictFixedPhase d (terminalData tree t₁).incidence y.1 = b₁ then
      c₂ * ∫⁻ y', g₂ y' ∂sidedSpineTerminalKernel spine d epsilon t₂
        (terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂)
    else 0
  have stepEq : (∫⁻ y, localFactor tree d fixed t₁ g₁ (update tree d x t₁ y) *
        (c₂ * ∫⁻ y', localFactor tree d fixed t₂ g₂ (update tree d (update tree d x t₁ y) t₂ y')
          ∂sidedSpineTerminalKernel spine d epsilon t₂
            (terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂))
        ∂sidedSpineTerminalKernel spine d epsilon t₁ b₁) =
      ∫⁻ y, g₁ y * inner y ∂sidedSpineTerminalKernel spine d epsilon t₁ b₁ := by
    apply lintegral_congr_ae
    filter_upwards [readback₁, localFactor_update_self_ae tree d fixed t₁ g₁ x _ readback₁]
      with y onFiber factorRead
    have innerStep : (∫⁻ y', localFactor tree d fixed t₂ g₂ (update tree d (update tree d x t₁ y) t₂ y')
        ∂sidedSpineTerminalKernel spine d epsilon t₂
          (terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂)) =
        ∫⁻ y', g₂ y' ∂sidedSpineTerminalKernel spine d epsilon t₂
          (terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂) :=
      lintegral_congr_ae (localFactor_update_self_ae tree d fixed t₂ g₂ (update tree d x t₁ y) _
        (readback₂ _))
    rw [factorRead, innerStep]
    simp only [inner, ite_eq_left onFiber]
  -- the inner function has the contact support of the bond line and the own fixed end
  have innerContact (y : Definition73AllEdgeRealAssociatedVariables d (terminalData tree t₁).incidence) :
      inner y ≤ (lineContactPairs epsilon (-T) T ∩
          {pair : PhasePoint d × PhasePoint d | ‖pair.2.2‖ ≤ speed}).indicator 1
        (y.1 bondEdge, own) := by
    by_cases onFiber : definition73RestrictFixedPhase d (terminalData tree t₁).incidence y.1 = b₁
    · simp only [inner, ite_eq_left onFiber]
      have contact := contact₂ (terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂)
      have copyRead : terminalFixedParameters tree d fixed (update tree d x t₁ y) t₂
          ⟨copyEdge, copyMem⟩ = y.1 bondEdge := by
        rw [terminalFixedParameters_eq_sourceEdge, copySource,
          ← currentState_phase_eq_sourceEdge tree d fixed (update tree d x t₁ y) t₁ bondEdge,
          currentState_update_self tree d fixed x t₁ y onFiber]
      rw [copyRead, ownStable y] at contact
      exact contact
    · simp only [inner, ite_eq_right onFiber]
      exact zero_le
  have outer := section14_far_pair_outer_bound hd tau he hsmall hbeta Cv speed speedCap
    (terminalData tree t₁) (terminalWellFormed tree t₁) noEmpty₁ threeShape side₁ sided₁ window₁
    fixedEnd bondEdge fixedEndMem bondNotFixed legal firstFamily firstCenters radius b₁ own inner
    innerContact far
  rw [← kernel₁ d epsilon] at outer
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d (terminalData tree t₁).incidence
          epsilon) * (∫⁻ y, g₁ y * inner y ∂sidedSpineTerminalKernel spine d epsilon t₁ b₁) := by
      rw [← stepEq]
    _ ≤ _ := outer.trans (tube_log_succ_tree he hsmall Cv)

end

end Boltzmann.HardSphere
