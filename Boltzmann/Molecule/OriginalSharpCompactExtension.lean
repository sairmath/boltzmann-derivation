module

public import Boltzmann.Molecule.OriginalPaperSupportCompactness
public import Mathlib.Topology.UrysohnsLemma

/-!
# A compact continuous base for the same original sharp-time test


Locked Definition 7.3/Remark 7.4, printed64--65, and Proposition 9.3,
printed78--82. Compactness is needed only for the support of the SAME
sharp-time test, not for the uncut continuous base. A genuine compact
continuous cutoff equals one on that sharp support; multiplying the base
by the cutoff leaves its sharp-time indicator unchanged at every point.
The sharp test itself is never assumed continuous.

The second theorem derives sharp compactness from the printed finite
position/velocity boxes and the literal original layer domain. It retains
all original edge coordinates, including fixed ends, all real clocks,
arbitrary dimensions and empty carriers. The radius is any real number.
No source, norm, measure, profile limit or prescribed-fiber claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalSharpCompactExtension

open Classical Set HardSphere

noncomputable section

/-- Compact support of the literal sharp test supplies a compact continuous
replacement base without changing that sharp test at any original state. -/
theorem exists_compact_continuous_extension
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q)
    (compactSharp : HasCompactSupport
      ({state : Definition73AllEdgeRealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q)) :
    ∃ Q' : Definition73AllEdgeRealAssociatedVariables d M → ℝ,
      Continuous Q' ∧ HasCompactSupport Q' ∧
        {state : Definition73AllEdgeRealAssociatedVariables d M |
          state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q' =
        {state : Definition73AllEdgeRealAssociatedVariables d M |
          state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q := by
  let Original := Definition73AllEdgeRealAssociatedVariables d M
  let event : Set Original := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := event.indicator Q
  have compactSupport : IsCompact (tsupport sharpQ) := compactSharp
  obtain ⟨cutoff, cutoffOne, _cutoffZero, compactCutoff, _cutoffRange⟩ :=
    exists_continuous_one_zero_of_isCompact compactSupport isClosed_empty
      (disjoint_empty (tsupport sharpQ))
  refine ⟨fun state => cutoff state * Q state, cutoff.continuous.mul continuousQ,
    compactCutoff.mul_right, ?_⟩
  change event.indicator (fun state => cutoff state * Q state) = event.indicator Q
  funext state
  by_cases member : state ∈ event
  · rw [Set.indicator_of_mem member, Set.indicator_of_mem member]
    by_cases zero : Q state = 0
    · rw [zero, mul_zero]
    · have sharpNonzero : sharpQ state ≠ 0 := by
        simpa only [sharpQ, Set.indicator_of_mem member] using zero
      have cutoffAt : cutoff state = 1 :=
        cutoffOne (subset_tsupport sharpQ sharpNonzero)
      rw [cutoffAt, one_mul]
  · rw [Set.indicator_of_notMem member, Set.indicator_of_notMem member]

/-- The original finite phase boxes imply the exact compact-base replacement;
membership in the strict layer domain follows from the nonzero indicator. -/
theorem exists_compact_continuous_extension_of_original_phase_box
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (centers : M.Edge → Position d) (R : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q)
    (support : ∀ state,
      ({state : Definition73AllEdgeRealAssociatedVariables d M |
        state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q) state ≠ 0 →
      (∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R)) :
    ∃ Q' : Definition73AllEdgeRealAssociatedVariables d M → ℝ,
      Continuous Q' ∧ HasCompactSupport Q' ∧
        {state : Definition73AllEdgeRealAssociatedVariables d M |
          state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q' =
        {state : Definition73AllEdgeRealAssociatedVariables d M |
          state.2 ∈ definition73RealAssociatedTimeDomain layers tau}.indicator Q := by
  let event : Set (Definition73AllEdgeRealAssociatedVariables d M) := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := event.indicator Q
  have compactSharp : HasCompactSupport sharpQ :=
    OriginalPaperSupportCompactness.hasCompactSupport_of_original_phase_box
      d M layers tau centers R sharpQ (by
        intro state nonzero
        have member : state ∈ event := by
          by_contra outside
          exact nonzero (by simp only [sharpQ, Set.indicator_of_notMem outside])
        exact ⟨member, support state nonzero⟩)
  exact exists_compact_continuous_extension d M layers tau Q continuousQ compactSharp

end

end Boltzmann.Molecule.OriginalSharpCompactExtension
