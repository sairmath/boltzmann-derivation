module

public import Boltzmann.Molecule.Section14CausalNearEnvelope

/-!
# The causal normal Three factor after the original velocity absorption

The genuine partner Gaussian is divided by one plus the genuine relative
speed, and the original strict clock domain is retained. This is the factor
integrated by the normal Three angular estimate in the reverse integration
for (14.28)/P6.1. It depends only on the current terminal and its earlier
copied boundary; later integrations leave it unchanged. No source identity
or allocation of the whole original q is assumed or asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ThreeGaussianEnvelope
open Classical MeasureTheory HardSphere RawIncidence
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualTerminalBoundaryCausality Section14TerminalTest Section14CausalNearEnvelope
noncomputable section

private abbrev edge {M : RawIncidence} (atom : M.Atom) (side : Side)
    (p : M.Definition73AtomBranchPresentationFamily) (slot : Fin 2) : M.Edge :=
  match side with
  | .bottom => (p atom).bottomEdgeAtSlot slot
  | .top => (p atom).topEdgeAtSlot slot

/-- The normal angular amplitude retains the partner Gaussian and pays
precisely the relative-speed factor used in the original flux absorption. -/
def amplitude {M : RawIncidence} {d : ℕ} (atom : M.Atom) (side : Side)
    (p : M.Definition73AtomBranchPresentationFamily) (gamma : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ :=
  Real.exp (-gamma * ‖(state.1 (edge atom side p 1)).2‖ ^ 2) /
    ((1 : ℝ) + ‖(state.1 (edge atom side p 0)).2 - (state.1 (edge atom side p 1)).2‖)

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf)
  (d : ℕ) (terminal : TerminalComponent tree)
  (atom : (terminalData tree terminal).incidence.Atom) (side : Side)
  (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
  (tau : PositiveLayerWidth) (gamma : ℝ)

/-- Original strict clock support and the normal angular amplitude on the
complete original carrier, with all other terminal coordinates retained. -/
def envelope (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ :=
  if (originalRead tree d terminal state).2 ∈
      definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau then
    amplitude atom side p gamma (originalRead tree d terminal state)
  else 0

theorem measurable_envelope : Measurable (envelope tree d terminal atom side p tau gamma) := by
  have measurableAmplitude : Measurable (amplitude (d := d) atom side p gamma) := by
    unfold amplitude
    fun_prop
  apply Measurable.ite
  · exact (measurableSet_definition73RealAssociatedTimeDomain _ _).preimage
      (measurable_originalRead tree d terminal).snd
  · exact measurableAmplitude.comp (measurable_originalRead tree d terminal)
  · exact measurable_const

theorem envelope_nonnegative_le_one (nonnegativeGamma : 0 ≤ gamma)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    0 ≤ envelope tree d terminal atom side p tau gamma state ∧
      envelope tree d terminal atom side p tau gamma state ≤ 1 := by
  unfold envelope
  split_ifs
  · unfold amplitude
    constructor
    · exact div_nonneg (Real.exp_nonneg _) (by positivity)
    · apply (div_le_one (by positivity)).mpr
      exact (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonnegativeGamma) (sq_nonneg _))).trans
          (le_add_of_nonneg_right (norm_nonneg _))
  · exact ⟨le_refl _, zero_le_one⟩

/-- The factor supplies exactly the weighted amplitude expected by the
existing genuine normal Three kernel, without a logarithmic coefficient. -/
theorem envelope_weighted_bound
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let value := originalRead tree d terminal state
    |envelope tree d terminal atom side p tau gamma state| *
        ((1 : ℝ) + ‖(value.1 (edge atom side p 0)).2 - (value.1 (edge atom side p 1)).2‖) ≤
      Real.exp (-gamma * ‖(value.1 (edge atom side p 1)).2‖ ^ 2) := by
  dsimp only
  unfold envelope
  split_ifs
  · rw [abs_of_nonneg (show 0 ≤ amplitude atom side p gamma (originalRead tree d terminal state)
      from div_nonneg (Real.exp_nonneg _) (by positivity))]
    unfold amplitude
    rw [div_mul_cancel₀ _ (by positivity)]
  · simp only [abs_zero, zero_mul]
    exact Real.exp_nonneg _

theorem envelope_support
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (nonzero : envelope tree d terminal atom side p tau gamma state ≠ 0) :
    (originalRead tree d terminal state).2 ∈
      definition73RealAssociatedTimeDomain (terminalData tree terminal).layers tau := by
  by_contra outside
  exact nonzero (by simp only [envelope, ite_eq_right outside])

/-- Earlier normal factors survive later native integrations, including
their actual inherited/copied phases and every original signed clock. -/
theorem envelope_reassemble_later (later : TerminalComponent tree)
    (before : terminalEquivFin tree terminal < terminalEquivFin tree later)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (inputs : ∀ part : TerminalComponent tree,
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (first second : Definition73AllEdgeRealAssociatedVariables d (terminalData tree later).incidence) :
    envelope tree d terminal atom side p tau gamma (reassemble tree d fixed inputs later first) =
      envelope tree d terminal atom side p tau gamma (reassemble tree d fixed inputs later second) := by
  have current := earlier_terminal_readback tree d fixed inputs later terminal before
  unfold envelope originalRead
  simp only [current]

end
end Boltzmann.Molecule.Section14ThreeGaussianEnvelope
