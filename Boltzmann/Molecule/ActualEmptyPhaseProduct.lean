module

public import Boltzmann.Molecule.Definition73RawScheduleIndependence
public import Boltzmann.Molecule.Definition73ScheduledRegularJointMeasure
public import Boltzmann.Molecule.EdgeEquivOfPortKernel
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# An actual empty-edge phase factor of the regular scheduled source

An empty edge has no incident port. Changing its phase preserves every
literal regular-contact equation. The actual raw bottom fiber therefore
commutes with this change: its exact zero/Dirac alternatives, including
their masses, are supplied by the existing scheduled-source theorems.

The actual bottom Pi volume is then split at that one empty edge. The
remaining marginal is a literal finite Pi integral with reference value
zero only in this empty coordinate. It contains the unchanged raw kernel
and every other bottom phase, all atom clocks and the complete joint test.
No independence, normalization, source identification or contact support
certificate is passed by a caller. This is not a native-cut-word identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyPhaseProduct

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

attribute [local instance] Classical.propDecidable Fintype.ofFinite

private theorem measurable_emptyUpdate
    {M : RawIncidence} {d : ℕ} (edge : M.Edge) (phase : PhasePoint d) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (Function.update state.1 edge phase, state.2)) :=
  (measurable_update_left.comp measurable_fst).prodMk measurable_snd

private theorem bottomRestriction_update
    {M : RawIncidence} {d : ℕ} (edge : M.BottomEnd)
    (state : Definition73AllEdgeRealAssociatedVariables d M) (phase : PhasePoint d) :
    definition73BottomEndPhaseRestriction (Function.update state.1 edge.val phase) =
      Function.update (definition73BottomEndPhaseRestriction state.1) edge phase := by
  funext other
  by_cases same : other = edge
  · subst other
    simp only [definition73BottomEndPhaseRestriction, Function.update_self]
  · have different : other.val ≠ edge.val := fun equal => same (Subtype.ext equal)
    simp only [definition73BottomEndPhaseRestriction,
      Function.update_of_ne different, Function.update_of_ne same]

private theorem regularContact_emptyUpdate_iff
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (edge : M.Edge) (empty : M.edgeForm edge = .emptyEnd)
    (atom : M.Atom) (presentation : M.Definition73AtomBranchPresentation atom)
    (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d M)
    (phase : PhasePoint d) :
    (Function.update state.1 edge phase, state.2) ∈
        presentation.definition73RegularContactStateSet epsilon ↔
      state ∈ presentation.definition73RegularContactStateSet epsilon := by
  have different (port : M.Port) : M.portEdge port ≠ edge := by
    intro equal
    exact M.portEdge_ne_emptyEnd hpath port (equal.symm ▸ empty)
  have read (port : M.Port) :
      Function.update state.1 edge phase (M.portEdge port) = state.1 (M.portEdge port) :=
    Function.update_of_ne (different port) phase state.1
  simp only [definition73RegularContactStateSet, Set.mem_ofPred_eq,
    incomingPhasePair, outgoingPhasePair, read]

/-- Changing one genuine empty bottom phase pushes the actual raw fiber
forward by precisely the same all-edge phase update. The no-extension case
is proved to be zero; no mass-one or existence premise is introduced. -/
theorem rawBottomKernel_update_empty
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (edge : M.Edge) (empty : M.edgeForm edge = .emptyEnd)
    (bottom : Definition73BottomEndPhaseConfiguration d M) (phase : PhasePoint d) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon
        (Function.update bottom ⟨edge, M.isBottomEnd_of_emptyEnd empty⟩ phase) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (fun state => (Function.update state.1 edge phase, state.2)) := by
  let b : M.BottomEnd := ⟨edge, M.isBottomEnd_of_emptyEnd empty⟩
  by_cases existsState : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, boundary, regular⟩ := existsState
    have newBoundary :
        definition73BottomEndPhaseRestriction (Function.update state.1 edge phase) =
          Function.update bottom b phase := by
      rw [bottomRestriction_update b state phase, boundary]
    have newRegular (atom : M.Atom) :
        (Function.update state.1 edge phase, state.2) ∈
          (presentations atom).definition73RegularContactStateSet epsilon :=
      (regularContact_emptyUpdate_iff hpath edge empty atom (presentations atom)
        epsilon state phase).mpr (regular atom)
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
      hpath presentations epsilon bottom state boundary regular,
      schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon (Function.update bottom b phase)
        (Function.update state.1 edge phase, state.2) newBoundary newRegular,
      Measure.map_dirac' (measurable_emptyUpdate edge phase)]
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = Function.update bottom b phase ∧
          ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, boundary, regular⟩
      apply existsState
      refine ⟨(Function.update state.1 edge (bottom b), state.2), ?_, ?_⟩
      · rw [bottomRestriction_update b state (bottom b), boundary]
        exact (Function.update_idem (a := b) phase (bottom b) bottom).trans
          (Function.update_eq_self b bottom)
      · intro atom
        exact (regularContact_emptyUpdate_iff hpath edge empty atom (presentations atom)
          epsilon state (bottom b)).mpr (regular atom)
    rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
      hpath presentations epsilon bottom existsState,
      schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        hpath presentations epsilon (Function.update bottom b phase) absent,
      Measure.map_zero]

/-- The actual empty phase is an independent volume coordinate of the
complete scheduled source. `lmarginal` is exactly the finite Pi integral
over all other bottom ends; its reference empty phase is zero, not a
physical regularity or normalization condition. Arbitrary measurable
nonnegative full-state tests, including infinite values, are retained. -/
theorem lintegral_joint_eq_empty_product
    {M : RawIncidence} {d : ℕ} (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (edge : M.Edge) (empty : M.edgeForm edge = .emptyEnd)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    let b : M.BottomEnd := ⟨edge, M.isBottomEnd_of_emptyEnd empty⟩
    ∫⁻ state, Q state ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      ∫⁻ phase : PhasePoint d,
        lmarginal (fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
          ((@Finset.univ M.BottomEnd (Fintype.ofFinite M.BottomEnd)).erase b)
          (fun bottom => ∫⁻ state, Q (Function.update state.1 edge phase, state.2)
            ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom)
          (fun _ => 0) ∂volume := by
  letI : Fintype M.BottomEnd := Fintype.ofFinite M.BottomEnd
  intro b
  let μ := fun _ : M.BottomEnd => (volume : Measure (PhasePoint d))
  let F := fun bottom : Definition73BottomEndPhaseConfiguration d M =>
    ∫⁻ state, Q state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hF : Measurable F := hQ.lintegral_kernel
    (κ := schedule.definition73RawBottomBoundaryKernel presentations epsilon)
  rw [schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon hQ,
    MeasureTheory.volume_pi]
  change (∫⁻ bottom, F bottom ∂Measure.pi μ) = _
  rw [lintegral_eq_lmarginal_univ (μ := μ) (fun _ => 0),
    lmarginal_erase (μ := μ) F hF (Finset.mem_univ b) (fun _ => 0)]
  apply lintegral_congr
  intro phase
  unfold lmarginal
  dsimp only [μ]
  apply lintegral_congr
  intro other
  have rebuild :
      Function.updateFinset (Function.update (fun _ : M.BottomEnd => (0 : PhasePoint d)) b phase)
          (Finset.univ.erase b) other =
        Function.update (Function.updateFinset (fun _ : M.BottomEnd => (0 : PhasePoint d))
          (Finset.univ.erase b) other) b phase := by
    funext coordinate
    by_cases same : coordinate = b
    · subst coordinate
      simp [Function.updateFinset]
    · simp [Function.updateFinset, Function.update_of_ne same]
  change (∫⁻ state, Q state ∂schedule.definition73RawBottomBoundaryKernel
    presentations epsilon _) = _
  rw [rebuild, rawBottomKernel_update_empty hpath schedule presentations epsilon edge empty]
  exact lintegral_map hQ (measurable_emptyUpdate edge phase)

end

end Boltzmann.Molecule.ActualEmptyPhaseProduct
