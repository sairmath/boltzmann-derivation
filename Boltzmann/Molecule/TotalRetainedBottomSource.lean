module

public import Boltzmann.Molecule.ActualAllSelectedSource
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration

/-!
# Actual TOTAL free-output source at every retained bottom tuple

The existing actual all-selected edge/bottom decoder restricts to the
original fixed and complementary bottom subcarriers. Its complementary
phase reindexing has coefficient one. Expanding the independently defined
retained-bottom laws and applying the proved every-bottom TOTAL raw source
identity therefore transports the retained law at EACH supplied tuple.

The complete raw-state decoder is ActualAllSelectedState's existing map.
No new incidence isomorphism, source model or covariance framework is used.
Original fixed ends, empty ends, all C/O atoms and signed real clocks remain.
The two schedules and presentation families, dimension and real radius are
arbitrary. There are no fullness, all-C, smallness, no-empty, positivity,
alignment, source-equality, almost-everywhere or finite-mass premises.

This endpoint is the FREE source of the actual TOTAL two-child consumer;
the actual inherited-boundary square and empty FIXED integral are separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TotalRetainedBottomSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedFullSelection ActualAllSelectedState ActualAllSelectedSource
open RetainedFixedBottomDisintegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)

local notation "M" => data.incidence
local notation "A" => MoleculeData.incidence (generalCutOutputData data wf Finset.univ true)

attribute [local instance 2000] Fintype.ofFinite

private instance phaseVolume_sigmaFinite {d : ℕ} :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

/-- Fixed membership follows from the SAME actual TOTAL edge-form decoder. -/
theorem fixed_mem_map (edge : (A).Edge) :
    allSelectedFreeEdgeEquiv data wf edge ∈ (M).fixedEndEdges ↔
      edge ∈ (A).fixedEndEdges := by
  rw [(M).mem_fixedEndEdges, (A).mem_fixedEndEdges, allSelectedFreeEdgeEquiv_form]

/-- Restrict the actual all-selected bottom decoder to fixed bottom ends. -/
def fixedEdgeEquiv : FixedBottomEdge (A) ≃ FixedBottomEdge (M) :=
  (allSelectedFreeBottomEquiv data wf).subtypeEquiv
    (fun edge => (fixed_mem_map data wf edge.1).symm)

/-- Complementary bottom ends retain every original empty coordinate. -/
def complementEdgeEquiv : ComplementBottomEdge (A) ≃ ComplementBottomEdge (M) :=
  (allSelectedFreeBottomEquiv data wf).subtypeEquiv
    (fun edge => not_congr (fixed_mem_map data wf edge.1).symm)

/-- The supplied fixed-bottom tuple uses the actual literal reindexing. -/
def fixedPhaseEquiv (d : ℕ) : FixedBottomPhase d (A) ≃ᵐ FixedBottomPhase d (M) :=
  MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge (M) => PhasePoint d)
    (fixedEdgeEquiv data wf)

/-- Every fixed phase is read at its SAME original bottom-edge identity. -/
theorem fixedPhaseEquiv_apply (d : ℕ) (fixed : FixedBottomPhase d (A))
    (edge : FixedBottomEdge (A)) :
    fixedPhaseEquiv data wf d fixed (fixedEdgeEquiv data wf edge) = fixed edge :=
  MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : FixedBottomEdge (M) => PhasePoint d) (fixedEdgeEquiv data wf) fixed edge

/-- Exactly the integrated complementary phase variables are reindexed. -/
def complementPhaseEquiv (d : ℕ) :
    ComplementBottomPhase d (A) ≃ᵐ ComplementBottomPhase d (M) :=
  MeasurableEquiv.piCongrLeft (fun _ : ComplementBottomEdge (M) => PhasePoint d)
    (complementEdgeEquiv data wf)

/-- Coefficient-one transport of the actual complementary bottom volume. -/
theorem measurePreserving_complementPhaseEquiv (d : ℕ) :
    MeasurePreserving (complementPhaseEquiv data wf d)
      (volume : Measure (ComplementBottomPhase d (A)))
      (volume : Measure (ComplementBottomPhase d (M))) :=
  volume_measurePreserving_piCongrLeft (fun _ : ComplementBottomEdge (M) => PhasePoint d)
    (complementEdgeEquiv data wf)

/-- Actual TOTAL bottom transport commutes with its fixed/complement split. -/
theorem bottomSplit_transport (d : ℕ)
    (bottom : Definition73BottomEndPhaseConfiguration d (A)) :
    bottomSplit d (M) (allSelectedFreeBottomPhaseEquiv data wf d bottom) =
      (fixedPhaseEquiv data wf d (bottomSplit d (A) bottom).1,
        complementPhaseEquiv data wf d (bottomSplit d (A) bottom).2) := by
  apply Prod.ext
  · funext edge
    obtain ⟨old, rfl⟩ := (fixedEdgeEquiv data wf).surjective edge
    change (MeasurableEquiv.piCongrLeft (fun _ : (M).BottomEnd => PhasePoint d)
      (allSelectedFreeBottomEquiv data wf) bottom) (allSelectedFreeBottomEquiv data wf old.1) =
      (MeasurableEquiv.piCongrLeft (fun _ : FixedBottomEdge (M) => PhasePoint d)
        (fixedEdgeEquiv data wf) (fun edge => bottom edge.1)) (fixedEdgeEquiv data wf old)
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  · funext edge
    obtain ⟨old, rfl⟩ := (complementEdgeEquiv data wf).surjective edge
    change (MeasurableEquiv.piCongrLeft (fun _ : (M).BottomEnd => PhasePoint d)
      (allSelectedFreeBottomEquiv data wf) bottom) (allSelectedFreeBottomEquiv data wf old.1) =
      (MeasurableEquiv.piCongrLeft (fun _ : ComplementBottomEdge (M) => PhasePoint d)
        (complementEdgeEquiv data wf) (fun edge => bottom edge.1)) (complementEdgeEquiv data wf old)
    rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]

/-- Reconstruct the SAME complete supplied bottom tuple after reindexing. -/
theorem bottomSplit_symm_transport (d : ℕ)
    (fixed : FixedBottomPhase d (A)) (other : ComplementBottomPhase d (A)) :
    allSelectedFreeBottomPhaseEquiv data wf d ((bottomSplit d (A)).symm (fixed, other)) =
      (bottomSplit d (M)).symm
        (fixedPhaseEquiv data wf d fixed, complementPhaseEquiv data wf d other) := by
  apply (bottomSplit d (M)).injective
  rw [bottomSplit_transport, (bottomSplit d (A)).apply_symm_apply,
    (bottomSplit d (M)).apply_symm_apply]

/-- The independently defined actual TOTAL FREE retained-bottom source maps
to the original retained source at EVERY fixed tuple. Only complementary
phase volume is integrated; the supplied fixed tuple is never averaged. -/
theorem map_retainedFixedBottomKernel_total {d : ℕ}
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleM : (M).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pM : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixedA : FixedBottomPhase d (A)) :
    (retainedFixedBottomKernel scheduleA pA epsilon fixedA).map
        (allSelectedFreeStateEquiv data wf d) =
      retainedFixedBottomKernel scheduleM pM epsilon (fixedPhaseEquiv data wf d fixedA) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hQE : Measurable (fun state => Q (allSelectedFreeStateEquiv data wf d state)) :=
    hQ.comp (allSelectedFreeStateEquiv data wf d).measurable
  rw [lintegral_map hQ (allSelectedFreeStateEquiv data wf d).measurable,
    lintegral_retainedFixedBottomKernel scheduleA pA epsilon fixedA hQE,
    lintegral_retainedFixedBottomKernel scheduleM pM epsilon
      (fixedPhaseEquiv data wf d fixedA) hQ]
  calc
    _ = ∫⁻ other : ComplementBottomPhase d (A), ∫⁻ state, Q state
        ∂scheduleM.definition73RawBottomBoundaryKernel pM epsilon
          ((bottomSplit d (M)).symm
            (fixedPhaseEquiv data wf d fixedA, complementPhaseEquiv data wf d other)) := by
      apply lintegral_congr
      intro other
      rw [← lintegral_map hQ (allSelectedFreeStateEquiv data wf d).measurable,
        rawBottomKernel_map_allSelectedFreeState data wf scheduleA scheduleM pA pM epsilon,
        bottomSplit_symm_transport]
    _ = _ := (measurePreserving_complementPhaseEquiv data wf d).lintegral_comp
      (hQ.lintegral_kernel.comp ((bottomSplit d (M)).symm.measurable.comp
        (measurable_const.prodMk measurable_id)))

/-- The same TOTAL transport for arbitrary measurable complete original Q.
Its edge, clock and external dependencies are unchanged, with infinity allowed. -/
theorem lintegral_retainedFixedBottomKernel_total {d : ℕ}
    (scheduleA : (A).Definition73AtomLinearization)
    (scheduleM : (M).Definition73AtomLinearization)
    (pA : (A).Definition73AtomBranchPresentationFamily)
    (pM : (M).Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (fixedA : FixedBottomPhase d (A))
    {Q : Definition73AllEdgeRealAssociatedVariables d (M) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ state, Q (allSelectedFreeStateEquiv data wf d state)
        ∂retainedFixedBottomKernel scheduleA pA epsilon fixedA =
      ∫⁻ state, Q state ∂retainedFixedBottomKernel scheduleM pM epsilon
        (fixedPhaseEquiv data wf d fixedA) := by
  rw [← lintegral_map hQ (allSelectedFreeStateEquiv data wf d).measurable,
    map_retainedFixedBottomKernel_total data wf scheduleA scheduleM pA pM epsilon fixedA]

end

end Boltzmann.Molecule.TotalRetainedBottomSource
