module

public import Boltzmann.Molecule.Definition73FixedBottomResidualDirac
public import Boltzmann.Molecule.Definition73RawScheduleIndependence

/-!
# Independent residual-Dirac pullback and the actual raw boundary fiber

Locked source: arXiv:2408.07818v3, Definition 7.3, equations (7.3)--(7.4),
and the fixed-bottom construction in Proposition 7.5, printed pages 64--67.
The independently defined simultaneous residual-Dirac measure is compared
with the actual sequential regular bottom-boundary kernel at every supplied
tuple of all bottom phases, including empty ends.

The comparison uses the exact residual-fiber equivalence with the existing
complete regular-contact state condition. If a complete extension exists,
the independent Jacobian-normalized pullback and the actual kernel are both
its Dirac measure in their respective exact coordinates. If no extension
exists, both actual measures are zero. Neither existence nor unit mass is
assumed; no pointwise fact is extracted from an aggregate integral identity.

The inverse statement uses the original all-edge history chart, so every
shared edge and atom time is retained. All real diameters, natural dimensions
and empty atom cases remain. These are regular unwindowed measure identities,
not physical realization, grazing nullity, chronological or endpoint
replacement, arbitrary fixed-end integration, or Proposition 7.5 itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- The independent simultaneous strict residual-Dirac measure reconstructs
exactly the actual raw boundary fiber at every given bottom tuple. -/
theorem definition73FixedBottomResidualDiracMeasure_map_state_eq_rawBottomBoundary
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom).map
        (fun outputs ↦
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs)) =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom := by
  have hdecode : Measurable
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  by_cases hexists : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom : M.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, hbottom, hregular⟩ := hexists
    let outputs := (definition73AtomOutputHistoryMeasurableEquiv
      hpath presentations state).2
    have hstate : (definition73AtomOutputHistoryMeasurableEquiv
        hpath presentations).symm (bottom, outputs) = state := by
      have hchart : definition73AtomOutputHistoryMeasurableEquiv
          hpath presentations state = (bottom, outputs) := Prod.ext hbottom rfl
      rw [← hchart]
      exact (definition73AtomOutputHistoryMeasurableEquiv
        hpath presentations).symm_apply_apply state
    have hregularDecoded : ∀ atom : M.Atom,
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs) ∈
          (presentations atom).definition73RegularContactStateSet epsilon := by
      rw [hstate]
      exact hregular
    have hresidual :=
      (definition73FixedBottomPrintedResidual_eq_zero_radius_iff_regularContact
        hpath presentations epsilon bottom outputs).mpr hregularDecoded
    rw [definition73FixedBottomResidualDiracMeasure_eq_dirac_of_residual
      schedule hpath presentations epsilon bottom outputs hresidual.1 hresidual.2,
      Measure.map_dirac' hdecode,
      schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        hpath presentations epsilon bottom state hbottom hregular]
    exact congrArg Measure.dirac hstate
  · have habsent : ¬ ∃ outputs ∈ definition73FixedBottomPrintedStrictStratum
          hpath presentations bottom,
        definition73FixedBottomPrintedResidual hpath presentations epsilon bottom outputs =
          fun _ : M.Atom ↦ (0, epsilon) := by
      rintro ⟨outputs, hstrict, hresidual⟩
      have hregular :=
        (definition73FixedBottomPrintedResidual_eq_zero_radius_iff_regularContact
          hpath presentations epsilon bottom outputs).mp ⟨hstrict, hresidual⟩
      have hbottom := congrArg Prod.fst
        (definition73AtomOutputHistoryMeasurableEquiv_symm_coordinates
          hpath presentations (bottom, outputs))
      exact hexists ⟨(definition73AtomOutputHistoryMeasurableEquiv
        hpath presentations).symm (bottom, outputs), hbottom, hregular⟩
    rw [definition73FixedBottomResidualDiracMeasure_eq_zero_of_no_residual
      schedule hpath presentations epsilon bottom habsent,
      schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact
        hpath presentations epsilon bottom hexists]
    exact Measure.map_zero _

/-- Reading the original atom outputs and times from the actual raw fiber
recovers the independent residual-Dirac measure, with exactly the same mass. -/
theorem definition73RawBottomBoundaryKernel_map_outputs_eq_residualDiracMeasure
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (fun state ↦
          (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2) =
      definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom := by
  have hdecode : Measurable
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable.comp
      (measurable_const.prodMk measurable_id)
  have hread : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2) :=
    (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).measurable.snd
  rw [← schedule.definition73FixedBottomResidualDiracMeasure_map_state_eq_rawBottomBoundary
    hpath presentations epsilon bottom, Measure.map_map hread hdecode]
  have hcomp :
      (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations state).2) ∘
      (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
          (bottom, outputs)) = id := by
    funext outputs
    exact congrArg Prod.snd
      ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).apply_symm_apply
        (bottom, outputs))
  rw [hcomp, Measure.map_id]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
