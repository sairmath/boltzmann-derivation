module

public import Boltzmann.Molecule.Definition73LiteralResidualCompactTest
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A compact-bottom bound for the actual inverse-coordinate tests

Locked source: arXiv:2408.07818v3, the COMPLETE Definition 7.3,
Remark 7.4, Proposition 7.5 proof and Remarks 7.6--7.7, printed
pages 64--67. The literal simultaneous residual, its strict incoming
stratum, its actual inverse and the printed flux are unchanged.

A continuous compactly supported test in the ORIGINAL joint bottom/output
coordinates gives a single bound for all bottom configurations and all
residual coordinates. On the actual strict stratum, the real
inverse-radial-Jacobian-times-printed-flux density is the product of actual
radius/epsilon factors. That radius product is globally continuous in the
joint coordinates, so its product with the test is compactly supported and
bounded. The inverse-coordinate test vanishes outside the residual image;
it also vanishes whenever the bottom lies outside the exact projection of
the original test's topological support.

The resulting constant times this compact-bottom indicator is integrable
for the original bottom product volume. Empty atom and bottom carriers and
arbitrary dimension are retained. No joint inverse measurability, global
continuity of the inverse-coordinate test, profile, dominated-limit result,
or physical-indicator identity is asserted. The printed and radial fluxes
are not identified away from contact.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Every actual inverse-coordinate section of a continuous compact joint
test has one common integrable compact-bottom bound. The indicator uses the
literal bottom projection of the ORIGINAL joint topological support. -/
theorem exists_integrable_compactBottomBound_definition73LiteralResidualCompactTest
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (Q : (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) → ℝ)
    (hQ : Continuous Q) (hcompact : HasCompactSupport Q) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      (∀ (bottom : Definition73BottomEndPhaseConfiguration d M)
          (residual : M.Atom → Definition73LocalPhaseTimeOutput d),
        ‖definition73FixedBottomLiteralResidualCompactTest
          schedule hpath presentations epsilon bottom
          (fun outputs => Q (bottom, outputs)) residual‖ ≤
            (Prod.fst '' tsupport Q).indicator (fun _ => bound) bottom) ∧
      Integrable ((Prod.fst '' tsupport Q).indicator (fun _ => bound))
        (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (volume : Measure (PhasePoint d)) := by infer_instance
  letI : IsFiniteMeasureOnCompacts
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M)) := by
    change IsFiniteMeasureOnCompacts
      (Measure.pi fun _ : M.BottomEnd => (volume : Measure (PhasePoint d)))
    infer_instance
  let radiusProduct := fun history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d) =>
    ∏ atom : M.Atom,
      let incoming := (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1
      ‖incoming.1.1 - incoming.2.1 +
        (history.2 atom).2 • (incoming.1.2 - incoming.2.2)‖ / epsilon
  have radiusContinuous : Continuous radiusProduct := by
    apply continuous_finsetProd
    intro atom _
    have incomingContinuous := continuous_definition73HistoryIncoming
      (d := d) hpath presentations atom
    have timeContinuous : Continuous
        (fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) => (history.2 atom).2) :=
      ((continuous_apply atom).comp continuous_snd).snd
    exact ((incomingContinuous.fst.fst.sub incomingContinuous.snd.fst).add
      (timeContinuous.smul
        (incomingContinuous.fst.snd.sub incomingContinuous.snd.snd))).norm.div_const epsilon
  let weighted := fun history => radiusProduct history * Q history
  have weightedContinuous : Continuous weighted := radiusContinuous.mul hQ
  have weightedCompact : HasCompactSupport weighted := hcompact.mul_left
  obtain ⟨bound, bounded⟩ := weightedCompact.exists_bound_of_continuous weightedContinuous
  have compactBottom : IsCompact (Prod.fst '' tsupport Q) :=
    hcompact.isCompact.image continuous_fst
  refine ⟨max bound 0, le_max_right bound 0, ?_, ?_⟩
  · intro bottom residual
    let coordinates := definition73FixedBottomLiteralPrintedResidualOpenPartialHomeomorph
      schedule hpath presentations epsilon bottom
    have sameTest : definition73FixedBottomLiteralResidualCompactTest
        schedule hpath presentations epsilon bottom (fun outputs => Q (bottom, outputs)) =
        fun r => if r ∈ coordinates.target then weighted (bottom, coordinates.symm r) else 0 := by
      funext r
      change (if r ∈ coordinates.target then
          ((definition73FixedBottomRadialJacobianProduct
              hpath presentations bottom (coordinates.symm r))⁻¹ *
            definition73FixedBottomPrintedFluxProduct
              hpath presentations epsilon bottom (coordinates.symm r)).toReal *
            Q (bottom, coordinates.symm r) else 0) = _
      by_cases member : r ∈ coordinates.target
      · simp only [ite_eq_left member]
        rw [definition73FixedBottomFluxRatio_toReal_eq_prod_radius
          hpath presentations hepsilon bottom (coordinates.symm r)
          (coordinates.map_target member)]
      · simp only [ite_eq_right member]
    rw [sameTest]
    by_cases bottomMember : bottom ∈ Prod.fst '' tsupport Q
    · rw [Set.indicator_of_mem bottomMember]
      by_cases member : residual ∈ coordinates.target
      · simpa only [ite_eq_left member] using
          (bounded (bottom, coordinates.symm residual)).trans (le_max_left bound 0)
      · simpa only [ite_eq_right member, norm_zero] using le_max_right bound 0
    · rw [Set.indicator_of_notMem bottomMember]
      have sectionZero : ∀ outputs : M.Atom → Definition73LocalPhaseTimeOutput d,
          Q (bottom, outputs) = 0 := by
        intro outputs
        by_contra nonzero
        exact bottomMember ⟨(bottom, outputs), subset_tsupport Q nonzero, rfl⟩
      by_cases member : residual ∈ coordinates.target
      · simp only [ite_eq_left member, weighted, sectionZero, mul_zero, norm_zero, le_refl]
      · simp only [ite_eq_right member, norm_zero, le_refl]
  · apply (integrable_indicator_iff compactBottom.measurableSet).2
    exact integrableOn_const compactBottom.measure_lt_top.ne

end

end Boltzmann.Molecule
