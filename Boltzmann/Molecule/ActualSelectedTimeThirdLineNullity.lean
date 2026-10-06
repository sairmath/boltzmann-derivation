module

public import Boltzmann.Molecule.ActualSelectedTimeSpectatorNullity
public import Boltzmann.Molecule.Definition73SelectedLinePhaseCoordinates

/-!
# Actual selected-time third-line contacts are null in full original volume

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8, Remark 4.2
and Appendix A, printed pages 27--28, 35 and 186--188. The genuine
contact selector depends ONLY on the first two selected original line
phases. A third DISTINCT original line meeting either participant at that
time is a null condition in ordinary ALL-line phase volume.

The injective selection `![first, second, third]` is sent through the
existing exact selected-line chart. The selected Fin-3 phase coordinates
are regrouped into the literal active-pair/spectator carrier by genuine
volume-preserving measurable equivalences. The full complement of the
actual selected range is retained, with scalar-one product volume. The
bad set is proved to be the pullback of the selected null cylinder.
No null-slice conclusion is substituted for joint nullity.

A finite-family AE statement handles every distinct original line triple
and both active participants simultaneously. This is reference-volume
geometry, not an independence assertion for an actual history measure or
a uniform actual-trajectory regularity theorem. Neither contact-domain
membership nor a velocity sign for the third line is needed; off-domain
selector values have no physical interpretation. No Alexander field or
universal finite-collision separation claim is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

/- Literal standard product instances avoid nested Euclidean instance
search; both regroupings keep definitionally the ordinary product volume. -/
private instance rightThreePhaseMeasureSpace (d : ℕ) :
    MeasureSpace (PhasePoint d × (PhasePoint d × PhasePoint d)) :=
  Measure.prod.measureSpace (α := PhasePoint d) (β := PhasePoint d × PhasePoint d)

private theorem measurePreserving_threePhaseReader (d : ℕ) :
    MeasurePreserving (fun phases : Fin 3 → PhasePoint d =>
      ((phases 0, phases 1), phases 2)) volume volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have split := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => PhasePoint d) 0
  have pair := (MeasurePreserving.id (volume : Measure (PhasePoint d))).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d))
  have regroup : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (PhasePoint d × PhasePoint d) × PhasePoint d ≃ᵐ
          PhasePoint d × (PhasePoint d × PhasePoint d)).symm volume volume :=
    volume_preserving_prodAssoc.symm _
  exact regroup.comp (pair.comp split)

/-- Literal radius contact of the third original line with either active
line at the time genuinely selected from the first TWO original phases. -/
def definition73SelectedTimeThirdLineContactSet
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second third : M.Line) (chooseFirst : Bool) :
    Set (Definition73LinePhaseConfiguration d M) :=
  {phases |
    let time := definition73ActualCollisionContactTime epsilon
      (phases first, phases second)
    let active := if chooseFirst then phases first else phases second
    dist (Kinetic.freeTransport time (phases third)).1
      (Kinetic.freeTransport time active).1 = epsilon}

/-- Exact bridge to the existing three-phase set, using the LITERAL
original active-pair and third-line readers in the indicated order. -/
theorem definition73SelectedTimeThirdLineContactSet_eq_preimage
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second third : M.Line) (chooseFirst : Bool) :
    definition73SelectedTimeThirdLineContactSet (d := d)
        epsilon first second third chooseFirst =
      (fun phases : Definition73LinePhaseConfiguration d M =>
        ((phases first, phases second), phases third)) ⁻¹'
          definition73SelectedTimeSpectatorContactSet epsilon chooseFirst := rfl

/-- Joint measurability on the complete original tuple; the selected time
varies with the active coordinates, without a supplied fixed time. -/
theorem measurableSet_definition73SelectedTimeThirdLineContactSet
    {M : RawIncidence} {d : ℕ} (epsilon : ℝ)
    (first second third : M.Line) (chooseFirst : Bool) :
    MeasurableSet (definition73SelectedTimeThirdLineContactSet (d := d)
      epsilon first second third chooseFirst) := by
  rw [definition73SelectedTimeThirdLineContactSet_eq_preimage]
  exact (measurableSet_definition73SelectedTimeSpectatorContactSet
    epsilon chooseFirst).preimage
      (((measurable_pi_apply first).prodMk (measurable_pi_apply second)).prodMk
        (measurable_pi_apply third))

/-- For three pairwise distinct ORIGINAL lines and positive radius, the
actual selected-time contact set has zero full all-line volume. Every
complementary coordinate is retained through the genuine selected chart. -/
theorem definition73SelectedTimeThirdLineContactSet_volume_zero
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    (first second third : M.Line)
    (firstSecond : first ≠ second) (firstThird : first ≠ third)
    (secondThird : second ≠ third) (chooseFirst : Bool) :
    volume (definition73SelectedTimeThirdLineContactSet (d := d)
      epsilon first second third chooseFirst) = 0 := by
  let selected : Fin 3 → M.Line := ![first, second, third]
  have injective : Function.Injective selected := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [selected]
  let Complement := {line : M.Line // line ∉ Set.range selected}
  let selectedBad : Set (Fin 3 → PhasePoint d) :=
    (fun phases => ((phases 0, phases 1), phases 2)) ⁻¹'
      definition73SelectedTimeSpectatorContactSet epsilon chooseFirst
  have selectedNull : volume selectedBad = 0 :=
    (measurePreserving_threePhaseReader d).quasiMeasurePreserving.preimage_null
      (definition73SelectedTimeSpectatorContactSet_volume_zero (d := d) he chooseFirst)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite
      ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Complement → PhasePoint d)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have cylinderNull :
      ((volume : Measure (Fin 3 → PhasePoint d)).prod
        (volume : Measure (Complement → PhasePoint d)))
          (selectedBad ×ˢ (Set.univ : Set (Complement → PhasePoint d))) = 0 := by
    rw [Measure.prod_prod, selectedNull, zero_mul]
  let chart := definition73SelectedLinePhaseMeasurableEquiv (d := d) selected injective
  have exactCylinder : definition73SelectedTimeThirdLineContactSet (d := d)
      epsilon first second third chooseFirst =
        chart ⁻¹' (selectedBad ×ˢ (Set.univ : Set (Complement → PhasePoint d))) := by
    ext phases
    change (((phases first, phases second), phases third) ∈
      definition73SelectedTimeSpectatorContactSet epsilon chooseFirst) ↔
        ((chart phases).1 ∈ selectedBad ∧ (chart phases).2 ∈ Set.univ)
    exact ⟨fun member => ⟨member, Set.mem_univ _⟩, fun member => member.1⟩
  rw [exactCylinder]
  exact (measurePreserving_definition73SelectedLinePhaseMeasurableEquiv
    (d := d) selected injective).quasiMeasurePreserving.preimage_null cylinderNull

/-- A SINGLE full-volume AE set excludes every original distinct triple
and BOTH active participants. This finite-family conclusion concerns the
ordinary input tuple, not all actual prefixes or a chosen trajectory. -/
theorem ae_definition73SelectedTime_noThirdLineContact
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ phases : Definition73LinePhaseConfiguration d M ∂volume,
      ∀ (first second third : M.Line) (chooseFirst : Bool),
        first ≠ second → first ≠ third → second ≠ third →
          phases ∉ definition73SelectedTimeThirdLineContactSet
            epsilon first second third chooseFirst := by
  rw [Filter.eventually_all]
  intro first
  rw [Filter.eventually_all]
  intro second
  rw [Filter.eventually_all]
  intro third
  rw [Filter.eventually_all]
  intro chooseFirst
  by_cases distinct : first ≠ second ∧ first ≠ third ∧ second ≠ third
  · have avoided := measure_eq_zero_iff_ae_notMem.mp
      (definition73SelectedTimeThirdLineContactSet_volume_zero
        (d := d) he first second third distinct.1 distinct.2.1 distinct.2.2 chooseFirst)
    filter_upwards [avoided] with phases outside
    intro _ _ _
    exact outside
  · exact Filter.Eventually.of_forall
      (fun _ firstSecond firstThird secondThird =>
        (distinct ⟨firstSecond, firstThird, secondThird⟩).elim)

end

end Boltzmann.Molecule
