module

public import Boltzmann.Molecule.ActualTerminalPartnerSourceChart
public import Boltzmann.Molecule.ActualOProfilePolarPairing

/-!
# One actual retained spectator coordinate in the positive-profile pairing

The source here is the explicit finite Pi measure on the root tags retained
by the simultaneous residual chart. It is not the whole ROOT measure
restricted to a singular zero slice. Split its selected incoming coordinate
with scalar one, keeping the distinct copied-anchor spectator and a fixed
outer residual offset, and apply the proved position/time polar formula.

The SAME measurable joint test receives the full reconstructed spectator
tuple and the unchanged signed time. Every other original clock, fixed
parameter, remaining factor and event may stay coupled inside that test.
The positive radius, r^(d-1), profile(r-epsilon), printed-flux r/epsilon,
and original sphere measure are retained literally. The offset is an outer
source parameter, not a restriction to the zero-residual slice.

C2051 supplies the actual copied-anchor spectator and its distinction from
the incoming tag. This analytic consumer does not assume a physical source
law, angularized slice independence, integrability or a contact limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSpectatorProfilePairing

open Classical MeasureTheory Set
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalPartnerSourceChart
open scoped ENNReal InnerProductSpace

noncomputable section

attribute [local instance] Classical.propDecidable

variable {data : MoleculeData} {wf : data.WellFormed}

private def spectatorCoordinateChart (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (selected : {root : RootCoordinate tree // root ∉ Set.range outgoing}) :
    ({root : RootCoordinate tree // root ∉ Set.range outgoing} → PhasePoint d) ≃ᵐ
      PhasePoint d ×
        ({other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
          other ≠ selected} → PhasePoint d) := by
  let S := {root : RootCoordinate tree // root ∉ Set.range outgoing}
  letI : Unique {other : S // other = selected} :=
    { default := ⟨selected, rfl⟩
      uniq := fun other => Subtype.ext other.property }
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S => PhasePoint d)
    (fun other => other = selected)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piUnique
          (fun _ : {other : S // other = selected} => PhasePoint d))
        (MeasurableEquiv.refl ({other : S // other ≠ selected} → PhasePoint d)))

private theorem spectatorCoordinateChart_apply (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (selected : {root : RootCoordinate tree // root ∉ Set.range outgoing})
    (spectators : {root : RootCoordinate tree // root ∉ Set.range outgoing} → PhasePoint d) :
    spectatorCoordinateChart tree parts outgoing d selected spectators =
      (spectators selected, fun other => spectators other.val) := rfl

private theorem spectatorCoordinateChart_inverse (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (selected : {root : RootCoordinate tree // root ∉ Set.range outgoing})
    (phase : PhasePoint d)
    (rest : {other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
      other ≠ selected} → PhasePoint d) :
    (spectatorCoordinateChart tree parts outgoing d selected).symm (phase, rest) =
      Function.update
        (fun other => if h : other = selected then 0 else rest ⟨other, h⟩)
        selected phase := by
  apply (spectatorCoordinateChart tree parts outgoing d selected).injective
  rw [MeasurableEquiv.apply_symm_apply, spectatorCoordinateChart_apply]
  apply Prod.ext
  · simp only [Function.update_self]
  · funext other
    simp only [Function.update_of_ne other.property, dite_eq_right other.property]

private theorem measurePreserving_spectatorCoordinateChart (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (selected : {root : RootCoordinate tree // root ∉ Set.range outgoing}) :
    MeasurePreserving (spectatorCoordinateChart tree parts outgoing d selected)
      (Measure.pi fun _ : {root : RootCoordinate tree // root ∉ Set.range outgoing} =>
        (volume : Measure (PhasePoint d)))
      ((volume : Measure (PhasePoint d)).prod
        (Measure.pi fun _ :
          {other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
            other ≠ selected} => (volume : Measure (PhasePoint d)))) := by
  let S := {root : RootCoordinate tree // root ∉ Set.range outgoing}
  letI : Fintype {other : S // other = selected} :=
    Subtype.fintype (fun other => other = selected)
  letI : Fintype {other : S // other ≠ selected} :=
    Subtype.fintype (fun other => other ≠ selected)
  letI : Unique {other : S // other = selected} :=
    { default := ⟨selected, rfl⟩
      uniq := fun other => Subtype.ext other.property }
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (Measure.pi fun _ : {other : S // other = selected} =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (Measure.pi fun _ : {other : S // other ≠ selected} =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  exact ((measurePreserving_piUnique
      (fun _ : {other : S // other = selected} => (volume : Measure (PhasePoint d)))).prod
    (MeasurePreserving.id (Measure.pi fun _ : {other : S // other ≠ selected} =>
      (volume : Measure (PhasePoint d))))).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : S => (volume : Measure (PhasePoint d)))
      (fun other => other = selected))

private theorem lintegral_spectator_time_split (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (d : ℕ) (selected : {root : RootCoordinate tree // root ∉ Set.range outgoing})
    {Q : ({root : RootCoordinate tree // root ∉ Set.range outgoing} → PhasePoint d) × ℝ → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ spectators, (∫⁻ time : ℝ, Q (spectators, time))
      ∂Measure.pi (fun _ : {root : RootCoordinate tree // root ∉ Set.range outgoing} =>
        (volume : Measure (PhasePoint d)))) =
      ∫⁻ rest : {other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
          other ≠ selected} → PhasePoint d,
        (∫⁻ velocity : Velocity d, ∫⁻ position : Position d, ∫⁻ time : ℝ,
          Q ((spectatorCoordinateChart tree parts outgoing d selected).symm
            ((position, velocity), rest), time))
        ∂Measure.pi (fun _ :
          {other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
            other ≠ selected} => (volume : Measure (PhasePoint d))) := by
  let S := {root : RootCoordinate tree // root ∉ Set.range outgoing}
  letI : Fintype {other : S // other ≠ selected} :=
    Subtype.fintype (fun other => other ≠ selected)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (Measure.pi fun _ : {other : S // other ≠ selected} =>
      (volume : Measure (PhasePoint d))) := Measure.pi.sigmaFinite _
  let chart := spectatorCoordinateChart tree parts outgoing d selected
  have hSpectators : Measurable (fun spectators : S → PhasePoint d =>
      ∫⁻ time : ℝ, Q (spectators, time)) := hQ.lintegral_prod_right'
  have inverse := MeasurePreserving.symm chart
    (measurePreserving_spectatorCoordinateChart tree parts outgoing d selected)
  calc
    _ = ∫⁻ pair : PhasePoint d × ({other : S // other ≠ selected} → PhasePoint d),
        (∫⁻ time : ℝ, Q (chart.symm pair, time))
        ∂((volume : Measure (PhasePoint d)).prod
          (Measure.pi fun _ : {other : S // other ≠ selected} =>
            (volume : Measure (PhasePoint d)))) :=
      (inverse.lintegral_comp hSpectators).symm
    _ = ∫⁻ rest : {other : S // other ≠ selected} → PhasePoint d,
        (∫⁻ phase : PhasePoint d, ∫⁻ time : ℝ, Q (chart.symm (phase, rest), time))
        ∂Measure.pi (fun _ : {other : S // other ≠ selected} =>
          (volume : Measure (PhasePoint d))) :=
      lintegral_prod_symm _ (hSpectators.comp chart.symm.measurable).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro rest
      change (∫⁻ phase : PhasePoint d,
          (∫⁻ time : ℝ, Q (chart.symm (phase, rest), time))
          ∂((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))) = _
      exact lintegral_prod_symm _
        (hSpectators.comp (chart.symm.measurable.comp
          (measurable_id.prodMk measurable_const))).aemeasurable

/-- Positive-profile polar pairing on the actual retained-tag Pi source.
The anchor is a fixed outer residual offset plus a distinct spectator,
supplied geometrically by C2051; all other coordinates and the SAME signed
time return through an exact update.
Only positivity of dimension/epsilon and measurability are analytic inputs. -/
theorem lintegral_spectator_profile_polar (tree : CutTree data wf)
    (parts : Finset (TerminalComponent tree))
    (outgoing : {terminal : TerminalComponent tree // terminal ∈ parts} → RootCoordinate tree)
    (selected anchor : {root : RootCoordinate tree // root ∉ Set.range outgoing})
    (different : anchor ≠ selected)
    {d : ℕ} (offset : PhasePoint d) (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (profile : ℝ → ℝ≥0∞) (hprofile : Measurable profile)
    {Q : ({root : RootCoordinate tree // root ∉ Set.range outgoing} → PhasePoint d) × ℝ → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ spectators, (∫⁻ time : ℝ,
      profile (‖(offset + spectators anchor).1 - (spectators selected).1 +
        time • ((offset + spectators anchor).2 - (spectators selected).2)‖ - epsilon) *
        definition73IncomingFlux epsilon (time, (offset + spectators anchor, spectators selected)) *
        Q (spectators, time))
      ∂Measure.pi (fun _ : {root : RootCoordinate tree // root ∉ Set.range outgoing} =>
        (volume : Measure (PhasePoint d)))) =
      ∫⁻ rest : {other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
          other ≠ selected} → PhasePoint d,
        (∫⁻ velocity : Velocity d, ∫⁻ time : ℝ, ∫⁻ radius : Ioi (0 : ℝ),
          ENNReal.ofReal (radius.val ^ (d - 1)) *
            ∫⁻ omega : HardSphere.CollisionNormal d,
              profile (radius.val - epsilon) *
                (ENNReal.ofReal (radius.val / epsilon) *
                  ENNReal.ofReal (-min
                    (⟪(offset + rest ⟨anchor, different⟩).2 - velocity,
                      (omega : Velocity d)⟫_ℝ) 0)) *
                Q (Function.update
                  (fun other => if h : other = selected then 0 else rest ⟨other, h⟩)
                  selected
                  (((offset + rest ⟨anchor, different⟩).1 +
                    time • ((offset + rest ⟨anchor, different⟩).2 - velocity) -
                      radius.val • (omega : Velocity d), velocity)), time)
              ∂HardSphere.collisionSphereMeasure d
          ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)))
        ∂Measure.pi (fun _ :
          {other : {root : RootCoordinate tree // root ∉ Set.range outgoing} //
            other ≠ selected} => (volume : Measure (PhasePoint d))) := by
  let S := {root : RootCoordinate tree // root ∉ Set.range outgoing}
  let chart := spectatorCoordinateChart tree parts outgoing d selected
  let anchorIndex : {other : S // other ≠ selected} := ⟨anchor, different⟩
  let F : (S → PhasePoint d) × ℝ → ℝ≥0∞ := fun point =>
    profile (‖(offset + point.1 anchor).1 - (point.1 selected).1 +
      point.2 • ((offset + point.1 anchor).2 - (point.1 selected).2)‖ - epsilon) *
      definition73IncomingFlux epsilon
        (point.2, (offset + point.1 anchor, point.1 selected)) * Q point
  have ha : Measurable (fun point : (S → PhasePoint d) × ℝ => offset + point.1 anchor) :=
    measurable_const.add ((measurable_pi_apply anchor).comp measurable_fst)
  have hp : Measurable (fun point : (S → PhasePoint d) × ℝ => point.1 selected) :=
    (measurable_pi_apply selected).comp measurable_fst
  have hradial : Measurable (fun point : (S → PhasePoint d) × ℝ =>
      ‖(offset + point.1 anchor).1 - (point.1 selected).1 +
        point.2 • ((offset + point.1 anchor).2 - (point.1 selected).2)‖ - epsilon) :=
    ((ha.fst.sub hp.fst).add (measurable_snd.smul (ha.snd.sub hp.snd))).norm.sub measurable_const
  have hflux : Measurable (fun point : (S → PhasePoint d) × ℝ =>
      definition73IncomingFlux epsilon
        (point.2, (offset + point.1 anchor, point.1 selected))) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  have hF : Measurable F := ((hprofile.comp hradial).mul hflux).mul hQ
  change (∫⁻ spectators, (∫⁻ time : ℝ, F (spectators, time))
    ∂Measure.pi (fun _ : S => (volume : Measure (PhasePoint d)))) = _
  rw [lintegral_spectator_time_split tree parts outgoing d selected hF]
  apply lintegral_congr
  intro rest
  apply lintegral_congr
  intro velocity
  have selectedRead (phase : PhasePoint d) : chart.symm (phase, rest) selected = phase := by
    have read := chart.apply_symm_apply (phase, rest)
    change spectatorCoordinateChart tree parts outgoing d selected (chart.symm (phase, rest)) = _ at read
    rw [spectatorCoordinateChart_apply] at read
    exact congrArg Prod.fst read
  have anchorRead (phase : PhasePoint d) :
      chart.symm (phase, rest) anchor = rest anchorIndex := by
    have read := chart.apply_symm_apply (phase, rest)
    change spectatorCoordinateChart tree parts outgoing d selected (chart.symm (phase, rest)) = _ at read
    rw [spectatorCoordinateChart_apply] at read
    exact congrFun (congrArg Prod.snd read) anchorIndex
  calc
    _ = ∫⁻ position : Position d, ∫⁻ time : ℝ,
        profile (‖(offset + rest anchorIndex).1 - position +
          time • ((offset + rest anchorIndex).2 - velocity)‖ - epsilon) *
          definition73IncomingFlux epsilon
            (time, (offset + rest anchorIndex, (position, velocity))) *
          Q (chart.symm ((position, velocity), rest), time) := by
      apply lintegral_congr
      intro position
      apply lintegral_congr
      intro time
      dsimp only [F]
      rw [anchorRead, selectedRead]
    _ = _ := by
      have polar := ActualOProfilePolarPairing.lintegral_position_time_profile_polar
        hd he (offset + rest anchorIndex) velocity profile hprofile
        (Q := fun point : Position d × ℝ =>
          Q (chart.symm ((point.1, velocity), rest), point.2))
        (hQ.comp ((chart.symm.measurable.comp
          ((measurable_fst.prodMk measurable_const).prodMk measurable_const)).prodMk measurable_snd))
      simpa only [chart, anchorIndex, spectatorCoordinateChart_inverse] using polar

end

end Boltzmann.Molecule.ActualSpectatorProfilePairing
