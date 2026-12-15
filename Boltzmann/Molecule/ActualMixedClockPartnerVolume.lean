module

public import Boltzmann.Molecule.ActualMixedGraphClockDomain
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Coefficient-one volume for actual mixed named clocks and partners

The independent named clock/partner product is carried to the actual
double-complement original-clock carrier and the EXACT outputName Euclidean
partner vector used by the existing Y factory. Only finite coordinate
permutations, finite currying and the existing Euclidean volume equivalence
are used. Empty selections and dimension zero require no extra hypothesis.

This is the coordinate-volume step for the SAME T and V preimages, not
normal marginalization, a sphere-mass factor, a source law, support proof,
kernel permutation or an interchange of an integral and a supremum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedClockPartnerVolume

open Classical MeasureTheory Set
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedTerminalMap
open ActualMixedGraphClockDomain ActualProjectedClockDomain
open scoped ENNReal BigOperators

noncomputable section

private theorem volume_preserving_uncurry (A I : Type*) [Fintype A] [Fintype I] :
    MeasurePreserving (fun f : A → I → ℝ => fun i : A × I => f i.1 i.2)
      volume volume := by
  have hm : Measurable (fun f : A → I → ℝ => fun i : A × I => f i.1 i.2) :=
    measurable_pi_iff.mpr (fun i =>
      (measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
  refine ⟨hm, ?_⟩
  change Measure.map _ (Measure.pi (fun _ : A =>
    Measure.pi (fun _ : I => (volume : Measure ℝ)))) =
      Measure.pi (fun _ : A × I => (volume : Measure ℝ))
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have preimage :
      (fun f : A → I → ℝ => fun i : A × I => f i.1 i.2) ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun a : A => Set.pi Set.univ (fun i : I => s (a, i))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h a i => h (a, i), fun h i => h i.1 i.2⟩
  rw [preimage, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun i : A × I => volume (s i))).symm

/-- The already proved finite Lebesgue coordinate uncurry map, exposed for
the actual co-spine partner-volume consumer. -/
theorem volume_preserving_finite_uncurry (A I : Type*) [Fintype A] [Fintype I] :
    MeasurePreserving (fun f : A → I → ℝ => fun i : A × I => f i.1 i.2)
      volume volume :=
  volume_preserving_uncurry A I

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

private theorem measurePreserving_clocks (selection : Selection tree) :
    MeasurePreserving (selectedClocks selection) volume volume := by
  let clockIndex : ↥(selectedTerminalComponents selection) ≃
      ↥((Finset.univ : Finset data.incidence.Atom) \
        (Finset.univ \ selectedOriginalAtoms selection)) :=
    (selectedAtomTerminalEquiv selection).symm.trans
      (Equiv.subtypeEquivRight (fun atom => by simp))
  have clocks := volume_measurePreserving_piCongrLeft
    (fun _ : ↥((Finset.univ : Finset data.incidence.Atom) \
      (Finset.univ \ selectedOriginalAtoms selection)) => ℝ) clockIndex
  refine clocks.congr (measurable_selectedClocks selection) ?_
  exact Filter.Eventually.of_forall (fun time => by
    funext atom
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft', clockIndex, selectedClocks]
    apply congrArg time
    apply congrArg (selectedAtomTerminalEquiv selection)
    apply Subtype.ext
    rfl)

private theorem measurePreserving_partners (selection : Selection tree) (d : ℕ)
    (outputName : Fin d × ↥(selectedTerminalComponents selection) ≃
      Fin (d * (selectedTerminalComponents selection).card)) :
    MeasurePreserving
      (fun velocity : ↥(selectedTerminalComponents selection) → Velocity d =>
        WithLp.toLp 2 (fun i => velocity (outputName.symm i).2 (outputName.symm i).1))
      volume volume := by
  let I := ↥(selectedTerminalComponents selection)
  let scalarName : I × Fin d ≃ Fin (d * (selectedTerminalComponents selection).card) :=
    (Equiv.prodComm I (Fin d)).trans outputName
  have scalarize : MeasurePreserving
      (fun velocity : I → Velocity d => fun terminal => WithLp.ofLp (velocity terminal))
      volume volume :=
    volume_preserving_pi (fun _ : I => PiLp.volume_preserving_ofLp (Fin d))
  have flatten := (volume_preserving_uncurry I (Fin d)).comp scalarize
  have permute := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (d * (selectedTerminalComponents selection).card) => ℝ) scalarName
  have assembled := (PiLp.volume_preserving_toLp
    (Fin (d * (selectedTerminalComponents selection).card))).comp (permute.comp flatten)
  convert! assembled using 1
  funext velocity
  apply congrArg (WithLp.toLp 2)
  funext i
  simp [Function.comp_def, scalarName, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft']
  rfl

/-- Exact product-volume transport to the SAME original projected-clock
carrier and the SAME canonical Euclidean outputName used by the Y factory.
The source is the existing named time/partner product, with normals fixed. -/
theorem measurePreserving_clockPartnerCoordinates (selection : Selection tree) (d : ℕ) :
    let selected := selectedTerminalComponents selection
    let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
      (Fintype.equivFin (Fin d × ↥selected)).trans
        (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
    MeasurePreserving
      (fun point : (↥selected → ℝ) × (↥selected → Velocity d) =>
        (selectedClocks selection point.1,
          WithLp.toLp 2 (fun i => point.2 (outputName.symm i).2 (outputName.symm i).1)))
      volume volume := by
  intro selected outputName
  exact (measurePreserving_clocks selection).prod
    (measurePreserving_partners selection d outputName)

/-- The exact named T-times-V domain has volume equal to the actual
projected-clock volume times Y's Euclidean volume, with coefficient one.
Y need only be measurable; neither factor is assumed finite or positive. -/
theorem volume_clockPartnerDomain (selection : Selection tree) (d : ℕ)
    (tau : PositiveLayerWidth)
    (Y : Set (EuclideanSpace ℝ (Fin (d * (selectedTerminalComponents selection).card))))
    (hY : MeasurableSet Y) :
    let selected := selectedTerminalComponents selection
    let outputName : Fin d × ↥selected ≃ Fin (d * selected.card) :=
      (Fintype.equivFin (Fin d × ↥selected)).trans
        (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
    (Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))).prod
        (Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d))))
      ({time | selectedClocks selection time ∈
          projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms selection)} ×ˢ
        {velocity | WithLp.toLp 2 (fun i => velocity (outputName.symm i).2
          (outputName.symm i).1) ∈ Y}) =
      volume (projectedDomain data.layers tau (Finset.univ \ selectedOriginalAtoms selection)) *
        volume Y := by
  intro selected outputName
  have measurableDomain := (measurableSet_projectedDomain data.layers tau
    (Finset.univ \ selectedOriginalAtoms selection)).prod hY
  have transport := (measurePreserving_clockPartnerCoordinates selection d).measure_preimage
    measurableDomain.nullMeasurableSet
  exact transport.trans (Measure.prod_prod _ _)

end

end Boltzmann.Molecule.ActualMixedClockPartnerVolume
