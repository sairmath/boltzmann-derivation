module

public import Boltzmann.Molecule.Definition91ActualEmptyEndSource

/-!
# The actual single-empty-end source is its original ambient volume

Locked source: arXiv:2408.07818v3, Proposition9.1(4),
equations (7.6), (9.8)--(9.9), printed pages64--67 and75--77. For this
literal one-empty-edge, zero-atom shape ONLY, the actual regular associated
measure equals the original star-phase/real-time Lebesgue volume.
The true scheduled-source identity is combined with singleton phase volume,
empty time volume and the exact existing full-real chart. This is not an
ambient AE transport for a singular collision source, nor a general claim
about all molecules or arbitrary source distributions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyEndAmbientMeasure

open Classical MeasureTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The original regular source has no singular collision constraint in
the literal single-empty-end case. This equality permits actual ambient
AE bounds here without extending them to any one-atom source. -/
theorem fullRegularAssociatedMeasure_eq_ambient
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (edge : M.Edge) (only : ∀ other : M.Edge, other = edge)
    (empty : M.edgeForm edge = .emptyEnd) (zero : M.atomCount = 0)
    (epsilon : ℝ) :
    schedule.definition73FullRegularAssociatedMeasure
        (ActualEmptyEndSource.isFull edge only empty) hpath presentations epsilon =
      definition73RealAssociatedLebesgueVolume d M := by
  let full := ActualEmptyEndSource.isFull edge only empty
  let E := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  letI : Unique M.Edge := { default := edge, uniq := only }
  have atomCard : Fintype.card M.Atom = 0 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr schedule.atomAt, Nat.card_fin, zero]
  letI : IsEmpty M.Atom := Fintype.card_eq_zero_iff.mp atomCard
  have allBottom (other : M.Edge) : M.IsBottomEnd other := by
    apply M.isBottomEnd_of_emptyEnd
    rw [only other, empty]
  have phaseVolume :
      (volume : Measure (Definition73AllEdgePhaseConfiguration d M)) =
        (volume : Measure (PhasePoint d)).map
          (fun phase => fun _ : M.Edge => phase) := by
    have hp : MeasurePreserving (MeasurableEquiv.funUnique M.Edge (PhasePoint d))
        (volume : Measure (Definition73AllEdgePhaseConfiguration d M))
        (volume : Measure (PhasePoint d)) :=
      volume_preserving_piUnique (fun _ : M.Edge => PhasePoint d)
    exact (hp.symm (MeasurableEquiv.funUnique M.Edge (PhasePoint d))).map_eq.symm
  have timeVolume : definition73RealAtomTimeLebesgueVolume M =
      Measure.dirac (fun _ : M.Atom => (0 : ℝ)) :=
    Measure.volume_pi_eq_dirac (fun _ : M.Atom => (0 : ℝ))
  letI : SFinite (volume : Measure (Definition73AllEdgePhaseConfiguration d M)) := by
    rw [phaseVolume]
    infer_instance
  have productVolume :
      (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
        (definition73RealAtomTimeLebesgueVolume M) =
      (volume : Measure (PhasePoint d)).map
        (fun phase => definition73BottomSeed (fun _ : M.BottomEnd => phase)) := by
    have constantMeasurable : Measurable
        (fun phase : PhasePoint d => fun _ : M.Edge => phase) :=
      Measurable.of_eval fun _ => measurable_id
    have pairMeasurable : Measurable
        (fun phases : Definition73AllEdgePhaseConfiguration d M =>
          (phases, fun _ : M.Atom => (0 : ℝ))) := measurable_prodMk_right
    rw [timeVolume, Measure.prod_dirac, phaseVolume,
      Measure.map_map pairMeasurable constantMeasurable]
    congr 1
    funext phase
    apply Prod.ext
    · funext other
      simp only [Function.comp_apply, definition73BottomSeed, dite_eq_left (allBottom other)]
    · rfl
  apply MeasurableEquiv.map_measurableEquiv_injective E
  rw [schedule.definition73FullRegularAssociatedMeasure_map_allEdge
      full hpath presentations epsilon,
    ActualEmptyEndSource.scheduledJointMeasure_eq_map_seed
      schedule presentations edge only empty zero epsilon,
    (measurePreserving_definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) full).map_eq]
  exact productVolume.symm

end

end Boltzmann.Molecule.ActualEmptyEndAmbientMeasure
