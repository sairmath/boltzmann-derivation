module

public import Boltzmann.Molecule.Definition818ActualComponentCarrierPartition
public import Boltzmann.HardSphere.Proposition516Equation590LayeredConfiguration
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization
public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier

/-!
# Exact ordinary integration coordinates of actual complete components

Definition 8.16 and equation (8.7), locked paper printed page 74, require
all final connected components, including components with no atoms. The
proved literal star/atom partitions give actual component phase and real
clock coordinates. Their finite dependent products carry exactly the
original ordinary Lebesgue volume. Fixed parameters are not integrated;
no singular contact-measure factorization or independent boundary law is
inferred from this ordinary coordinate theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentCoordinates

open Classical MeasureTheory ActualComponentCarrierPartition

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- The component blocks use the original integrated edges, not newly
independent fixed ends. Atom-free components retain their phase block. -/
def phaseMeasurableEquiv (d : ℕ) :
    Definition73StarPhaseConfiguration d data.incidence ≃ᵐ
      (∀ component, Definition73StarPhaseConfiguration d (Part component)) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge data.incidence => Boltzmann.PhasePoint d)
    (starSigmaEquiv data wellFormed)).symm.trans
      (MeasurableEquiv.piCurry
        (fun component (_ : Definition73StarEdge (Part component)) => Boltzmann.PhasePoint d))

/-- Every actual atom keeps its literal signed original time. -/
def timeMeasurableEquiv :
    Definition73RealAtomTimes data.incidence ≃ᵐ
      (∀ component, Definition73RealAtomTimes (Part component)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : data.incidence.Atom => ℝ)
    (atomSigmaEquiv data wellFormed)).symm.trans
      (MeasurableEquiv.piCurry (fun component (_ : (Part component).Atom) => ℝ))

/-- Read exactly the original integrated edge, through the actual
canonical singleton-component decoder. -/
theorem phaseMeasurableEquiv_apply (d : ℕ)
    (phases : Definition73StarPhaseConfiguration d data.incidence)
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73StarEdge (Part component)) :
    phaseMeasurableEquiv data wellFormed d phases component edge =
      phases (starSigmaEquiv data wellFormed ⟨component, edge⟩) := rfl

/-- The component time is the same original time, with no layer shift,
sorting, clamping or representative replacement. -/
theorem timeMeasurableEquiv_apply
    (times : Definition73RealAtomTimes data.incidence)
    (component : data.incidence.MoleculeComponent) (atom : (Part component).Atom) :
    timeMeasurableEquiv data wellFormed times component atom =
      times (atomSigmaEquiv data wellFormed ⟨component, atom⟩) := rfl

/-- The actual component phase chart preserves the finite dependent
product of phase Lebesgue volumes, including empty factors. -/
theorem measurePreserving_phaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (phaseMeasurableEquiv data wellFormed d) := by
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : Definition73StarEdge data.incidence => Boltzmann.PhasePoint d)
    (starSigmaEquiv data wellFormed)
  have curry := measurePreserving_finitePiCurry
    (fun component (_ : Definition73StarEdge (Part component)) =>
      (volume : Measure (Boltzmann.PhasePoint d)))
  exact curry.comp (MeasurePreserving.symm _ reindex)

/-- The complete literal real-time volume is likewise unchanged. -/
theorem measurePreserving_timeMeasurableEquiv :
    MeasurePreserving (timeMeasurableEquiv data wellFormed) := by
  have reindex := volume_measurePreserving_piCongrLeft
    (fun _ : data.incidence.Atom => ℝ) (atomSigmaEquiv data wellFormed)
  have curry := measurePreserving_finitePiCurry
    (fun component (_ : (Part component).Atom) => (volume : Measure ℝ))
  exact curry.comp (MeasurePreserving.symm _ reindex)

/-- Exact original full-real variables in component phase/time blocks.
The original supplied fixed tuple is deliberately absent from this
integrated carrier and is not given a new volume. -/
def associatedMeasurableEquiv (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence ≃ᵐ
      ((∀ component, Definition73StarPhaseConfiguration d (Part component)) ×
       (∀ component, Definition73RealAtomTimes (Part component))) :=
  MeasurableEquiv.prodCongr (phaseMeasurableEquiv data wellFormed d)
    (timeMeasurableEquiv data wellFormed)

/-- The original integration volume in these exact component blocks.
This is ordinary volume, not a singular or physical integral identity. -/
theorem measurePreserving_associatedMeasurableEquiv (d : ℕ) :
    MeasurePreserving (associatedMeasurableEquiv data wellFormed d)
      (definition73RealAssociatedLebesgueVolume d data.incidence) volume :=
  (measurePreserving_phaseMeasurableEquiv data wellFormed d).prod
    (measurePreserving_timeMeasurableEquiv data wellFormed)

end

end Boltzmann.Molecule.ActualComponentCoordinates
