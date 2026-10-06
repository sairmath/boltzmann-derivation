module

public import Boltzmann.Molecule.Definition812GeneralCutStarCarrier
public import Boltzmann.Molecule.Definition73LebesgueTimeCarrier

/-!
# Native phase volume for the actual general-cut incidence

The proved original-star/actual-target-star carrier equivalence reindexes
the genuine finite product of phase volumes. The same original signed
atom clocks are retained literally. Empty edges and arbitrary fixed ends
remain in their correct integrated/parameter carriers; no fullness or
positivity assumption is needed for the exact integer epsilon exponent.

This is ordinary coordinate volume, not a singular contact-measure or
whole-domain identity. New fixed phases, O factors, component outputs and
the full ordered associated operator still require their own exact bridges.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseVolume

open MeasureTheory GeneralCutLinePath GeneralCutStarData

noncomputable section

variable {M : RawIncidence}
variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- Exact original integrated phases on the actual relined general cut. -/
def generalCutStarPhaseMeasurableEquiv (d : ℕ) :
    Definition73StarPhaseConfiguration d M ≃ᵐ
      Definition73StarPhaseConfiguration d (generalCutIncidence hpath hacyclic selection) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge (generalCutIncidence hpath hacyclic selection) =>
      Boltzmann.PhasePoint d)
    (generalCutStarEdgeEquiv hpath hacyclic selection).symm

/-- Evaluation uses the exact original nearest-selected bond label, not
the old edge of an arbitrary newly incident port. -/
theorem generalCutStarPhaseMeasurableEquiv_apply (d : ℕ)
    (phase : Definition73StarPhaseConfiguration d M)
    (edge : Definition73StarEdge (generalCutIncidence hpath hacyclic selection)) :
    generalCutStarPhaseMeasurableEquiv hpath hacyclic selection d phase edge =
      phase (generalCutStarEdgeEquiv hpath hacyclic selection edge) := by
  have evaluate := MeasurableEquiv.piCongrLeft_apply_apply
    (generalCutStarEdgeEquiv hpath hacyclic selection).symm
    (β := fun _ => Boltzmann.PhasePoint d) phase
    (generalCutStarEdgeEquiv hpath hacyclic selection edge)
  simpa only [generalCutStarPhaseMeasurableEquiv, Equiv.symm_apply_apply] using evaluate

/-- The actual phase reindexing preserves native product Lebesgue volume. -/
theorem measurePreserving_generalCutStarPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (generalCutStarPhaseMeasurableEquiv hpath hacyclic selection d) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : Definition73StarEdge (generalCutIncidence hpath hacyclic selection) =>
      Boltzmann.PhasePoint d)
    (generalCutStarEdgeEquiv hpath hacyclic selection).symm

/-- Keep all SAME original real atom clocks, including negative values. -/
def generalCutRealAssociatedMeasurableEquiv (d : ℕ) :
    Definition73RealAssociatedVariables d M ≃ᵐ
      Definition73RealAssociatedVariables d (generalCutIncidence hpath hacyclic selection) :=
  MeasurableEquiv.prodCongr
    (generalCutStarPhaseMeasurableEquiv hpath hacyclic selection d)
    (MeasurableEquiv.refl (Definition73RealAtomTimes M))

/-- No time-coordinate clamping, translation or reordering occurs. -/
theorem generalCutRealAssociatedMeasurableEquiv_time (d : ℕ)
    (input : Definition73RealAssociatedVariables d M) :
    (generalCutRealAssociatedMeasurableEquiv hpath hacyclic selection d input).2 = input.2 := rfl

/-- Native full-real phase/time volume is transported with Jacobian one.
This does not identify singular contact factors or the strict time domain. -/
theorem measurePreserving_generalCutRealAssociatedMeasurableEquiv (d : ℕ) :
    MeasurePreserving (generalCutRealAssociatedMeasurableEquiv hpath hacyclic selection d)
      (definition73RealAssociatedLebesgueVolume d M)
      (definition73RealAssociatedLebesgueVolume d
        (generalCutIncidence hpath hacyclic selection)) := by
  exact (measurePreserving_generalCutStarPhaseMeasurableEquiv hpath hacyclic selection d).prod
    (MeasurePreserving.id (definition73RealAtomTimeLebesgueVolume M))

/-- The equal cardinality is a consequence of the proved exact carrier
equivalence, not a replacement for constructing that equivalence. -/
theorem generalCut_starEdges_card :
    (generalCutIncidence hpath hacyclic selection).starEdges.card = M.starEdges.card := by
  simpa only [fintypeCard_definition73StarEdge] using
    Fintype.card_congr (generalCutStarEdgeEquiv hpath hacyclic selection)

/-- The same atom and integrated-edge carriers give the SAME integer
epsilon exponent, without natural-number truncated subtraction. -/
theorem generalCut_associatedEpsilonExponent (d : ℕ) :
    definition73AssociatedEpsilonExponent d (generalCutIncidence hpath hacyclic selection) =
      definition73AssociatedEpsilonExponent d M := by
  unfold definition73AssociatedEpsilonExponent
  rw [generalCut_starEdges_card hpath hacyclic selection]
  rfl

/-- Exact epsilon normalization for every real epsilon, including zero. -/
theorem generalCut_associatedEpsilonFactor (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d
        (generalCutIncidence hpath hacyclic selection) epsilon =
      definition73AssociatedEpsilonFactor d M epsilon := by
  unfold definition73AssociatedEpsilonFactor
  rw [generalCut_associatedEpsilonExponent hpath hacyclic selection]

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutPhaseVolume
