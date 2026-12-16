module

public import Boltzmann.Molecule.Definition73MoleculeIsoInitialLinkFactor
public import Boltzmann.Molecule.Definition73ODeletionLiteralBottomWeight

/-!
# The complete original literal bottom weight under molecule isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.7 and 3.22,
printed pages 25--27 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
printed pages 64--67. These are explicit bridges for the existing carriers,
not a replacement definition or a termwise inference from total mass.
Actual physical labels, initial-link boundary choices, signed atom clocks,
whole strict D, original minus shifts and the E-star normalization remain.
The associated-integral conclusions are regular-only and integrate all
bottom ends. No unrestricted Delta, physical-prescription or full
Proposition 7.5 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeDataIso

open Classical MeasureTheory
open scoped BigOperators NNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- Original bottom coordinates and exact normalized physical names commute
under the existing complete molecule isomorphism. -/
theorem definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv
    (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
    (labels : NormalizedLineLabeling source.incidence)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        (iso.wellFormed hWF).lineEndWellFormed
        (iso.definition73TransportNormalizedLineLabeling labels) d
        (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom) =
      iso.definition73PhysicalConfigurationMeasurableEquiv d
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          hWF.lineEndWellFormed labels d bottom) := by
  funext particle
  obtain ⟨line, rfl⟩ := (iso.definition73TransportNormalizedLineLabeling labels).surjective particle
  obtain ⟨original, rfl⟩ := iso.incidenceIso.lineEquiv.surjective line
  rw [definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply,
    iso.incidenceIso.bottomEndOf_map hWF.lineEndWellFormed,
    iso.definition73TransportNormalizedLineLabeling_apply,
    iso.definition73PhysicalConfigurationMeasurableEquiv_apply,
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    iso.incidenceIso.bottomEndEquiv bottom (hWF.lineEndWellFormed.bottomEndOf original)

/-- The original bottom evaluation time uses the same real layer value;
no layer rounding, truncation or time reset occurs. -/
theorem definition73BottomEndStartTime_bottomEndEquiv
    (iso : MoleculeDataIso source target) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (edge : source.incidence.BottomEnd) :
    definition73BottomEndStartTime
        (by simpa only [← iso.bounds_eq] using lowest) tau
        (iso.incidenceIso.bottomEndEquiv edge) =
      definition73BottomEndStartTime lowest tau edge := by
  unfold definition73BottomEndStartTime
  rw [iso.bottomEndStartLayer_map]

/-- Equality of the WHOLE existing literal (7.8) bottom weight, with its
original minus shifts and the constructed transported initial-link factor. -/
theorem definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
    (iso : MoleculeDataIso source target) (hWF : source.WellFormed)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) hWF labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73LiteralEquation78BottomWeight
        (by simpa only [← iso.bounds_eq] using lowest)
        (iso.definition73TransportNormalizedLineLabeling labels) tau fA
        (iso.definition73TransportAdmissibleInitialLinkFactor hWF labels epsilon factor)
        (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom) =
      definition73LiteralEquation78BottomWeight lowest labels tau fA factor bottom := by
  unfold definition73LiteralEquation78BottomWeight
  rw [iso.definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv hWF,
    iso.definition73TransportAdmissibleInitialLinkFactor_value hWF]
  congr 1
  rw [← iso.incidenceIso.bottomEndEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  rw [iso.definition73BottomEndStartTime_bottomEndEquiv]
  have phase := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    iso.incidenceIso.bottomEndEquiv bottom edge
  change _ = _ at phase
  rw [show iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom
    (iso.incidenceIso.bottomEndEquiv edge) = bottom edge from phase]

end

end Boltzmann.Molecule.MoleculeDataIso
