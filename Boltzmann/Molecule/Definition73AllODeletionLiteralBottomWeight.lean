module

public import Boltzmann.Molecule.Definition73AllODeletionInitialLinkFactor

/-!
# The complete literal equation-(7.8) weight after all-O normalization

Locked source: arXiv:2408.07818v3, Definitions 3.10--3.11 and 3.22,
printed pages 28--29 and 32--33; Definition 7.3, equations (7.5)--(7.8),
and Definition 8.10 with Proposition 8.13, printed pages 64--73.
The maps and terminal input are constructed from the ACTUAL complete
O-deletion sequence, not from per-step compatibility or integral hypotheses.
Original bottom ends, links, normalized particles, layer values, minus
shifts and the integer epsilon factor are retained. Target fullness and
regularity follow from source data; target choices are not aligned by fiat.
This remains the regular-only all-bottom theory, not unrestricted Delta,
arbitrary fixed-end operators, physical acceptance or full Proposition 8.13.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.AllODeletion

open Classical MeasureTheory
open scoped BigOperators NNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The target's actual unique bottom end is the image of the original one. -/
theorem definition73BottomEndOf_lineEquiv
    (deletion : AllODeletion source target) (line : source.incidence.Line) :
    deletion.target_wellFormed.lineEndWellFormed.bottomEndOf (deletion.lineEquiv line) =
      deletion.bottomEndEquiv (deletion.source_wellFormed.lineEndWellFormed.bottomEndOf line) := by
  have owner : target.incidence.lineOfEdge
      (deletion.bottomEndEquiv (deletion.source_wellFormed.lineEndWellFormed.bottomEndOf line)).1 =
        deletion.lineEquiv line := by
    rw [deletion.bottomEndEquiv_lineOfEdge,
      deletion.source_wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
  rw [← owner, deletion.target_wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]

/-- Bottom-coordinate deletion and actual physical-label transport commute. -/
theorem definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv
    (deletion : AllODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        deletion.target_wellFormed.lineEndWellFormed
        (deletion.transportNormalizedLineLabeling labels) d
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom) =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.source_wellFormed.lineEndWellFormed labels d bottom) := by
  funext particle
  obtain ⟨line, rfl⟩ := (deletion.transportNormalizedLineLabeling labels).surjective particle
  obtain ⟨original, rfl⟩ := deletion.lineEquiv.surjective line
  rw [definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply,
    deletion.definition73BottomEndOf_lineEquiv,
    deletion.transportNormalizedLineLabeling_apply,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply,
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    deletion.bottomEndEquiv bottom
    (deletion.source_wellFormed.lineEndWellFormed.bottomEndOf original)

/-- Every literal density evaluation time retains its original layer value;
the dependent bounds cast is accounted for rather than rounded or erased. -/
theorem definition73BottomEndStartTime_bottomEndEquiv
    (deletion : AllODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (edge : source.incidence.BottomEnd) :
    definition73BottomEndStartTime
        (by simpa only [← deletion.bounds_eq] using lowest) tau
        (deletion.bottomEndEquiv edge) =
      definition73BottomEndStartTime lowest tau edge := by
  unfold definition73BottomEndStartTime LayerData.startLayerOfBottomEnd
  rw [deletion.bottomEndEquiv_lineOfEdge, deletion.startLayer_val_lineEquiv]

/-- The entire literal equation-(7.8) bottom weight is unchanged under the
actual O-deletion, with the constructed exact initial-link factor. -/
theorem definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
    (deletion : AllODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.source_wellFormed labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73LiteralEquation78BottomWeight
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.transportNormalizedLineLabeling labels) tau fA
        (deletion.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom) =
      definition73LiteralEquation78BottomWeight lowest labels tau fA factor bottom := by
  unfold definition73LiteralEquation78BottomWeight
  rw [deletion.definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv,
    deletion.definition73TransportAdmissibleInitialLinkFactor_value]
  congr 1
  rw [← deletion.bottomEndEquiv.prod_comp]
  apply Finset.prod_congr rfl
  intro edge _
  rw [deletion.definition73BottomEndStartTime_bottomEndEquiv]
  have phase := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    deletion.bottomEndEquiv bottom edge
  change _ = _ at phase
  rw [show deletion.definition73BottomPhaseMeasurableEquiv d bottom
    (deletion.bottomEndEquiv edge) = bottom edge from phase]

end

end Boltzmann.Molecule.AllODeletion
