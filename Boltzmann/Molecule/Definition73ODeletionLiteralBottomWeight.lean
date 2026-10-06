module

public import Boltzmann.Molecule.Definition73ODeletionInitialLinkFactor

/-!
# The literal equation-(7.8) bottom weight under actual O-deletion

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.10--3.11,
equation (3.9) and equations (7.5)--(7.8), printed pp. 26, 28--29,
32--33 and 64--65; Proposition 8.13, p. 72.

The genuine bottom-end and physical-configuration charts commute through
the actual line equivalence. Each literal start-layer value, including
its dependent bound cast, is unchanged. Thus every density evaluation
time and the printed MINUS spatial shift is retained. Together with the
constructed admissible initial-link factor this proves equality of the
WHOLE existing literal bottom weight for every original bottom tuple.

All original bottom ends, including empty ends, remain in the finite
product. The positive lowest-layer condition belongs to the existing
literal input; target positivity is derived from the unchanged bounds.
No fullness, epsilon positivity, density nonnegativity, link boundary
selection, observable-descent premise or physical realization is added.
This is a pointwise weight identity, not an unrestricted Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletion

open Classical MeasureTheory
open scoped BigOperators NNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The target's actual unique bottom end is the image of the original one. -/
theorem definition73BottomEndOf_lineEquiv
    (deletion : ODeletion source target) (line : source.incidence.Line) :
    deletion.targetWellFormed.lineEndWellFormed.bottomEndOf (deletion.lineEquiv line) =
      deletion.bottomEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.bottomEndOf line) := by
  have owner : target.incidence.lineOfEdge
      (deletion.bottomEndEquiv (deletion.sourceWellFormed.lineEndWellFormed.bottomEndOf line)).1 =
        deletion.lineEquiv line := by
    rw [deletion.bottomEndEquiv_edge, deletion.lineOfEdge_map,
      deletion.sourceWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
  rw [← owner, deletion.targetWellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge]

/-- Bottom-coordinate deletion and actual physical-label transport commute. -/
theorem definition73NormalizedConfiguration_bottomPhaseMeasurableEquiv
    (deletion : ODeletion source target)
    (labels : NormalizedLineLabeling source.incidence)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        deletion.targetWellFormed.lineEndWellFormed
        (deletion.definition73TransportNormalizedLineLabeling labels) d
        (deletion.definition73BottomPhaseMeasurableEquiv d bottom) =
      deletion.definition73PhysicalConfigurationMeasurableEquiv d
        (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          deletion.sourceWellFormed.lineEndWellFormed labels d bottom) := by
  funext particle
  obtain ⟨line, rfl⟩ := (deletion.definition73TransportNormalizedLineLabeling labels).surjective particle
  obtain ⟨original, rfl⟩ := deletion.lineEquiv.surjective line
  rw [definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply,
    deletion.definition73BottomEndOf_lineEquiv,
    deletion.definition73TransportNormalizedLineLabeling_apply,
    deletion.definition73PhysicalConfigurationMeasurableEquiv_apply,
    definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply]
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.incidence.BottomEnd => Boltzmann.PhasePoint d)
    deletion.bottomEndEquiv bottom
    (deletion.sourceWellFormed.lineEndWellFormed.bottomEndOf original)

/-- Every literal density evaluation time retains its original layer value;
the dependent bounds cast is accounted for rather than rounded or erased. -/
theorem definition73BottomEndStartTime_bottomEndEquiv
    (deletion : ODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (tau : PositiveLayerWidth) (edge : source.incidence.BottomEnd) :
    definition73BottomEndStartTime
        (by simpa only [← deletion.bounds_eq] using lowest) tau
        (deletion.bottomEndEquiv edge) =
      definition73BottomEndStartTime lowest tau edge := by
  unfold definition73BottomEndStartTime LayerData.startLayerOfBottomEnd
  rw [deletion.bottomEndEquiv_edge, deletion.lineOfEdge_map, deletion.startLayer_map]
  simp only [AtomLayer.val_cast]

/-- The entire literal equation-(7.8) bottom weight is unchanged under the
actual O-deletion, with the constructed exact initial-link factor. -/
theorem definition73LiteralEquation78BottomWeight_bottomPhaseMeasurableEquiv
    (deletion : ODeletion source target) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) deletion.sourceWellFormed labels epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    definition73LiteralEquation78BottomWeight
        (by simpa only [← deletion.bounds_eq] using lowest)
        (deletion.definition73TransportNormalizedLineLabeling labels) tau fA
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

end Boltzmann.Molecule.ODeletion
