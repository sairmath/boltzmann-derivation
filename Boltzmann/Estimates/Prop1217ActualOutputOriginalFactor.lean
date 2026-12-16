module

public import Boltzmann.Estimates.Prop1217ActualOutputOriginalLink

/-!
# The SAME original raw-link factor on an actual cut output

Evaluate the actual output's original inherited phase pair using its own
normalized line labels. Its separation is exactly that of the decoded
original raw Link identity in the original physical state, independently
of both labelings. The full printed factor relation and each explicitly
chosen original boundary convention are consequently unchanged. This
does not assert that cross-side links belong to either standalone output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

private noncomputable def phasePairDistance {d : ℕ} (pair : Sym2 (Boltzmann.PhasePoint d)) : ℝ :=
  Sym2.lift ⟨fun first second => dist (Boltzmann.position first) (Boltzmann.position second),
    fun _ _ => dist_comm _ _⟩ pair

private theorem normalized_distance_pair (data : MoleculeData) (wf : data.WellFormed)
    {d : ℕ} (labels : NormalizedLineLabeling data.incidence)
    (source : Definition73AllEdgePhaseConfiguration d data.incidence) (link : data.incidence.Link) :
    initialLinkDistance wf labels
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed labels source) link =
      phasePairDistance (Sym2.map (fun ending => source ending.val) (data.links.linkEnds link)) := by
  obtain ⟨⟨first, second⟩, ends⟩ := Sym2.mk_surjective (data.links.linkEnds link)
  change Sym2.mk first second = data.links.linkEnds link at ends
  rw [initialLinkDistance_eq_of_linkEnds_eq_mk wf labels _ link first second ends.symm,
    ← ends, Sym2.map_mk]
  simp only [definition73NormalizedBottomEndConfiguration_apply,
    wf.lineEndWellFormed.bottomEndOf_lineOfEdge]
  rfl

/-- Literal normalized distance equality for the actual retained raw
link, with arbitrary original physical state and independent labelings. -/
theorem q1217_actual_output_original_link_distance
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (sourceLabels : NormalizedLineLabeling data.incidence)
    (targetLabels : NormalizedLineLabeling (generalCutOutputData data wf selection side).incidence)
    (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (link : (generalCutOutputData data wf selection side).incidence.Link) :
    initialLinkDistance (generalCutOutputData_wellFormed data wf selection side) targetLabels
        (definition73NormalizedBottomEndConfiguration
          (generalCutOutputData_wellFormed data wf selection side).lineEndWellFormed targetLabels
          (p1218_actual_output_phase_reader data wf selection side d source)) link =
      initialLinkDistance wf sourceLabels
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels source)
        (q1217_actual_output_original_link data wf selection side link) := by
  rw [normalized_distance_pair, normalized_distance_pair, q1217_actual_output_original_link_phase_pair]

/-- Both branches of the printed factor relation, including equality,
are read at the same original link's exact separation. -/
theorem q1217_actual_output_original_factor_relation
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (sourceLabels : NormalizedLineLabeling data.incidence)
    (targetLabels : NormalizedLineLabeling (generalCutOutputData data wf selection side).incidence)
    (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (link : (generalCutOutputData data wf selection side).incidence.Link) (epsilon value : ℝ) :
    InitialLinkDistanceFactorRelation d epsilon
        (initialLinkDistance (generalCutOutputData_wellFormed data wf selection side) targetLabels
          (definition73NormalizedBottomEndConfiguration
            (generalCutOutputData_wellFormed data wf selection side).lineEndWellFormed targetLabels
            (p1218_actual_output_phase_reader data wf selection side d source)) link) value ↔
      InitialLinkDistanceFactorRelation d epsilon
        (initialLinkDistance wf sourceLabels
          (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels source)
          (q1217_actual_output_original_link data wf selection side link)) value := by
  rw [q1217_actual_output_original_link_distance]

/-- An internal cut-output link uses precisely its original raw link's
chosen boundary convention and therefore its exact original factor. -/
theorem q1217_actual_output_original_single_factor
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (sourceLabels : NormalizedLineLabeling data.incidence)
    (targetLabels : NormalizedLineLabeling (generalCutOutputData data wf selection side).incidence)
    (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (link : (generalCutOutputData data wf selection side).incidence.Link)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention) (epsilon : ℝ) :
    initialLinkSingleFactor (generalCutOutputData_wellFormed data wf selection side) targetLabels
        (boundary (q1217_actual_output_original_link data wf selection side link)) epsilon
        (definition73NormalizedBottomEndConfiguration
          (generalCutOutputData_wellFormed data wf selection side).lineEndWellFormed targetLabels
          (p1218_actual_output_phase_reader data wf selection side d source)) link =
      initialLinkSingleFactor wf sourceLabels
        (boundary (q1217_actual_output_original_link data wf selection side link)) epsilon
        (definition73NormalizedBottomEndConfiguration wf.lineEndWellFormed sourceLabels source)
        (q1217_actual_output_original_link data wf selection side link) := by
  unfold initialLinkSingleFactor
  rw [q1217_actual_output_original_link_distance]

end Boltzmann.HardSphere
