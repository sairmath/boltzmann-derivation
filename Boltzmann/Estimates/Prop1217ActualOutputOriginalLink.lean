module

public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData
public import Boltzmann.Molecule.ComponentRestrictionInitialLinkFactor

/-!
# Actual free or fixed internal links read their exact original identity

The actual whole general cut retains every raw original Link identity.
Its actual component restriction retains exactly internal links. Decode
such a native link through that restriction, keeping its same original
unordered endpoint pair and physical phase pair. No new link identity,
replacement coordinate, regularity or near-distance premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutData
open OvSegment.GeneralCutInheritedEnds OvSegment.GeneralCutPhaseReader

/-- The exact original raw Link identity of an internal native link. -/
noncomputable def q1217_actual_output_original_link
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) (link : (generalCutOutputData data wf selection side).incidence.Link) :
    data.incidence.Link := (generalCutOutputRealization data wf selection side).linkEquiv.symm link |>.val

/-- The actual internal link's decoded unordered pair consists precisely
of the retained copies of its SAME original link's bottom endpoints. -/
theorem q1217_actual_output_original_link_pair
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) (link : (generalCutOutputData data wf selection side).incidence.Link) :
    Sym2.map (fun ending => ((generalCutOutputRealization data wf selection side).bottomEndEquiv.symm ending).val)
        ((generalCutOutputData data wf selection side).links.linkEnds link) =
      Sym2.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic selection)
        (data.links.linkEnds (q1217_actual_output_original_link data wf selection side link)) := by
  let restriction := generalCutOutputRealization data wf selection side
  have mapped := restriction.linkEnds_map (restriction.linkEquiv.symm link)
  rw [restriction.linkEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (Sym2.map (fun ending => (restriction.bottomEndEquiv.symm ending).val)) mapped
  rw [Sym2.map_map] at decoded
  simp only [Function.comp_def, Equiv.symm_apply_apply] at decoded
  rw [ComponentRestrictionLink.linkEnds_map_val] at decoded
  exact decoded

private theorem bottom_edge_decoder
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) (ending : (generalCutOutputData data wf selection side).incidence.BottomEnd) :
    (generalCutOutputEdgeEquiv data wf selection side ending.val).val =
      ((generalCutOutputRealization data wf selection side).bottomEndEquiv.symm ending).val.val := by
  let restriction := generalCutOutputRealization data wf selection side
  have mapped := restriction.bottomEndEquiv_edge (restriction.bottomEndEquiv.symm ending)
  rw [restriction.bottomEndEquiv.apply_symm_apply] at mapped
  have decoded := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
  rw [restriction.edgeEquiv.symm_apply_apply] at decoded
  exact decoded

/-- Every retained original link has its exact original unordered phase
pair under the existing physical cut reader, including empty endpoints. -/
theorem q1217_actual_output_original_link_phase_pair
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (side : Bool) {d : ℕ} (source : Definition73AllEdgePhaseConfiguration d data.incidence)
    (link : (generalCutOutputData data wf selection side).incidence.Link) :
    Sym2.map (fun ending => p1218_actual_output_phase_reader data wf selection side d source ending.val)
        ((generalCutOutputData data wf selection side).links.linkEnds link) =
      Sym2.map (fun ending => source ending.val)
        (data.links.linkEnds (q1217_actual_output_original_link data wf selection side link)) := by
  let restriction := generalCutOutputRealization data wf selection side
  let wholePhase : Definition73AllEdgePhaseConfiguration d (generalCutData data wf selection).incidence :=
    generalCutPhaseReader wf.linePathWellFormed wf.parentAcyclic selection d source
  have native (ending : (generalCutOutputData data wf selection side).incidence.BottomEnd) :
      p1218_actual_output_phase_reader data wf selection side d source ending.val =
        wholePhase (restriction.bottomEndEquiv.symm ending).val.val := by
    exact congrArg wholePhase (bottom_edge_decoder data wf selection side ending)
  have original (ending : data.incidence.BottomEnd) :
      wholePhase (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic selection ending).val =
        source ending.val := by
    exact generalCutPhaseReader_named_untouched wf.linePathWellFormed wf.parentAcyclic selection d source _
  have pairs := congrArg (Sym2.map (fun ending => wholePhase ending.val))
    (q1217_actual_output_original_link_pair data wf selection side link)
  change Sym2.map (fun ending : (OvSegment.GeneralCutLinePath.generalCutIncidence
      wf.linePathWellFormed wf.parentAcyclic selection).BottomEnd => wholePhase ending.val)
      (Sym2.map (fun ending => (restriction.bottomEndEquiv.symm ending).val)
        ((generalCutOutputData data wf selection side).links.linkEnds link)) =
    Sym2.map (fun ending : (OvSegment.GeneralCutLinePath.generalCutIncidence
      wf.linePathWellFormed wf.parentAcyclic selection).BottomEnd => wholePhase ending.val)
      (Sym2.map (generalCutBottomEndEmbedding wf.linePathWellFormed wf.parentAcyclic selection)
        (data.links.linkEnds (q1217_actual_output_original_link data wf selection side link))) at pairs
  simp only [Sym2.map_map, Function.comp_def] at pairs
  simpa only [← native, original] using pairs

end Boltzmann.HardSphere
