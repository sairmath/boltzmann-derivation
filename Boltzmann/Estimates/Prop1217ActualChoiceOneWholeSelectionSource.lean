module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RestrictionChoiceIndependence
public import Boltzmann.Molecule.Definition73IncidenceIsoRegularJoint
public import Boltzmann.Molecule.Definition73IncidenceIsoEpsilonFactor
public import Boltzmann.Molecule.ActualNativeFreeSpine

/-!
# The complete free output of a whole selection

Selecting all atoms allocates every actual whole-cut component to the free
output. Empty edges obey the same literal allocation. The resulting actual
component restriction is isomorphic to that SAME intermediate whole-cut
data, retaining all carriers, layers and internal initial links.

This necessary chart identifies free-output and whole-cut regular sources
and their exact epsilon factors. It does not yet identify the intermediate
whole cut with the original pre-cut CURRENT data. That remaining raw-cut
isomorphism must be constructed separately for the final head source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualNativeFreeSpine

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private def allComponentsIdentityRealization
    (source : MoleculeData) (hsource : source.WellFormed) :
    ComponentRestrictionRealization source source Finset.univ := by
  classical
  refine
    { sourceWellFormed := hsource
      targetWellFormed := hsource
      atomEquiv := Equiv.subtypeUnivEquiv ?_
      edgeEquiv := Equiv.subtypeUnivEquiv ?_
      portEquiv := Equiv.subtypeUnivEquiv ?_
      lineEquiv := Equiv.subtypeUnivEquiv ?_
      linkEquiv := Equiv.subtypeUnivEquiv ?_
      atomKind_map := fun _ => rfl
      edgeForm_map := fun _ => rfl
      portEdge_map := fun _ => rfl
      portAtom_map := fun _ => rfl
      portSide_map := fun _ => rfl
      lineOfEdge_map := fun _ => rfl
      bounds_eq := rfl
      atomLayer_map := fun _ => rfl
      startLayer_map := fun _ => rfl
      finishLayer_map := fun _ => rfl
      bottomEndEquiv := Equiv.subtypeUnivEquiv ?_
      bottomEndEquiv_edge := fun _ => rfl
      topEndEquiv := Equiv.subtypeUnivEquiv ?_
      topEndEquiv_edge := fun _ => rfl
      bottomEndOf_map := fun _ => rfl
      topEndOf_map := fun _ => rfl
      linkEnds_map := fun link => ComponentRestrictionLink.linkEnds_map_val link |>.symm }
  · intro atom
    rw [source.mem_atomsInMoleculeComponents_iff]
    let pair := source.incidence.bottomPortPair hsource.atomsHaveTwoBottomPorts atom
    exact ⟨source.incidence.portEdge pair.first, .bottom, Finset.mem_univ _,
      RawIncidence.edgeAtAtomOnBottom_portEdge pair.first_mem⟩
  · intro edge
    simp [MoleculeData.EdgeInMoleculeComponents]
  · intro port
    simp [MoleculeData.PortInMoleculeComponents,
      MoleculeData.EdgeInMoleculeComponents]
  · intro line
    simp [MoleculeData.LineInMoleculeComponents]
  · intro link
    simp [MoleculeData.InitialLinkInternalToMoleculeComponents,
      MoleculeData.EdgeInMoleculeComponents]
  · intro endEdge
    simp [MoleculeData.EdgeInMoleculeComponents]
  · intro endEdge
    simp [MoleculeData.EdgeInMoleculeComponents]

private theorem whole_selection_components
    (data : MoleculeData) (wf : data.WellFormed) :
    generalCutOutputComponents data wf Finset.univ true = Finset.univ := by
  ext component
  obtain ⟨edge, same⟩ := Quotient.exists_rep component
  change (generalCutData data wf Finset.univ).incidence.moleculeComponentOfEdge edge = component at same
  rw [← same, generalCutOutput_component_mem_iff]
  have free : GeneralCutEdgeFree data wf Finset.univ edge := by
    intro port _incident
    exact Finset.mem_univ _
  simp only [free, decide_true, Finset.mem_univ]

private def wholeSelectionRealization
    (data : MoleculeData) (wf : data.WellFormed) :
    ComponentRestrictionRealization (generalCutData data wf Finset.univ)
      (generalCutOutputData data wf Finset.univ true) Finset.univ := by
  have realization := generalCutOutputRealization data wf Finset.univ true
  rw [whole_selection_components data wf] at realization
  exact realization

/-- The actual total free allocation has a data isomorphism to the SAME
intermediate whole cut. All original empty components and every actual
internal initial link are retained; no no-empty/no-links premise occurs. -/
def q1217ActualWholeSelectionOutputIso
    (data : MoleculeData) (wf : data.WellFormed) :
    MoleculeDataIso (generalCutOutputData data wf Finset.univ true)
      (generalCutData data wf Finset.univ) :=
  (wholeSelectionRealization data wf).dataIsoOfCommonSource
    (allComponentsIdentityRealization (generalCutData data wf Finset.univ)
      (generalCutData_wellFormed data wf Finset.univ))

/-- Exact canonical all-bottom regular source transport for that SAME
produced total restriction. This is the complete source, including all
empty phases and real atom clocks, without a source-law success input. -/
theorem q1217_actual_whole_selection_output_source_map
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    (actualSource (generalCutOutputData data wf Finset.univ true)
      (generalCutOutputData_wellFormed data wf Finset.univ true) d epsilon).map
        ((q1217ActualWholeSelectionOutputIso data wf).incidenceIso.definition73RealStateMeasurableEquiv d) =
      actualSource (generalCutData data wf Finset.univ)
        (generalCutData_wellFormed data wf Finset.univ) d epsilon := by
  exact (q1217ActualWholeSelectionOutputIso data wf).incidenceIso.definition73ScheduledRegularJointMeasure_map_realStateMeasurableEquiv_eq
      (generalCutOutputData_wellFormed data wf Finset.univ true).linePathWellFormed
      (canonicalSchedule (generalCutOutputData_wellFormed data wf Finset.univ true))
      (canonicalSchedule (generalCutData_wellFormed data wf Finset.univ))
      (canonicalFamily (generalCutOutputData_wellFormed data wf Finset.univ true))
      (canonicalFamily (generalCutData_wellFormed data wf Finset.univ)) epsilon

/-- The original E-star exponent is transported with the complete total
restriction. No empty spectator volume is dropped or normalized to one. -/
theorem q1217_actual_whole_selection_output_epsilon_factor
    (data : MoleculeData) (wf : data.WellFormed) (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d
        (generalCutOutputData data wf Finset.univ true).incidence epsilon =
      definition73AssociatedEpsilonFactor d (generalCutData data wf Finset.univ).incidence epsilon :=
  (q1217ActualWholeSelectionOutputIso data wf).incidenceIso.definition73AssociatedEpsilonFactor_eq d epsilon

end
end Boltzmann.HardSphere
