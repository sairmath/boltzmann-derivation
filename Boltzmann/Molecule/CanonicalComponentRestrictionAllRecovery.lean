module

public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation526RestrictionChoiceIndependence
public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Physical recovery from the canonical restriction to all components

The complete-component decomposition used in Proposition 5.16, printed
pp. 52--53, has a singleton assembly case: retaining every component must
recover the original molecule, including its physical labels.  This file
constructs that recovery on all five actual finite carriers, not merely
their cardinalities.  Atomic retention follows from the original bottom
valence; line and edge retention also include atom-free components.

Every primitive incidence, layer, endpoint and unordered initial-link
field is retained literally.  No exact-F, qualification, connectivity or
nonemptiness premise is added, and no general finite-fold decoder is
asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open ComponentRestrictionConstruction

noncomputable section

open Classical

/-- Every actual complete edge-incidence component contains an owner line,
including the isolated component of an empty particle line. -/
theorem RawIncidence.moleculeComponentOfLine_surjective
    (M : RawIncidence) (hpath : M.LinePathWellFormed) :
    Function.Surjective (M.moleculeComponentOfLine hpath.lineEnds) := by
  intro component
  refine Quotient.inductionOn component ?_
  intro edge
  refine ⟨M.lineOfEdge edge, ?_⟩
  exact (M.moleculeComponentOfEdge_eq_componentOfLine_of_owner
    hpath (M.lineOfEdge edge) edge rfl).symm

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

namespace LabeledMolecule

/-- Restricting to all actual complete components preserves the entire
molecule and every physical line label. -/
def canonicalComponentRestrictionAllPhysicalIso (source : LabeledMolecule) :
    PhysicalLabeledMoleculeIso source
      (canonicalComponentRestrictionLabeledMolecule source Finset.univ) :=
  (allComponentsIdentityRealization source.data source.wellFormed).physicalIsoOfCommonSource
    (canonicalComponentRestrictionRealization source.wellFormed Finset.univ)
    source.labels (fun _ => rfl)
    (fun line => componentRestrictionLabeledMolecule_labels_naming source
      Finset.univ (canonicalRestrictionWellFormed source.wellFormed Finset.univ) line)

/-- The canonical target line of the all-component recovery decodes to
the very same original line, not merely a line with the same root status. -/
theorem canonicalComponentRestrictionAllPhysicalIso_line_source
    (source : LabeledMolecule) (line : source.data.incidence.Line) :
    ((componentRestrictionLineNaming source.data source.wellFormed Finset.univ).symm
      ((canonicalComponentRestrictionAllPhysicalIso source).dataIso.incidenceIso.lineEquiv
        line)).1 = line := by
  apply source.labels.injective
  exact (canonicalComponentRestrictionAllPhysicalIso source).label_map line

end LabeledMolecule

end

end Boltzmann.Molecule
