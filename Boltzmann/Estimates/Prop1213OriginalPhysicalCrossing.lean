module

public import Boltzmann.Estimates.Prop1213ActualZeroFiber
public import Boltzmann.Molecule.Cutting.Remark105

/-!
# Original physical-layer crossing inputs from the genuine source class

Definition 3.20(1b) of the original ExactIsF representative already
contains the component and line crossing clauses. Read them on the
original raw physical atom components. Actual line paths and parent-layer
order derive the physical Remark 10.5 needed to count these components.
No claim that an O-deletion target is itself ExactIsF is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- The original source's actual Clause (1b) gives the raw atom-component
form of Proposition 10.4(7) used by Proposition 12.13. -/
theorem q1213_original_physical_component_crossing
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) :
    M.data.incidence.tr129Prop104SevenComponents M.data.layers := by
  intro layer a
  have clause := (member.2.2.2.2.1 layer).2
  obtain ⟨line, crossing, b, ⟨bLayer, same⟩, onLine⟩ := clause
    (M.data.incidence.atomBondComponent (M.data.layers.atomsAt layer) a)
  exact ⟨line, ⟨b, bLayer⟩, (M.data.layers.mem_linesCrossingAt layer line).mp crossing, onLine,
    (M.data.incidence.bondComponentMk_eq_iff _ a ⟨b, bLayer⟩).mp same.symm⟩

/-- The original source also supplies the full occurring-line alternative,
including crossing lines which need not have an atom in the layer. -/
theorem q1213_original_physical_line_crossing
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) :
    M.data.incidence.tr129Prop104SevenLines M.data.layers := by
  intro layer line occurs
  rcases (member.2.2.2.2.1 layer).1 line ((M.data.layers.mem_linesOccurringAt layer line).mpr occurs) with
    ⟨root, crossing, connected⟩ | crossing
  · exact Or.inr ⟨root, (M.data.layers.mem_linesCrossingAt layer root).mp crossing, connected⟩
  · exact Or.inl ((M.data.layers.mem_linesCrossingAt layer line).mp crossing)

/-- Original physical components inject into crossing lines using the
source Clause (1b) and physical line convexity derived from well-formedness. -/
theorem q1213_original_physical_component_count
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M) (layer : AtomLayer M.data.layers.bounds) :
    M.data.incidence.bondComponentNumber (M.data.layers.atomsAt layer) ≤
      (M.data.layers.linesCrossingAt layer).card := by
  exact M.data.incidence.b1213ComponentNumber_atomsAt_le
    (q1213_original_physical_component_crossing M member) layer
    (M.data.incidence.r105Remark105i_atomsAt M.wellFormed.linePathWellFormed M.wellFormed.parentLayersMonotone layer)

end Boltzmann.HardSphere
