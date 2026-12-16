module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop1217ActualUniformStrongPairPorts
public import Boltzmann.Estimates.Prop1217ActualClassifiedPairFamily
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData

/-!
# A bad actual profile forces a nonempty original leaf preimage

The native support is the literal image of the SAME original qualified leaf
support under its full chart, deletion state transport, and actual free-output
reader. A bad profile index supplies a genuinely nonempty native profile cell.
That cell lies in this image, so its member has an original leaf representative.
All original clocks stay in the original base; no reader surjectivity is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A true bad index on a profile of the actual leaf-support image produces
nonemptiness of the original restriction required by the finite-family budget.
The support image is defined here, rather than supplied as a success premise. -/
theorem actual_leaf_bad_profile_original_restriction_nonempty
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (A : Finset (word.target leaf.1).incidence.Atom) :
    let N := word.target leaf.1
    let F := generalCutOutputData N (word.trace leaf.1).target_wellFormed A true
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) originalD
    let freeD := p1218_actual_output_splittingData N
      (word.trace leaf.1).target_wellFormed A true nativeD
    let reader := q1217ActualOutputState N (word.trace leaf.1).target_wellFormed A true d
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let R : Set (Definition94Variables d F.incidence) :=
      (reader ∘ (word.trace leaf.1).stateTransport) '' originalBase
    ∀ (mol : F.incidence.CutMolecule) (gain : InitialGainSet F)
      (code : Fin (q1217ActualPrimitivePortCellSplitting F
        (generalCutOutputData_wellFormed N (word.trace leaf.1).target_wellFormed A true)
          mol d freeD.eps).numCases),
    let cell := q1217ActualPrimitivePortCell F
      (generalCutOutputData_wellFormed N (word.trace leaf.1).target_wellFormed A true)
        mol d freeD.eps R code
    let ctx : GoodnessContext d F.incidence := ⟨freeD.eps, cell, F.links, F.layers⟩
    (q1217FinalBadIndices F gain ctx mol).Nonempty →
      (originalBase ∩ (word.trace leaf.1).stateTransport ⁻¹' (reader ⁻¹' cell)).Nonempty := by
  intro N F nativeD freeD reader originalBase R mol gain code cell ctx badPresent
  obtain ⟨i, inBad⟩ := badPresent
  have flags := (Finset.mem_filter.mp
    (show i ∈ (Finset.univ.filter _) from inBad)).2
  have cellPresent := (q1217_actual_primitive_port_cell_geometry F
    (generalCutOutputData_wellFormed N (word.trace leaf.1).target_wellFormed A true)
      mol freeD.eps gain R code i flags.1 flags.2).1
  obtain ⟨nativeState, inCell⟩ := cellPresent
  have inImage : nativeState ∈ R := q1217_actual_primitive_port_cell_subset F
    (generalCutOutputData_wellFormed N (word.trace leaf.1).target_wellFormed A true)
      mol d freeD.eps R code inCell
  obtain ⟨originalState, inBase, readback⟩ := inImage
  refine ⟨originalState, inBase, ?_⟩
  change reader ((word.trace leaf.1).stateTransport originalState) ∈ cell
  change reader ((word.trace leaf.1).stateTransport originalState) = nativeState at readback
  exact readback.symm ▸ inCell

end
end Boltzmann.HardSphere.Proposition97Qualified
