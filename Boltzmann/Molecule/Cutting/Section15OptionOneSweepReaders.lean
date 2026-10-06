module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodActual

/-!
# Readers on the actual sweep remainder

Source: Definition 15.9 Option 1. The complete sweep remainder, including
its atomless edges, lines, and links, is retained with the literal composed
reader. This complements the already constructed actual output readers.
No reversal of the complete input or output molecule is used for DOWN.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

theorem section15_read_result_transport_remainder {M : RawIncidence}
    {S T : Finset M.Atom} (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).remainder = result.remainder := by
  subst T
  rfl

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open RawIncidence

theorem section15ActualSweep_remainder (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection) :
    (data.section15ActualSweep wf allC direction).remainder =
      (data.incidence.toyCutMainActions allC Finset.univ data wf
        data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)).remainder :=
  section15_read_result_transport_remainder (data.section15SweepActions_spec wf direction).2 _

def section15SweepReadRemainderFrom (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) : ToyCutReadOutput source d :=
  section15ReadPullback reader
    (data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
      data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)
      data.incidence d id).2

theorem section15SweepReadRemainderFrom_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.section15SweepReadRemainderFrom wf allC direction source d reader).1 =
      (data.section15ActualSweep wf allC direction).remainder := by
  rw [data.section15ActualSweep_remainder wf allC direction]
  exact congrArg Prod.snd (data.incidence.toyCutMainActionsReaders_forget allC Finset.univ
    data wf data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)
    data.incidence d id)

end
end Boltzmann.Molecule.MoleculeData
