module

public import Boltzmann.Molecule.Cutting.Definition94
public import Boltzmann.Molecule.Definition73AllODeletionStateTransport
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.Definition73AssociatedDomainNormalization

/-!
The actual187 join needs only the already fixed126 physical envelope.
This exact defining declaration avoids importing its unrelated completed
none-branch producer and colliding local instances into the some branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

def q1217RegularPhysicalEnvelope (data : MoleculeData) (wf : data.WellFormed)
    (d : ℕ) (epsilon : ℝ) (width : PositiveLayerWidth) :
    Set (Definition94Variables d data.incidence) :=
  {state | (∀ atom, state ∈
      (wf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet epsilon) ∧
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers width}

end

end Boltzmann.HardSphere
