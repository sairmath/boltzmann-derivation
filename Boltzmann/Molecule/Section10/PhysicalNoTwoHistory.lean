module

public import Boltzmann.Molecule.Section10.PhysicalNoTwoRegular
public import Boltzmann.Molecule.Definition73AssembledGeneralReductionRoundTrip

/-!
# Original regular histories exclude repeated segment intersections

This consumer applies Proposition 10.4(2) to the actual trajectory assembled
from existing Definition 7.3 all-edge coordinates. All piece maximality,
incidence and physical event fields come from the established construction;
its coordinate round trip transfers original regularity to the actual
reduction. The time-domain and injectivity hypotheses are exactly those of
that construction, not new physical assumptions. No nonzero-measure or
existence claim is inferred from an almost-everywhere statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.WellFormed

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Every original regular whole-domain history with the existing assembly's
time injectivity has the no-double-ov-segment property. The actual reduction
is constructed and its phase/time readers are proved equal to the input. -/
theorem noTwoOvSegments_of_definition73_regularHistory
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hd : 2 ≤ d)
    (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom : data.incidence.Atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (injective : Function.Injective state.2) :
    data.incidence.NoTwoOvSegments := by
  let reduction := hWF.definition73AssembledGeneralAssociatedReduction
    hd hlowest labels presentations tau hepsilon state regular domain injective
  apply reduction.noTwoOvSegments_of_regularContact presentations
  intro atom
  have phases := hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockEdgePhase
    hd hlowest labels presentations tau hepsilon state regular domain injective
  have times := hWF.definition73AssembledGeneralAssociatedReduction_absoluteClockAtomTimes
    hd hlowest labels presentations tau hepsilon state regular domain injective
  change (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) ∈ _
  rw [show reduction.absoluteClockEdgePhase = state.1 from phases,
    show reduction.absoluteClockAtomTimes = state.2 from times]
  exact regular atom

end

end Boltzmann.Molecule.MoleculeData.WellFormed
