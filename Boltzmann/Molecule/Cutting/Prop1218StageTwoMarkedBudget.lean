module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvInsert
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOldMarkedComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOldMarksSurvival

/-!
# The marked-component estimate on the original region cycle

Old good classes and the remaining marked classes cover every original
marked component by a quotient map. The actual single-component suffix
keeps every old mark outside the good closure. Its final marked carrier
is exactly those old marks together with the surviving boundary atoms.
Each such new atom has proved final degree three, so the source port
injection bounds the loss caused by inserting it by two components.

This gives (13.11) on the original J/D data. The natural statement uses
addition, and the paper difference uses signed integer subtraction.
The existing restricted marked-carrier convention is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual old and final marked-component counts satisfy (13.11).
The surviving new marks and their degree bound are derived from the same
original suffix; neither a merge capacity nor a count bound is an input. -/
theorem p1218_cycleRemoteCharge_marked_budget
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    M.proposition1218OvComponentNumber S
        (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)) ≤
      M.proposition1218OvComponentNumber T
        (M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)) +
      (M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card +
      2 * M.proposition1218StageTwoCycleMu data := by
  have finalMarks := p1218_cycleRemoteCharge_final_markedSet hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have degree := p1218_cycleRemoteCharge_boundarySurvivor_degreeThree hpath hacyclic
    hreg htop hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  have tP := p1218_singleComponentsTrace_remaining_subset data.singlesTrace
  rw [data.prefixEnd] at tP
  have old := p1218_goodClosure_oldComponentNumber_le
    (S := S) (T := T) (L := U.lower ∩ S) (A := data.region)
    (tP.trans Finset.sdiff_subset)
  have merged := p1218_ovComponentNumber_union_degreeThree hpath hreg T
    (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) \
      M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) data.region)
    (M.proposition1218StageTwoCycleBoundarySurvivors data) degree
  rw [← finalMarks] at merged
  change _ ≤ _ + 2 * M.proposition1218StageTwoCycleMu data at merged
  omega

/-- The signed form of the actual marked-component estimate. No truncated
natural difference is cast to the integers. -/
theorem p1218_cycleRemoteCharge_marked_integer_bound
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2)
    (noSingle : M.proposition1218StageTwoNoSingleComponents S (U.lower ∩ S)
      (M.proposition1218StageTwoLargeCarrier U.state U.lower))
    (cutsH : ∀ sa ∈ steps,
      sa.2 ⊆ M.proposition1218StageTwoLargeCarrier U.state U.lower) :
    (M.proposition1218OvComponentNumber S
        (M.proposition1218StageTwoDegreeThree S (U.lower ∩ S)) : ℤ) -
      (M.proposition1218OvComponentNumber T
        (M.proposition1218StageTwoDegreeThree T (U.lower ∩ T)) : ℤ) ≤
      ((M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) data.region).card : ℤ) +
        2 * (M.proposition1218StageTwoCycleMu data : ℤ) := by
  have bound := p1218_cycleRemoteCharge_marked_budget hpath hacyclic hreg htop
    hbottom hnoTwo hbond forest hno data ready noSingle cutsH
  omega

end Boltzmann.Molecule.RawIncidence
