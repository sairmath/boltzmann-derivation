module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoEndpointSigma
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoCycleCensus

/-!
# The exact two-and-internal-pair budget of the original region prefix

The actual selection contains exactly two atoms of whole-state degree
three. Its other atoms have degree four, by the source no-bottom and
no-two conditions. The connected endpoint formula therefore gives a
sigmaTwo increase of exactly two when this original region is removed.

The restored census reads this same endpoint difference on the existing
prefix J and its original recorded actions. Thus its number of Two pieces
inside A plus its number of 33A pieces wholly inside A is exactly one.
No Run, selection, contact assignment, or single-component suffix is
constructed or replaced. Remote contact capacities are not asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The actual selection and entry no-two condition determine all degrees
in the original region, including its exact two old marked atoms. -/
theorem p1218_cycleRemoteCharge_region_degrees
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    {U : M.proposition1217UD} {S T : Finset M.Atom}
    {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    (∀ a ∈ data.region, M.degreeIn S a = 3 ∨ M.degreeIn S a = 4) ∧
      (data.region.filter fun a => M.degreeIn S a = 3).card = 2 := by
  classical
  have regionLower : data.region ⊆ U.lower ∩ S :=
    data.selection.region.subsetLarge.trans (p1218_componentHull_subset S (U.lower ∩ S) _)
  have regionState : data.region ⊆ S := regionLower.trans Finset.inter_subset_right
  have noBottom : M.NoCBottomFixedEndIn S (U.lower ∩ S) :=
    p1218_nextAnchor_noBottom htop hbottom
      (p1218_nextAnchor_of_initialSelection data.selection)
  constructor
  · intro a member
    have lower := M.opt1_two_le_degreeIn hpath hacyclic hreg htop hbottom
      (regionState member) (regionLower member) noBottom
    have notTwo := ready a (regionLower member)
    have upper := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
    omega
  · have same : (data.region.filter fun a => M.degreeIn S a = 3) =
        data.region ∩ M.proposition1218StageTwoDegreeThree S (U.lower ∩ S) := by
      ext a
      constructor
      · intro member
        obtain ⟨inside, three⟩ := Finset.mem_filter.mp member
        exact Finset.mem_inter.mpr ⟨inside,
          (p1218_mem_stageTwoDegreeThree S (U.lower ∩ S) a).mpr
            ⟨regionLower inside, three⟩⟩
      · intro member
        obtain ⟨inside, mark⟩ := Finset.mem_inter.mp member
        exact Finset.mem_filter.mpr ⟨inside,
          ((p1218_mem_stageTwoDegreeThree S (U.lower ∩ S) a).mp mark).2⟩
    rw [same]
    exact data.selection.region.twoMarks

/-- Source degrees and connected geometry give the exact signed endpoint
difference. The state remains the cycle-entry whole state throughout. -/
theorem p1218_cycleRemoteCharge_endpoint_sigmaTwo
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    M.sigmaTwo (S \ data.region) - M.sigmaTwo S = 2 := by
  classical
  obtain ⟨degree, two⟩ := p1218_cycleRemoteCharge_region_degrees
    hpath hacyclic hreg htop hbottom data ready
  have pointwise (a : M.Atom) (member : a ∈ data.region) :
      (M.degreeIn S a : ℤ) + (if M.degreeIn S a = 3 then 1 else 0) = 4 := by
    rcases degree a member with three | four
    · simp [three]
    · simp [four]
  have degrees : (∑ a ∈ data.region, (M.degreeIn S a : ℤ)) +
      ((data.region.filter fun a => M.degreeIn S a = 3).card : ℤ) =
        4 * (data.region.card : ℤ) := by
    calc
      _ = ∑ a ∈ data.region, ((M.degreeIn S a : ℤ) +
          (if M.degreeIn S a = 3 then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole]
      _ = ∑ _a ∈ data.region, (4 : ℤ) := Finset.sum_congr rfl pointwise
      _ = _ := by simp [mul_comm]
  rw [two] at degrees
  let W := U.restrictTo S data.subset
  have currentForest : M.IsForestIn hbond W.lower :=
    M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
  have currentNoReverse := p1218_noReverse_restrictTo data.subset hno
  have regionLower : data.region ⊆ W.lower := data.selection.region.subsetLarge.trans
    (p1218_componentHull_subset W.state W.lower _)
  have nonempty : data.region.Nonempty := by
    have positive : 0 < (data.region.filter fun a => M.degreeIn S a = 3).card := by
      omega
    obtain ⟨a, member⟩ := Finset.card_pos.mp positive
    exact ⟨a, (Finset.mem_filter.mp member).1⟩
  have connected : ∀ x y : M.AtomIn data.region,
      M.proposition1218SameOvComponentWithin W.state data.region x y :=
    fun x y => p1218_postCutSameComponent_ovConnected hpath
      (data.selection.region.connected x y)
  have endpoint := p1218_connected_endpoint_sigmaTwo hpath hacyclic hreg hnoTwo hbond
    currentForest currentNoReverse regionLower nonempty connected
  change M.sigmaTwo (S \ data.region) - M.sigmaTwo S =
    8 * (data.region.card : ℤ) - 2 * (∑ a ∈ data.region, (M.degreeIn S a : ℤ)) - 2
    at endpoint
  omega

/-- The same original J has exactly one Two piece inside A or one internal
33A piece in total. Its restored census is constructed from source data. -/
theorem p1218_cycleRemoteCharge_twoPair_budget
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T)
    (ready : ∀ a ∈ U.lower ∩ S, M.degreeIn S a ≠ 2) :
    M.proposition1218StageTwoRegionTwoCount data.region data.preSingle +
      M.proposition1218StageTwoInternalPairCount data.region data.preSingle = 1 := by
  have census := p1218_cycleRemoteCharge_census hpath hacyclic hreg hnoTwo hbond
    forest hno data ready
  have difference := p1218_cycleCensus_difference census
  have endpoint := p1218_cycleRemoteCharge_endpoint_sigmaTwo
    hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno data ready
  omega

/-- An actual cycle supplies its own entry no-two condition. The existing
contact data and prefix J are retained without constructing another run. -/
theorem p1218_regionCycle_twoPair_budget
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps T)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S steps T) :
    M.proposition1218StageTwoRegionTwoCount data.region data.preSingle +
      M.proposition1218StageTwoInternalPairCount data.region data.preSingle = 1 :=
  p1218_cycleRemoteCharge_twoPair_budget hpath hacyclic hreg htop hbottom hnoTwo hbond
    forest hno data (p1218_regionCycle_ready cycle)

end Boltzmann.Molecule.RawIncidence
