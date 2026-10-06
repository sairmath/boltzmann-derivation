module

public import Boltzmann.Molecule.Cutting.Section15Select2MacroConclusion
public import Boltzmann.Molecule.Cutting.Section15TransFinalCarrier

/-!
# The same actual SELECT2 choice under the MAINTRDN top-end hypothesis

Source: arXiv:2408.07818v3, Definitions 15.7 and 15.9 and Proposition 15.8,
pages 182--184. SELECT2's paths and saturation conditions are undirected.
For MAINTRDN the initial degree lower bound follows from no top fixed end
instead of no bottom fixed end. All remaining properness arguments use
the existing literal-path saturation theorems. In particular no equality
between unrelated noncomputable SELECT2 choices is asserted, and the
working macro is still the original actual unreversed molecule.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

private theorem initial_four
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {A selected : Finset M.Atom}
    (noTop : M.NoCTopFixedEndIn A A)
    (noDegreeTwo : ∀ a ∈ A, M.degreeIn A a ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ selected)
    {a : M.Atom} (member : a ∈ A \ selected) : M.degreeIn A a = 4 := by
  obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
  have lower := M.toy_two_le_degree_noTop_at allC top noTop inside
  have upper := M.degreeIn_add_card_fixedPortsIn top bottom A a
  have notTwo := noDegreeTwo a inside
  have notThree : M.degreeIn A a ≠ 3 := fun degree =>
    outside (seed (Finset.mem_filter.mpr ⟨inside, degree⟩))
  omega

/-- The source no-top version uses the very same terminal SELECT2
family and the very same selected atoms, with no reversed choice. -/
theorem section15MaintrDnSelect2Terminal_proper
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (A : Finset M.Atom) (family : M.Section15Select2Family)
    (terminal : M.Section15Select2Terminal orientation A family)
    (inside : M.section15Select2Support family ⊆ A)
    (noTop : M.NoCTopFixedEndIn A A)
    (noDegreeTwo : ∀ a ∈ A, M.degreeIn A a ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ M.section15Select2Support family) :
    M.ToyProper (A \ M.section15Select2Support family) (A \ M.section15Select2Support family) := by
  have four {a : M.Atom} (member : a ∈ A \ M.section15Select2Support family) :
      M.degreeIn A a = 4 := initial_four allC top bottom noTop noDegreeTwo seed member
  have degree : ∀ a ∈ A \ M.section15Select2Support family,
      3 ≤ M.degreeIn (A \ M.section15Select2Support family) a := by
    intro a member
    have loss := M.section15Select2Terminal_newlyFixed_card_le_one orientation path acyclic
      allC noTwo A family terminal inside member
    have sum := M.degreeIn_add_card_newlyFixedPortsAt path
      (M.isRegular_of_isCMolecule allC) Finset.sdiff_subset member
    have initial := four member
    omega
  have neighbor : ∀ a ∈ A \ M.section15Select2Support family,
      M.degreeIn (A \ M.section15Select2Support family) a = 3 →
      ∃ selected ∈ M.section15Select2Support family, M.BondAdjacent selected a := by
    intro a member three
    have sum := M.degreeIn_add_card_newlyFixedPortsAt path
      (M.isRegular_of_isCMolecule allC) Finset.sdiff_subset member
    have initial := four member
    have positive : 0 < (M.newlyFixedPortsAt A (A \ M.section15Select2Support family) a).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp positive
    obtain ⟨selected, selectedMem, adjacent, _⟩ := M.toy_newlyFixed_cut_neighbor path allC member hp
    exact ⟨selected, selectedMem, adjacent⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a member
    have lower := degree a member
    omega
  · intro left leftMem right rightMem adjacent degrees
    obtain ⟨first, firstMem, firstAdjacent⟩ := neighbor left leftMem degrees.1
    obtain ⟨last, lastMem, lastAdjacent⟩ := neighbor right rightMem degrees.2
    exact M.section15Select2Terminal_no_adjacent_boundary orientation acyclic A family
      terminal inside firstMem lastMem leftMem rightMem firstAdjacent adjacent lastAdjacent
  · intro left leftMem middle middleMem right rightMem distinct leftAdjacent rightAdjacent degrees
    obtain ⟨first, firstMem, firstAdjacent⟩ := neighbor left leftMem degrees.1
    obtain ⟨last, lastMem, lastAdjacent⟩ := neighbor right rightMem degrees.2.2
    exact M.section15Select2Terminal_no_distance_two_boundary orientation acyclic A family
      terminal inside firstMem lastMem leftMem middleMem rightMem distinct
      firstAdjacent leftAdjacent rightAdjacent lastAdjacent

/-- Properness of the constructed ORIGINAL SELECT2 output under the
literal dual source end condition. Its selection is not recomputed on a
different reversed carrier. -/
theorem section15MaintrDnSELECT2_proper
    (orientation : M.BondOrientationWellFormed)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (A Z Y : Finset M.Atom) (hZ : Z ⊆ A) (hY : Y ⊆ A)
    (noTop : M.NoCTopFixedEndIn A A)
    (noDegreeTwo : ∀ a ∈ A, M.degreeIn A a ≠ 2)
    (seed : M.section15DegreeThreeAtoms A ⊆ Z) :
    M.ToyProper (A \ M.section15SELECT2 orientation A Z Y hZ hY)
      (A \ M.section15SELECT2 orientation A Z Y hZ hY) := by
  have spec := M.section15Select2Execution_spec orientation A Y Z hY hZ
  apply section15MaintrDnSelect2Terminal_proper orientation path acyclic allC top bottom
    noTwo A (M.section15Select2Execution orientation A Y Z hY hZ).2
    spec.2.1 spec.2.2.2.1 noTop noDegreeTwo
  exact fun a member => spec.2.2.1 (Finset.mem_union_left _ (seed member))

/-- MAINTRDN uses the actual original free working macro. Its decoded
SELECT2 complement is proper and a literal original-bond forest under the
source no-top condition; no output property is supplied as an assumption. -/
theorem section15MaintrDnSelect2Macro_proper_originalForest
    (S : Finset M.Atom) {data : MoleculeData}
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule) (wf : data.WellFormed)
    (A : Finset M.Atom) (hAS : A ⊆ S) (orientation : M.BondOrientationWellFormed)
    (currentNoTwo : data.incidence.NoTwoOvSegments) (Y : Finset M.Atom)
    (noTop : ∀ p : M.Port, M.portAtom p ∈ A → M.portSide p = .top →
      M.piecePortForm S A p ≠ .nonemptyEnd .fixed)
    (noDegreeTwo : ∀ n ∈ A, M.pieceDegree S A n ≠ 2)
    (forestAfterY : (M.inducedBondMultigraph orientation (A \ Y)).IsForest) :
    let N := (M.section15Select2Macro S stateMap wf A).incidence
    let selected := M.section15Select2MacroOutput S stateMap path allC wf A hAS Y
    N.ToyProper (Finset.univ \ selected) (Finset.univ \ selected) ∧
      (∀ n ∈ Finset.univ \ selected,
        N.degreeIn (Finset.univ \ selected) n = 3 ∨
          N.degreeIn (Finset.univ \ selected) n = 4) ∧
      (M.inducedBondMultigraph orientation
        (A \ M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y)).IsForest := by
  let working := M.section15Select2Macro S stateMap wf A
  let macroWF := M.section15Select2Macro_wellFormed S stateMap wf A
  have macroC := M.section15Select2Macro_isCMolecule S stateMap path allC wf A hAS
  have macroNoTwo := M.section15Select2Macro_noTwoOvSegments S stateMap allC wf A currentNoTwo
  have macroTop : working.incidence.NoCTopFixedEndIn Finset.univ Finset.univ := by
    let map := M.section15Select2MacroMap S stateMap path allC wf A hAS
    intro port _ _ side fixed
    obtain ⟨p, rfl⟩ := map.ports.surjective port
    have form : working.incidence.portForm Finset.univ (map.ports p) =
        M.piecePortForm S A (M.toyFreePortEquiv A p).1 := by
      rw [working.incidence.portForm_univ, map.portEdge, map.edgeForm]
      exact M.toyRefinementPiece_initial_form path allC S A p
    have side' : M.portSide (M.toyFreePortEquiv A p).1 = .top := by
      simpa only [working, map.portSide, toyRefinementPiece, M.toyFreePiece_portSide] using side
    exact noTop _ ((M.mem_toyFreePiecePorts A _).mp (M.toyFreePortEquiv A p).2)
      side' (form ▸ fixed)
  have macroDegree : ∀ n ∈ (Finset.univ : Finset working.incidence.Atom),
      working.incidence.degreeIn Finset.univ n ≠ 2 := by
    intro n _
    rw [M.section15Select2Macro_degree S stateMap path allC wf A hAS]
    exact noDegreeTwo _ (M.section15Select2MacroAtomEquiv S stateMap path allC wf A hAS n).property
  have proper := section15MaintrDnSELECT2_proper (M.section15Select2MacroOrientation S stateMap wf A)
    macroWF.linePathWellFormed macroWF.parentAcyclic macroC macroWF.atomsHaveTwoTopPorts
    macroWF.atomsHaveTwoBottomPorts macroNoTwo Finset.univ
    (working.incidence.section15DegreeThreeAtoms Finset.univ)
    (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
    (Finset.filter_subset _ _) (Finset.subset_univ _) macroTop macroDegree Finset.Subset.rfl
  refine ⟨proper, ?_, ?_⟩
  · intro n member
    have spec := working.incidence.section15Select2Execution_spec
      (M.section15Select2MacroOrientation S stateMap wf A) Finset.univ
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
      (working.incidence.section15DegreeThreeAtoms Finset.univ)
      (Finset.subset_univ _) (Finset.filter_subset _ _)
    have initial := initial_four macroC macroWF.atomsHaveTwoTopPorts
      macroWF.atomsHaveTwoBottomPorts macroTop macroDegree
      (fun a h => spec.2.2.1 (Finset.mem_union_left _ h)) member
    have loss := working.incidence.section15Select2Terminal_newlyFixed_card_le_one
      (M.section15Select2MacroOrientation S stateMap wf A)
      macroWF.linePathWellFormed macroWF.parentAcyclic macroC macroNoTwo
      Finset.univ _ spec.2.1 spec.2.2.2.1 member
    have sum := working.incidence.degreeIn_add_card_newlyFixedPortsAt
      macroWF.linePathWellFormed (working.incidence.isRegular_of_isCMolecule macroC)
      Finset.sdiff_subset member
    change working.incidence.degreeIn Finset.univ n = 4 at initial
    change (working.incidence.newlyFixedPortsAt Finset.univ
      (Finset.univ \ M.section15Select2MacroOutput S stateMap path allC wf A hAS Y) n).card ≤ 1 at loss
    change working.incidence.degreeIn
      (Finset.univ \ M.section15Select2MacroOutput S stateMap path allC wf A hAS Y) n = 3 ∨
      working.incidence.degreeIn
        (Finset.univ \ M.section15Select2MacroOutput S stateMap path allC wf A hAS Y) n = 4
    omega
  ·
    apply (M.section15Select2Macro_complement_isForest_iff S stateMap path allC wf A hAS
      orientation (M.section15Select2MacroOriginalOutput S stateMap path allC wf A hAS Y)).mp
    rw [section15Select2MacroOriginalOutput, M.section15Select2MacroSelection_image_inverse]
    exact working.incidence.section15SELECT2_forest (M.section15Select2MacroOrientation S stateMap wf A)
      Finset.univ (working.incidence.section15DegreeThreeAtoms Finset.univ)
      (M.section15Select2MacroSelection S stateMap path allC wf A hAS Y)
      (Finset.filter_subset _ _) (Finset.subset_univ _)
      ((M.section15Select2Macro_complement_isForest_iff S stateMap path allC wf A hAS orientation Y).mpr
        forestAfterY)

end
end Boltzmann.Molecule.RawIncidence
