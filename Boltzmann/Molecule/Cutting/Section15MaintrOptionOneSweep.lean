module

public import Boltzmann.Molecule.Cutting.Section15TransProposition156
public import Boltzmann.Molecule.Cutting.Section15TransUpTerminal
public import Boltzmann.Molecule.Cutting.ToyTwoConnFour

/-!
# MAINTR Option 1: structural counts for the central actual sweep

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 1 and
Proposition 15.10, pages 184--185. Only the elementary incidence shapes
and the four count are asserted. No physical-goodness input or conclusion
is used, and this is not the whole Proposition 15.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A genuine free cut of a full input remains full, including its actual
empty edges. This is a statement about the complete output, not a prototype. -/
theorem section15OptionOne_free_full (data : MoleculeData) (wf : data.WellFormed)
    (full : data.incidence.IsFull) (A : Finset data.incidence.Atom) :
    (data.toyCutOutput wf A true).incidence.IsFull := by
  apply (data.toyCutOutput wf A true).incidence.isFull_iff_no_fixedEnd.mpr
  intro e
  rw [RawIncidence.toyCutOutput_edgeForm, RawIncidence.toyCutRaw_edgeForm]
  have side := (data.incidence.toyCutOutputEdgeEquiv A (data.toyCutLayers wf A)
    (data.toyCutLinks wf A) (data.toyCutData_wellFormed wf A) true e).2
  rw [side]
  simp only [↓reduceIte]
  split_ifs
  · simp
  · exact data.incidence.isFull_iff_no_fixedEnd.mp full _

/-- Full nonempty connected actual input produces exactly one four in
either existing sweep. All output predicates use that original actual data. -/
theorem section15OptionOne_full_sweep (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : data.incidence.IsOvConnected Finset.univ)
    (nonempty : (Finset.univ : Finset data.incidence.Atom).Nonempty)
    (direction : RawIncidence.Section15SweepDirection) :
    (∀ output ∈ (data.section15ActualSweep wf hC direction).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
    RawIncidence.section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15ActualSweep wf hC direction).outputs = 1 := by
  have noTop : data.incidence.NoCTopFixedEnd :=
    fun p _ _ => data.incidence.isFull_iff_no_fixedEnd.mp full _
  have noBottom : data.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ _ _
    rw [data.incidence.portForm_univ]
    exact data.incidence.isFull_iff_no_fixedEnd.mp full _
  cases direction with
  | up =>
      refine ⟨(data.section15ActualSweep_up_spec wf hC noTwo noTop).1, ?_⟩
      obtain ⟨steps, fin, run, done, paired⟩ := (data.section15SweepActions_spec wf .up).1
      have actual := data.toyCutUp_actual_outputs wf hC wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts noTwo noTop run paired
      unfold RawIncidence.section15ActualOutputCount
      rw [data.section15ActualSweep_outputs wf hC .up, actual.2.1]
      exact (data.incidence.toyUp_four_count wf.linePathWellFormed wf.parentAcyclic hC
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts connected nonempty noTop run done).2.mpr full
  | down =>
      refine ⟨(data.section15ActualSweep_down_spec wf hC noTwo noBottom).1, ?_⟩
      obtain ⟨steps, fin, run, done, paired⟩ := (data.section15SweepActions_spec wf .down).1
      have actual := data.toyCutDown_actual_outputs wf hC wf.atomsHaveTwoTopPorts
        wf.atomsHaveTwoBottomPorts noTwo noBottom run paired
      unfold RawIncidence.section15ActualOutputCount
      rw [data.section15ActualSweep_outputs wf hC .down, actual.2.1]
      exact (data.incidence.toyDown_four_count wf.linePathWellFormed wf.parentAcyclic hC
        wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts connected nonempty noBottom run done).2.mpr full

end
end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Original connectedness is transported through the exact current-state
map to the genuine working molecule, with the same atom and bond identities. -/
theorem section15OptionOne_actual_connected
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) {S A : Finset M.Atom} (subset : A ⊆ S)
    (connected : (M.bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (data : MoleculeData) (wf : data.WellFormed)
    (map : (M.toyRefinementPiece S A).ToyCutIncidenceMap data.incidence) :
    data.incidence.IsOvConnected Finset.univ ∧
      (Finset.univ : Finset data.incidence.Atom).Nonempty := by
  let iso := (map.section15BondGraphIso
    (M.section15RefinementPiece_bondOrientation hC orientation S A) wf.bondOrientation).symm.trans
      (M.section15RefinementBondGraphIso path hC orientation subset)
  have preconnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected := by
    intro a b
    have original := (M.bondSimpleGraph_reachable_iff A _ _).mp
      (connected (iso.vertexEquiv a.1) (iso.vertexEquiv b.1))
    have back := iso.sameComponent_symm_map
      ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr original)
    have same : (data.incidence.atomBondMultigraph wf.bondOrientation).SameComponent a.1 b.1 := by
      simpa only [Equiv.symm_apply_apply] using back
    exact (data.incidence.bondSimpleGraph_reachable_iff Finset.univ a b).mpr
      (data.incidence.section15AtomBondMultigraph_sameComponent wf.bondOrientation same)
  obtain ⟨a, member⟩ := nonempty
  exact ⟨data.incidence.toy_isOvConnected_of_bond_preconnected wf.linePathWellFormed
    (map.isCMolecule (M.toyRefinementPiece_isCMolecule hC S A)) preconnected,
    ⟨iso.vertexEquiv.symm ⟨a, member⟩, Finset.mem_univ _⟩⟩

end
end Boltzmann.Molecule.RawIncidence
