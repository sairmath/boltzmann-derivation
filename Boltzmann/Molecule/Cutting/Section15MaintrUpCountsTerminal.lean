module

public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsCore
public import Boltzmann.Molecule.Section15ClosureOrderConvex

/-!
# Actual MAINTRUP final-side shape transport

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(5) and
Proposition 15.10, page 184. The upper and lower fixed-end invariants
are derived from the original full molecule, the literal prefix and the
executed core. The terminal result is about the actual free-UP/direct-DOWN
output list. No physical goodness or native empty-end classification is
asserted by these atom-shape statements.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Before the core, the source prefix preserves top ports on the entire
upper transversal side, not just the upper closure. -/
theorem section15MaintrCore_initial_plus_noTop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (full : M.IsFull) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    (removed : Finset.univ \ S ⊆ A ∪ M.section15XPlusZero orientation A) :
    M.NoCTopFixedEndIn S (S ∩ w.plus) := by
  have start := M.toy_full_initial_noTop full (Finset.univ ∩ w.plus)
  have result := M.toy_noTop_cut path acyclic allC start (A := Finset.univ \ S) (by
    intro a cut q live parent
    have upper := (Finset.mem_inter.mp live).2
    rcases Finset.mem_union.mp (removed cut) with base | seed
    · exact w.base_not_parent a base q upper parent
    · exact w.plus_not_mem upper (M.section15TwoChildrenIn_all_children orientation top bottom
        (Finset.mem_filter.mp seed).2.2 parent))
  simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)] using result

/-- A lowest upper-closure cut cannot cut the parent of a surviving atom
on the larger upper side: every such child is still in the upper closure. -/
theorem Section15MaintrCoreStep.plus_noTop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    {op : ToyMainAction M} (w : M.Section15TransversalWitness A)
    (step : M.Section15MaintrCoreStep A (M.section15XPlus orientation A) S op T)
    (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus)) :
    M.NoCTopFixedEndIn T (T ∩ w.plus) := by
  rw [step.remaining_eq]
  apply M.toy_noTop_cut path acyclic allC noTop
  intro a selected q surviving parent
  have live : q ∈ S ∩ w.plus := Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp surviving).1).1,
      (Finset.mem_inter.mp surviving).2⟩
  have upperChild {n : M.Atom} (member : n ∈ M.section15XPlus orientation A)
      (edge : M.Parent n q) : q ∈ S ∩ M.section15XPlus orientation A := by
    refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp live).1, ?_⟩
    exact (Finset.mem_union.mp (M.section15XPlus_all_children orientation top bottom member edge)).resolve_right
      (w.plus_not_mem (Finset.mem_inter.mp live).2)
  cases step with
  | upperSingle _ lowest _ =>
      have edge := (Finset.mem_singleton.mp selected) ▸ parent
      exact lowest.2 q (upperChild (Finset.mem_inter.mp lowest.1).2 edge)
        (M.precedes_of_parent edge)
  | upperPair _ lowest inBase _ _ =>
      rcases Finset.mem_insert.mp selected with rfl | selected
      · exact lowest.2 q (upperChild (Finset.mem_inter.mp lowest.1).2 parent)
          (M.precedes_of_parent parent)
      · exact w.base_not_parent _ (Finset.mem_inter.mp inBase).2 q
          (Finset.mem_inter.mp live).2 ((Finset.mem_singleton.mp selected) ▸ parent)
  | repair _ legal =>
      exact w.base_not_parent a (Finset.mem_inter.mp (legal.atoms_subset selected)).2 q
        (Finset.mem_inter.mp live).2 parent
  | finalSingle _ _ inBase _ =>
      exact w.base_not_parent _ (Finset.mem_inter.mp inBase).2 q
        (Finset.mem_inter.mp live).2 ((Finset.mem_singleton.mp selected) ▸ parent)

/-- The whole actual core preserves the source upper-side fixed-end condition. -/
theorem Section15MaintrCoreRun.plus_noTop
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M)} (w : M.Section15TransversalWitness A)
    (run : M.Section15MaintrCoreRun A (M.section15XPlus orientation A) S steps T)
    (noTop : M.NoCTopFixedEndIn S (S ∩ w.plus)) :
    M.NoCTopFixedEndIn T (T ∩ w.plus) := by
  induction run with
  | nil => exact noTop
  | cons step _ ih => exact ih (step.plus_noTop path acyclic allC top bottom orientation w noTop)

/-- Removing original base and upper atoms never creates a lower bottom
fixed end, by the transversal's literal forbidden parent relation. -/
theorem section15MaintrCore_minus_noBottom
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (allC : M.IsCMolecule)
    (full : M.IsFull) {A S : Finset M.Atom} (w : M.Section15TransversalWitness A)
    (removed : Finset.univ \ S ⊆ A ∪ w.plus) :
    M.NoCBottomFixedEndIn S (S ∩ w.minus) := by
  have start : M.NoCBottomFixedEndIn Finset.univ (Finset.univ ∩ w.minus) :=
    (section15Trans_initial_fixedInvariant w full).noBottomMinus
  have result := M.section15Trans_noBottom_cut_set path acyclic allC Finset.inter_subset_left
    start (C := Finset.univ \ S) (by
      intro a cut q live
      exact w.minus_not_parent q (Finset.mem_inter.mp (Finset.mem_sdiff.mp live).1).2 a (removed cut))
  have sets : (Finset.univ ∩ w.minus) \ (Finset.univ \ S) = S ∩ w.minus := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]
    tauto
  simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S), sets] using result

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

include full in
/-- The literal executed core's final carrier has both source side marks;
neither condition is assumed as a terminal certificate. -/
theorem section15MaintrUpCore_final_side_marks
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
      (A ∪ data.incidence.section15XPlus orientation A)
    data.incidence.NoCTopFixedEndIn S (S ∩ w.plus) ∧
      data.incidence.NoCBottomFixedEndIn S (S ∩ w.minus) := by
  dsimp only
  let M := data.incidence
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  have before := data.section15MaintrCore_initial_removed wf allC orientation (A := A) noTwo extraMarks
  have run := (M.section15MaintrCoreExecution_spec A (M.section15XPlus orientation A) state.remaining).1
  have top := run.plus_noTop wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
    (M.section15MaintrCore_initial_plus_noTop wf.linePathWellFormed wf.parentAcyclic allC full
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w before)
  rw [data.section15MaintrComponentStage_core_remaining wf allC orientation A noTwo extraMarks
    full w connected upper] at top
  refine ⟨top, M.section15MaintrCore_minus_noBottom wf.linePathWellFormed wf.parentAcyclic allC full w ?_⟩
  intro n removed
  by_cases live : n ∈ state.remaining
  · have central : n ∈ A ∪ M.section15XPlus orientation A := by
      by_contra outside
      exact (Finset.mem_sdiff.mp removed).2 (Finset.mem_sdiff.mpr ⟨live, outside⟩)
    rcases Finset.mem_union.mp central with base | closure
    · exact Finset.mem_union_left _ base
    · rw [(M.section15X_oriented_eq orientation wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w).1] at closure
      exact Finset.mem_union_right _ (Finset.mem_inter.mp closure).2
  · rcases Finset.mem_union.mp (before (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, live⟩)) with base | seed
    · exact Finset.mem_union_left _ base
    · exact Finset.mem_union_right _ (M.section15Trans_partner_mem_plus orientation w seed)

/-- The actual final UP macro and direct DOWN sweep contribute no four,
no thirty-three B and no forty-four. The normalization attachment and
original connectedness are source hypotheses, not output-shape assumptions. -/
theorem section15MaintrUp_terminal_outputs
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty)
    (wholeConnected : (data.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (nonempty : A.Nonempty)
    (attached : ∀ a : data.incidence.AtomIn w.plus, ∃ b : data.incidence.AtomIn w.plus, ∃ c ∈ A,
      data.incidence.SameBondComponentWithin w.plus a b ∧ data.incidence.Parent b.1 c) :
    let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining \
      (A ∪ data.incidence.section15XPlus orientation A)
    let core := data.section15MaintrUpCoreActual wf allC orientation w full noTwo connected upper extraMarks
    ∀ output ∈ ((data.incidence.section15MacroSweeps allC S core.remainder core.remainderWellFormed
      core.stateMap [(w.plus, .up)]).finish allC .down).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFour Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  dsimp only
  obtain ⟨top, bottom⟩ := data.section15MaintrUpCore_final_side_marks wf allC orientation w full noTwo extraMarks connected upper
  apply data.incidence.section15Trans_terminal_outputs wf.linePathWellFormed wf.parentAcyclic allC
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation wholeConnected w attached nonempty
    _ top bottom _ _ _ (data.section15MaintrUpCore_actual_noTwo wf allC orientation w full noTwo extraMarks connected upper).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a member
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).2).2
    (Finset.mem_union_left _ (Finset.mem_inter.mp member).1)

end
end Boltzmann.Molecule.MoleculeData
