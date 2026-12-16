module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnWeakGoodnessActual

/-!
# Same-run weak goodness through the actual MAINTRDN core

Source: arXiv:2408.07818v3, Proposition 15.10(2), pages 184--185.
The original base, weak-test profile and initial source support are fixed
throughout the run. Literal composed readers follow the actual saved outer
states. The initial port-reader and layer identities remain explicit
structural hypotheses, not physical goodness hypotheses. No reader for
the complete preceding source prefix is silently supplied here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Every actual complete B-shaped core output is good on its literal
reader image of the SAME original weak cell. The control no-top
(original no-bottom) and unmarked invariants are propagated, not assumed
at later states. -/
theorem section15MaintrDnCoreRun_actual_weak_goodThirtyThreeB
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrUpCoreRun (M.toyReverse_bondOrientation orientation) A S steps T)
    (seedGone : Disjoint S (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A))
    (noTop : M.toyReverse.NoCTopFixedEndIn S
      (S ∩ M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A))
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (layers : LayerData M) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hReader : ∀ (p : (M.toyRefinementPiece S S).Port)
      (z : Definition73AllEdgeRealAssociatedVariables d M),
      (reader z).1 (data.incidence.portEdge (stateMap.ports p)) =
        z.1 (M.portEdge (M.toyFreePortEquiv S p).val) ∧
      (reader z).2 (data.incidence.portAtom (stateMap.ports p)) =
        z.2 (M.portAtom (M.toyFreePortEquiv S p).val))
    (hLayer : ∀ a : (M.toyRefinementPiece S S).Atom,
      (data.layers.atomLayer (stateMap.atoms a)).val =
        (layers.atomLayer (M.toyFreeAtomEquiv S a).val).val)
    (epsilon : ℝ) (profile : M.Section15WeakTest orientation A → Bool)
    (unmarked : S ∩ A ⊆ A \ M.section15WeakMarks orientation profile) :
    ∀ output ∈ (M.toyCutMainActionsReaders allC S data wf stateMap
      (M.section15MaintrDnOriginalActions steps) M d reader).1,
      output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThreeB d epsilon
          (output.2 '' M.section15WeakCell orientation d epsilon profile) Finset.univ Finset.univ := by
  revert data
  induction run using @Section15MaintrCoreRun.rec M.toyReverse A
      (M.toyReverse.section15XPlus (M.toyReverse_bondOrientation orientation) A) with
  | nil =>
      intro data wf stateMap reader hReader hLayer
      simp only [section15MaintrDnOriginalActions, List.map_nil, toyCutMainActionsReaders, List.not_mem_nil, false_implies]
      intro output
      trivial
  | @cons S T V op steps step tail ih =>
      intro data wf stateMap reader hReader hLayer
      have first := section15MaintrDnCoreStep_actual_weak_goodThirtyThreeB path acyclic allC noTwo top bottom
        orientation w step seedGone noTop data wf stateMap layers d reader hReader hLayer
        epsilon profile unmarked
      have nextSeed : Disjoint T (M.toyReverse.section15XPlusZero (M.toyReverse_bondOrientation orientation) A) := by
        rw [step.remaining_eq]
        exact seedGone.mono_left Finset.sdiff_subset
      have nextTop := step.noTop (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC
        (M.toyReverse.section15MaintrCore_noReverse (M.toyReverse_bondOrientation orientation)
          (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top) w.toyReverse) noTop
      have nextUnmarked : T ∩ A ⊆ A \ M.section15WeakMarks orientation profile := by
        rw [step.remaining_eq]
        intro n member
        exact unmarked (Finset.mem_inter.mpr
          ⟨Finset.sdiff_subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩)
      have later := ih nextSeed nextTop nextUnmarked
      rw [step.remaining_eq, ← M.section15UnreverseAction_atoms op] at later
      let selected := M.toyCutStateSelection S stateMap (M.section15UnreverseAction op).atoms
      have last := later (data.toyCutOutput wf selected false)
        (data.toyCutOutput_wellFormed wf selected false)
        (M.toyCutStateTransition S stateMap allC wf (M.section15UnreverseAction op).atoms)
        (data.toyCutOutputReader wf selected false d ∘ reader)
        (M.toyCutStateTransition_reader_port S stateMap d reader hReader allC wf (M.section15UnreverseAction op).atoms)
        (M.toyCutStateTransition_atomLayer S layers stateMap allC wf hLayer (M.section15UnreverseAction op).atoms)
      have nonempty : (M.section15UnreverseAction op).atoms ≠ ∅ := by
        rw [M.section15UnreverseAction_atoms]
        exact step.atoms_nonempty.ne_empty
      rw [section15MaintrDnOriginalActions, List.map_cons, toyCutMainActionsReaders, ite_eq_right nonempty]
      intro output member shape
      rcases List.mem_append.mp member with member | member
      · exact first output member shape
      · exact last output member shape

end
end Boltzmann.Molecule.RawIncidence
