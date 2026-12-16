module

public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessActual

/-!
# Same-run weak goodness through the actual MAINTRUP core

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
reader image of the SAME original weak cell. The original no-top and
unmarked invariants are propagated, not assumed at later states. -/
theorem Section15MaintrCoreRun.actual_weak_goodThirtyThreeB
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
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
      (steps.map Prod.snd) M d reader).1,
      output.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ →
        output.1.incidence.ToyGoodThirtyThreeB d epsilon
          (output.2 '' M.section15WeakCell orientation d epsilon profile) Finset.univ Finset.univ := by
  revert data
  induction run with
  | nil =>
      intro data wf stateMap reader hReader hLayer
      simp only [List.map_nil, toyCutMainActionsReaders, List.not_mem_nil, false_implies]
      intro output
      trivial
  | @cons S T V op steps step tail ih =>
      intro data wf stateMap reader hReader hLayer
      have first := step.actual_weak_goodThirtyThreeB path acyclic allC noTwo top bottom
        orientation w seedGone noTop data wf stateMap layers d reader hReader hLayer
        epsilon profile unmarked
      have nextSeed : Disjoint T (M.section15XPlusZero orientation A) := by
        rw [step.remaining_eq]
        exact seedGone.mono_left Finset.sdiff_subset
      have nextTop := step.noTop path acyclic allC
        (M.section15MaintrCore_noReverse orientation top bottom w) noTop
      have nextUnmarked : T ∩ A ⊆ A \ M.section15WeakMarks orientation profile := by
        rw [step.remaining_eq]
        intro n member
        exact unmarked (Finset.mem_inter.mpr
          ⟨Finset.sdiff_subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩)
      have later := ih nextSeed nextTop nextUnmarked
      rw [step.remaining_eq] at later
      let selected := M.toyCutStateSelection S stateMap op.atoms
      have last := later (data.toyCutOutput wf selected false)
        (data.toyCutOutput_wellFormed wf selected false)
        (M.toyCutStateTransition S stateMap allC wf op.atoms)
        (data.toyCutOutputReader wf selected false d ∘ reader)
        (M.toyCutStateTransition_reader_port S stateMap d reader hReader allC wf op.atoms)
        (M.toyCutStateTransition_atomLayer S layers stateMap allC wf hLayer op.atoms)
      rw [List.map_cons, toyCutMainActionsReaders, ite_eq_right step.atoms_nonempty.ne_empty]
      intro output member shape
      rcases List.mem_append.mp member with member | member
      · exact first output member shape
      · exact last output member shape

private theorem replay_cast_outputs {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs := by
  subst T
  rfl

/-- Forgetting the literal core readers gives exactly the already
constructed actual replay outputs, not merely a same-cardinality list. -/
theorem Section15MaintrCoreRun.weak_readers_forget
    (allC : M.IsCMolecule) {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (d : ℕ) (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((M.toyCutMainActionsReaders allC S data wf stateMap
      (steps.map Prod.snd) M d reader).1.map Sigma.fst) =
        (M.section15MaintrCore_actual_replay allC run data wf stateMap).outputs := by
  unfold section15MaintrCore_actual_replay
  rw [replay_cast_outputs]
  exact congrArg Prod.fst (M.toyCutMainActionsReaders_forget allC S data wf stateMap
    (steps.map Prod.snd) M d reader)

end
end Boltzmann.Molecule.RawIncidence
