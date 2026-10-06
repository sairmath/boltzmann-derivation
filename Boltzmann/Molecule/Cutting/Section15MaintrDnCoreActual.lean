module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesActual
public import Boltzmann.Molecule.Cutting.Section15TransUpActual
public import Boltzmann.Molecule.Cutting.Section15MaintrWeakGoodnessPrefixReader
public import Boltzmann.Molecule.Cutting.ToyCutMainReaders

/-!
# MAINTRDN central control replay on original complete molecules

Source: arXiv:2408.07818v3, Definition 15.9's dual MAINTRDN algorithm,
page 184. Only control is reversed. The exact chosen original atoms and
ordered greedy refinements are executed on the original complete data.
No reversed molecule, output support, or cardinality-equivalent substitute
is constructed. This module is the central replay interface, not the
complete componentwise prefix or the quantitative Proposition 15.10.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- Retain each reversed-control action's exact original selected atoms
and its exact internal refinement order. -/
def section15MaintrDnOriginalActions (M : RawIncidence)
    (steps : List (Finset M.Atom × ToyMainAction M.toyReverse)) : List (ToyMainAction M) :=
  steps.map (fun entry => M.section15UnreverseAction entry.2)

/-- The original executor's surviving carrier is the reversed control's
same literal original-atom carrier. -/
theorem section15MaintrDnOriginalActions_fold
    {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T) :
    (M.section15MaintrDnOriginalActions steps).foldl (fun R op => R \ op.atoms) S = T := by
  have original := run.remaining_fold
  rw [List.foldl_map] at original
  simpa only [section15MaintrDnOriginalActions, List.foldl_map, M.section15UnreverseAction_atoms]
    using original

private theorem core_cuts_live {R : RawIncidence}
    {A U S T : Finset R.Atom}
    {steps : List (Finset R.Atom × ToyMainAction R)}
    (run : R.Section15MaintrCoreRun A U S steps T) :
    ∀ entry ∈ steps, entry.2.atoms ⊆ entry.1 := by
  induction run with
  | nil => simp
  | cons step tail ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact step.atoms_subset.trans Finset.inter_subset_left
      · exact ih entry member

/-- Every recorded central cut consists of surviving original atoms;
control reversal does not weaken this per-event assertion. -/
theorem section15MaintrDnCoreRun_cuts_live
    {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T) :
    ∀ entry ∈ steps, entry.2.atoms ⊆ entry.1 := core_cuts_live run

/-- The actual selection decodes to every and only the reversed-control
cut's original atom identities at its recorded original pre-state. -/
theorem section15MaintrDnCoreRun_selection_exact
    {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T)
    (entry : Finset M.Atom × ToyMainAction M.toyReverse) (member : entry ∈ steps)
    (data : MoleculeData)
    (stateMap : (M.toyRefinementPiece entry.1 entry.1).ToyCutIncidenceMap data.incidence) :
    (M.toyCutStateSelection entry.1 stateMap (M.section15UnreverseAction entry.2).atoms).image
      (fun a => (M.toyFreeAtomEquiv entry.1 (stateMap.atoms.symm a)).1) = entry.2.atoms := by
  rw [M.section15UnreverseAction_atoms]
  exact M.toyCutStateSelection_original entry.1 stateMap entry.2.atoms
    (section15MaintrDnCoreRun_cuts_live run entry member)

/-- Actual original-data macro-first replay of the reversed central
control run, including the free-then-fixed inner greedy triple outputs. -/
def section15MaintrDnCoreActualReplay (M : RawIncidence) (allC : M.IsCMolecule)
    {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence) :
    M.ToyCutMainResult T :=
  section15MaintrDnOriginalActions_fold run ▸
    M.toyCutMainActions allC S data wf stateMap (M.section15MaintrDnOriginalActions steps)

private theorem replay_cast {S T : Finset M.Atom}
    (equal : S = T) (result : M.ToyCutMainResult S) :
    (equal ▸ result).outputs = result.outputs ∧ (equal ▸ result).remainder = result.remainder := by
  subst T
  exact ⟨rfl, rfl⟩

/-- The literal actual cut sequence transports structural NoTwo to all
complete outputs and the same saved outer remainder. -/
theorem section15MaintrDnCoreActualReplay_noTwo
    (allC : M.IsCMolecule) {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (noTwo : data.incidence.NoTwoOvSegments) :
    (∀ output ∈ (M.section15MaintrDnCoreActualReplay allC run data wf stateMap).outputs,
      output.incidence.NoTwoOvSegments) ∧
    (M.section15MaintrDnCoreActualReplay allC run data wf stateMap).remainder.incidence.NoTwoOvSegments := by
  unfold section15MaintrDnCoreActualReplay
  rw [(replay_cast _ _).1, (replay_cast _ _).2]
  exact M.section15CutMainActions_noTwo allC S data wf stateMap _ noTwo

/-- Actual source-coordinate readers decorate the very same unreversed
core outputs in order; no reversed output reader is used. -/
theorem section15MaintrDnCoreActualReplay_readers_forget
    (allC : M.IsCMolecule) {A U S T : Finset M.Atom}
    {steps : List (Finset M.Atom × ToyMainAction M.toyReverse)}
    (run : M.toyReverse.Section15MaintrCoreRun A U S steps T)
    (data : MoleculeData) (wf : data.WellFormed)
    (stateMap : (M.toyRefinementPiece S S).ToyCutIncidenceMap data.incidence)
    (d : ℕ) (reader : Definition73AllEdgeRealAssociatedVariables d M →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    ((M.toyCutMainActionsReaders allC S data wf stateMap
      (M.section15MaintrDnOriginalActions steps) M d reader).1.map Sigma.fst) =
        (M.section15MaintrDnCoreActualReplay allC run data wf stateMap).outputs := by
  unfold section15MaintrDnCoreActualReplay
  rw [(replay_cast _ _).1]
  exact congrArg Prod.fst (M.toyCutMainActionsReaders_forget allC S data wf stateMap
    (M.section15MaintrDnOriginalActions steps) M d reader)

end
end Boltzmann.Molecule.RawIncidence
