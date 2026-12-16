module

public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceThreeNumeric

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators
open MoleculeData.GeneralCutComponents

/-- The original dense pair family pays its actual component Choice3
scores with the original Gamma loss per selected original component.
Each score is witnessed by the same concrete native tally and branch. -/
theorem q1217_completed_original_pair_fiber_budget
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (agree : D.AgreesOnSegments)
    (family : Finset (N.data.incidence.Atom × N.data.incidence.Atom))
    (onLayer : ∀ pr ∈ family, N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer)
    (evidence : ∀ pr ∈ family,
      N.data.incidence.definition124IsStronglyDegenerate N.data.layers D pr.1 pr.2 ∧
      N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
      (GoodnessContext.mk D.eps {((fun e => (D.x e, D.v e)), D.t)} N.data.links N.data.layers :
        GoodnessContext d N.data.incidence).ChoiceThreePortPair pr.1 pr.2)
    (apart : ∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) :
    let Component := N.data.incidence.BondComponent (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
    let A := fun c : Component => N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) c
    let F := fun c : Component => generalCutOutputData N.data N.wellFormed (A c) true
    let nativeD := fun c : Component => p1218_actual_output_splittingData N.data N.wellFormed (A c) true D
    let point := fun c : Component => ((fun e => ((nativeD c).x e, (nativeD c).v e)), (nativeD c).t)
    let ctx := fun c : Component => (⟨(nativeD c).eps, {point c}, (F c).links, (F c).layers⟩ :
      GoodnessContext d (F c).incidence)
    ∃ (selected : Finset Component)
      (fiber : Component → Finset (N.data.incidence.Atom × N.data.incidence.Atom))
      (score : Component → ℕ),
      family.card = ∑ c ∈ selected, (fiber c).card ∧
      (∀ c ∈ selected, (fiber c).Nonempty ∧ fiber c ⊆ family ∧
        ∀ pr ∈ fiber c, pr.1 ∈ A c ∧ pr.2 ∈ A c) ∧
      (∀ c ∈ selected, ∃ T : (F c).incidence.proposition1217Tally,
        score c = (ctx c).goodCount (q1217TallyComponents T) ∧
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        (fiber c).card ≤ (ctx c).goodCount (q1217TallyComponents T) + 2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts (F c).incidence (Definition94Variables d (F c).incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts (F c).incidence (Definition94Variables d (F c).incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State (F c).incidence (Definition94Variables d (F c).incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf (F c).incidence Finset.univ), {point c}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point c}⟩)) ∧
      family.card ≤ (∑ c ∈ selected, score c) +
        (2 * parameters.recollisionCap + 2) * selected.card := by
  intro Component A F nativeD point ctx
  obtain ⟨selected, fiber, cardinal, owners, _covers, _disjoint⟩ :=
    q1217_original_pair_family_components N.data N.wellFormed
      (AtomLayer.cast trace.bounds_eq layer) family onLayer (fun pr mem => (evidence pr mem).2.1)
  have localTallies (c : Component) (hc : c ∈ selected) :
      ∃ T : (F c).incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        (fiber c).card ≤ (ctx c).goodCount (q1217TallyComponents T) + 2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts (F c).incidence (Definition94Variables d (F c).incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts (F c).incidence (Definition94Variables d (F c).incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State (F c).incidence (Definition94Variables d (F c).incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf (F c).incidence Finset.univ), {point c}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point c}⟩) := by
    exact q1217_completed_original_component_choice_three_numeric M N member chosen trace completed
      layer present c regular full noTwo D agree (fiber c) (owners c hc).2.2
      (fun pr mem => evidence pr ((owners c hc).2.1 mem))
      (fun pr mem pr' mem' different => apart pr ((owners c hc).2.1 mem)
        pr' ((owners c hc).2.1 mem') different)
  let score : Component → ℕ := fun c => if hc : c ∈ selected then
    (ctx c).goodCount (q1217TallyComponents (Classical.choose (localTallies c hc))) else 0
  have bounds (c : Component) (hc : c ∈ selected) :
      (fiber c).card ≤ score c + 2 * parameters.recollisionCap + 2 := by
    have count := (Classical.choose_spec (localTallies c hc)).2.2.2.2.2.1
    simpa only [score, dite_eq_left hc] using count
  refine ⟨selected, fiber, score, cardinal, owners, ?_, ?_⟩
  · intro c hc
    refine ⟨Classical.choose (localTallies c hc), ?_, Classical.choose_spec (localTallies c hc)⟩
    simp only [score, dite_eq_left hc]
  · calc
      family.card = ∑ c ∈ selected, (fiber c).card := cardinal
      _ ≤ ∑ c ∈ selected, (score c + 2 * parameters.recollisionCap + 2) :=
        Finset.sum_le_sum (fun c hc => bounds c hc)
      _ = (∑ c ∈ selected, score c) + (2 * parameters.recollisionCap + 2) * selected.card := by
        simp [Nat.add_assoc, Finset.sum_add_distrib, Nat.mul_comm, Nat.add_mul]

end Boltzmann.HardSphere
