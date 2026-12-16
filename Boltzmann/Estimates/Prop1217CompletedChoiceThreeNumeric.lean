module

public import Boltzmann.Estimates.Prop1217CompletedLayerComponentCap
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceThreeTally
public import Boltzmann.Estimates.Prop1217ActualTallyOperation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- Choice3 on the actual completed normal-layer component has the
paper's original Gamma loss, with gain and Four charged to one tally. -/
theorem q1217_completed_component_choice_three_numeric
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (layer : AtomLayer M.data.layers.bounds) (present : layer ∈ chosen)
    (component : N.data.incidence.BondComponent
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (agree : D.AgreesOnSegments) :
    let A := N.data.incidence.componentOfClass
      (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)) component
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    let sourcePoint : Definition94Variables d N.data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    ∀ family : Finset (F.incidence.Atom × F.incidence.Atom),
      (∀ pr ∈ family,
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D (decode pr.1) (decode pr.2) ∧
        N.data.incidence.PrimitivePair N.data.layers (decode pr.1) (decode pr.2) ∧
        (GoodnessContext.mk D.eps {sourcePoint} N.data.links N.data.layers :
          GoodnessContext d N.data.incidence).ChoiceThreePortPair (decode pr.1) (decode pr.2)) →
      (∀ pr ∈ family, ∀ pr' ∈ family, pr ≠ pr' → Disjoint (pairAtoms pr) (pairAtoms pr')) →
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
        T.fourCount ≤ 1 ∧ GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        family.card ≤ ctx.goodCount (q1217TallyComponents T) + 2 * parameters.recollisionCap + 2 ∧
        (let tree := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let branch := OperationTree.branchOfCuts F.incidence (Definition94Variables d F.incidence)
           (T.steps.map Prod.snd) 0
         let state : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
           ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), {point}⟩
         tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
           branch.run state = ⟨q1217TallyComponents T, {point}⟩) := by
  intro A F atoms decode nativeD point ctx sourcePoint family evidence apart
  obtain ⟨steps, _fin, T, _run, _terminal, start, _recorded, _components, _legal, _output,
      _classification, noB, no44, _four, fourBound, contextFour, count, rank⟩ :=
    q1217_original_component_choice_three_tally N.data N.wellFormed regular full noTwo
      (AtomLayer.cast trace.bounds_eq layer) component D agree family evidence apart
  have cap := (q1217_completed_original_layer_component_cap M N member chosen trace completed
    layer present component).2
  have rankInt : (T.fourCount : ℤ) -
      ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ)) =
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) - (F.incidence.bondCount : ℤ) := rank
  have capInt : (F.incidence.bondCount : ℤ) -
      ((Finset.univ : Finset F.incidence.Atom).card : ℤ) + 1 ≤
      (parameters.recollisionCap : ℤ) := cap
  have countInt : (family.card : ℤ) ≤ (ctx.goodCount (q1217TallyComponents T) : ℤ) +
      2 * ((F.incidence.toyUpCount F.incidence.PieceIsTwo steps : ℤ) +
        (F.incidence.toyUpCount F.incidence.PieceIsThirtyThree steps : ℤ) + (T.fourCount : ℤ)) := by
    exact_mod_cast count
  have fourInt : (T.fourCount : ℤ) ≤ 1 := by exact_mod_cast fourBound
  have numeric : family.card ≤ ctx.goodCount (q1217TallyComponents T) +
      2 * parameters.recollisionCap + 2 := by omega
  refine ⟨T, start, noB, no44, fourBound, contextFour, numeric, ?_⟩
  have operation := q1217_actual_tally_operation (Definition94Variables d F.incidence) T {point}
  simpa only [start] using operation

end Boltzmann.HardSphere
