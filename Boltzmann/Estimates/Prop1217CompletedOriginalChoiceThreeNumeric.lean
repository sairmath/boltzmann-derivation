module

public import Boltzmann.Estimates.Prop1217CompletedChoiceThreeNumeric
public import Boltzmann.Estimates.Prop1217OriginalPairFamilyActualFree

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The original physical component pair fiber itself produces the
actual Choice3 tally with the original Gamma loss and one branch. -/
theorem q1217_completed_original_component_choice_three_numeric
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
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let point : Definition94Variables d F.incidence :=
      ((fun e => (nativeD.x e, nativeD.v e)), nativeD.t)
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, {point}, F.links, F.layers⟩
    let sourcePoint : Definition94Variables d N.data.incidence := ((fun e => (D.x e, D.v e)), D.t)
    ∀ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
      (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A) →
      (∀ pr ∈ family,
        N.data.incidence.definition124IsStronglyDegenerate N.data.layers D pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
        (GoodnessContext.mk D.eps {sourcePoint} N.data.links N.data.layers :
          GoodnessContext d N.data.incidence).ChoiceThreePortPair pr.1 pr.2) →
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
  intro A F nativeD point ctx sourcePoint family inside evidence apart
  obtain ⟨nativeFamily, cardinal, exactImage, nativeApart⟩ :=
    q1217_original_pair_family_actual_free N.data N.wellFormed A family inside apart
  obtain ⟨T, start, noB, no44, fourBound, contextFour, count, operation⟩ :=
    q1217_completed_component_choice_three_numeric M N member chosen trace completed
      layer present component regular full noTwo D agree nativeFamily
      (by
        intro pr inNative
        refine evidence
          ((generalCutOutputAtomEquiv N.data N.wellFormed A true pr.1).val,
            (generalCutOutputAtomEquiv N.data N.wellFormed A true pr.2).val) ?_
        rw [← exactImage]
        exact Finset.mem_image_of_mem _ inNative) nativeApart
  exact ⟨T, start, noB, no44, fourBound, contextFour,
    by simpa only [cardinal] using count, operation⟩

end Boltzmann.HardSphere
