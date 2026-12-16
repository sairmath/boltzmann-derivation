module

public import Boltzmann.Estimates.Prop1217ActualUniformExceptionRunBudget

/-!
# Actual completed uniform exception Runs on the original physical domain

Run the real certified refinement and port-cell producer once. Each
branch keeps its NEW native corrected bad indices. Its original physical
support is the intersection of the unchanged original domain with the
literal output-state preimage of that branch's restriction.

The actual dense family supplies every pair certificate, density and
disjointness fact. A pair owner in the actual region identifies a chosen
completed original layer. Only that layer's Gamma cap is consumed by the
uniform Choice1/Choice3 Run producer. An empty dense family pays the NEW
bad count through its actual density inequality; an empty original
support is kept as a separate branch and pays no counting conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

/-- The SAME actual certified tree produces the original uniform pair
Runs and the dense NEW-bad gain on its physical source intersections.
No family, uniform certificate, selected-layer membership or exception
budget is supplied as a success premise. -/
theorem q1217_actual_completed_uniform_exception_runs
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (chosen : Finset (AtomLayer M.data.layers.bounds)) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl chosen.toList)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (forest : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer)
    (A : Finset N.data.incidence.Atom)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen N.data.incidence.Parent a c →
      Relation.TransGen N.data.incidence.Parent c b → c ∈ A)
    (ownedLayers : ∀ a ∈ A, ∃ layer ∈ chosen,
      N.data.layers.atomLayer a = AtomLayer.cast trace.bounds_eq layer)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (lowest : N.data.layers.bounds.ellLo = 1)
    (highest : N.data.layers.bounds.ellHi ≤ L) :
    let F := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let reader := q1217ActualOutputState N.data N.wellFormed A true d
    ∀ (S : Set (Definition94Variables d N.data.incidence))
      (_constant : N.data.incidence.SegmentConstant S)
      (R : Set (Definition94Variables d F.incidence)) (_initialSource : S ⊆ reader ⁻¹' R)
      (_measurable : MeasurableSet R) (gain : InitialGainSet F)
      (_phase : ∀ z ∈ R, ∀ e f, F.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone F.incidence R)
      (T : F.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d F.incidence := ⟨nativeD.eps, R, F.links, F.layers⟩
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        let output := branch.run ⟨q1217TallyComponents T, R⟩
        let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
        let bad : Finset (Fin output.molecule.length) := q1217FinalBadIndices F gain outputCtx output.molecule
        let support := S ∩ reader ⁻¹' output.restriction
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        output.molecule.Sound ∧ output.restriction ⊆ R ∧ MeasurableSet output.restriction ∧
        (∀ (Y : F.incidence.CutComponent), Y ∈ output.molecule → Y.IsElementary) ∧
        GoodnessContext.fourCount output.molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx output).card ∧
        support ⊆ S ∧ reader '' support ⊆ output.restriction ∧ reader '' support ⊆ R ∧
        (∃ index : ℕ → ℕ, StrictMono index ∧ ∀ (j : ℕ) (Y : F.incidence.CutComponent),
          (q1217TallyComponents T)[j]? = some Y →
          InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
            ∃ Z : F.incidence.CutComponent, output.molecule[index j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (index j)) Z) ∧
        (support = ∅ ∨ bad.card = 0 ∨
          ∃ (layer : AtomLayer M.data.layers.bounds), layer ∈ chosen ∧ ∃ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ (pr : N.data.incidence.Atom × N.data.incidence.Atom), pr ∈ family → pr.1 ∈ A ∧ pr.2 ∈ A ∧
              N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer ∧
              N.data.layers.atomLayer pr.2 = AtomLayer.cast trace.bounds_eq layer ∧
              N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
              N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
              ∀ z ∈ support, N.data.incidence.definition124IsStronglyDegenerate N.data.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ (pr : N.data.incidence.Atom × N.data.incidence.Atom), pr ∈ family →
              ∀ (pr' : N.data.incidence.Atom × N.data.incidence.Atom), pr' ∈ family → pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
            ∃ result : ActualUniformOriginalChoice13Runs N.data
              (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
              D support family parameters.recollisionCap,
              upsilon d ^ (2 : ℕ) /
                (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
                  ((bad.card : ℕ) : ℝ) ≤
                max (upsilon d / 2 * (result.selected.card : ℝ))
                  (proposition1217Gain d
                    ((GoodnessContext.mk D.eps support N.data.links N.data.layers :
                      GoodnessContext d N.data.incidence).goodCount (result.three.steps.map
                        (fun (sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom) =>
                          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
                    result.three.fourCount)) := by
  classical
  intro F nativeD reader S constant R initialSource measurable gain phase monotone T whole ctx
  obtain ⟨tree, cost, certified, branches⟩ :=
    q1217_actual_free_uniform_dense_owned_pair_family N.data N.wellFormed regular full noTwo
      forest A convex D L lowest highest R measurable gain phase monotone T whole
  have layerPositive : 0 < L := by
    have nonempty := N.data.layers.bounds.nonempty
    omega
  refine ⟨tree, cost, certified, ?_⟩
  intro branch output outputCtx bad support
  obtain ⟨legal, sound, subset, outputMeasurable, elementary, four, charge, dense, kept⟩ :=
    branches branch
  have sourceSubset : support ⊆ S := fun _ member => member.1
  have cellSubset : support ⊆ reader ⁻¹' output.restriction := fun _ member => member.2
  have imageCell : reader '' support ⊆ output.restriction := by
    intro z member
    obtain ⟨x, sourceMember, rfl⟩ := member
    exact cellSubset sourceMember
  have imageInitial : reader '' support ⊆ R := by
    intro z member
    obtain ⟨x, sourceMember, rfl⟩ := member
    exact initialSource (sourceSubset sourceMember)
  refine ⟨legal, sound, subset, outputMeasurable, elementary, four, charge,
    sourceSubset, imageCell, imageInitial, kept, ?_⟩
  obtain ⟨nativeLayer, family, density, physical, apart⟩ := dense
  by_cases hasPair : family.Nonempty
  · obtain ⟨pr, prMember⟩ := hasPair
    obtain ⟨firstIn, _secondIn, firstLayer, _secondLayer, _primitive, _ports, _strong⟩ :=
      physical pr prMember
    obtain ⟨layer, present, originalLayer⟩ := ownedLayers pr.1 firstIn
    have sameLayer : nativeLayer = AtomLayer.cast trace.bounds_eq layer :=
      firstLayer.symm.trans originalLayer
    have onLayer : ∀ pair ∈ family,
        N.data.layers.atomLayer pair.1 = AtomLayer.cast trace.bounds_eq layer := by
      intro pair member
      exact (physical pair member).2.2.1.trans sameLayer
    have linked : ∀ pair ∈ family,
        N.data.incidence.ActualUniformStrongPairPorts D support pair.1 pair.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pair.1 pair.2 := by
      intro pair member
      obtain ⟨_first, _second, _layer, _layer', primitive, certificate, _strong⟩ :=
        physical pair member
      exact ⟨certificate.restrict cellSubset, primitive⟩
    have physicalSupport : ∀ pair ∈ family, pair.1 ∈ A ∧ pair.2 ∈ A ∧
        N.data.layers.atomLayer pair.1 = AtomLayer.cast trace.bounds_eq layer ∧
        N.data.layers.atomLayer pair.2 = AtomLayer.cast trace.bounds_eq layer ∧
        N.data.incidence.PrimitivePair N.data.layers pair.1 pair.2 ∧
        N.data.incidence.ActualUniformStrongPairPorts D support pair.1 pair.2 ∧
        ∀ z ∈ support, N.data.incidence.definition124IsStronglyDegenerate N.data.layers
          (q1217PhysicalStateData D z) pair.1 pair.2 := by
      intro pair member
      obtain ⟨first, second, layerFirst, layerSecond, primitive, _certificate, strong⟩ :=
        physical pair member
      exact ⟨first, second, layerFirst.trans sameLayer, layerSecond.trans sameLayer,
        primitive, (linked pair member).1, fun z hz => strong z (cellSubset hz)⟩
    rcases q1217_uniform_completed_original_family_choice13_run M N member chosen trace completed
        layer present regular full noTwo D support (constant.mono sourceSubset)
        family onLayer linked apart with empty | live
    · exact Or.inl empty
    · obtain ⟨result⟩ := live
      refine Or.inr (Or.inr ⟨layer, present, family, density, physicalSupport, apart, result, ?_⟩)
      exact q1217_choice13_dense_layer_gain_numeric d parameters.recollisionCap L
        bad.card family.card result.selected.card
        ((GoodnessContext.mk D.eps support N.data.links N.data.layers :
          GoodnessContext d N.data.incidence).goodCount (result.three.steps.map
            (fun (sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom) =>
                          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
        result.three.fourCount layerPositive density result.familyBound result.threeFour
  · have familyEmpty : family = ∅ := Finset.not_nonempty_iff_eq_empty.mp hasPair
    have badZero : bad.card = 0 := by
      have bound : bad.card ≤ 0 := by simpa only [familyEmpty, Finset.card_empty, Nat.mul_zero] using density
      exact Nat.eq_zero_of_le_zero bound
    exact Or.inr (Or.inl badZero)

end
end Boltzmann.HardSphere
