module

public import Boltzmann.Estimates.Prop97ActualPrimitivePortRetainedOriginalFamily
public import Boltzmann.Estimates.Prop1217InitialGainSourceABCUniformChoice13Runs
public import Boltzmann.Estimates.Prop1218ActualPrefixPhysicalState
public import Boltzmann.Molecule.ActualODeletionNoTwo
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses

/-!
The same original E leaf supplies its actual retained owner family to the
existing original-source Choice13 executor, on each genuinely completed
chosen physical layer. Its two produced Runs are read into the actual
one-case cut programs, keeping their exact remaining components. The
global witness inventory still carries its original deletion debt; the
completed-layer consumer makes no claim to pay that debt or unchosen fibers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The actual cut program of this SAME partial Run, from the full native
initial component, including its literal optional final remainder. -/
def q97ActualPrimitivePortRunProgram (data : MoleculeData) (d : ℕ)
    (R : data.incidence.proposition1217Run) : Prop :=
  let V := Definition73RealAssociatedVariables d data.incidence
  let tree := OperationTree.ofCuts data.incidence V (R.steps.map Prod.snd) 0
  let branch := OperationTree.branchOfCuts data.incidence V (R.steps.map Prod.snd) 0
  tree.IsCuttingSequence ∧ tree.subCases = 1 ∧
    branch.Legal (Proposition97Blueprint.initialState (d := d) data) ∧
    (branch.run (Proposition97Blueprint.initialState (d := d) data)).molecule = R.steps.map
      (fun sa => (CutComponent.remainderOf data.incidence sa.1).piece sa.2) ++
        CutMolecule.optional (CutComponent.remainderOf data.incidence R.remaining)

private theorem actual_run_program (data : MoleculeData) (d : ℕ)
    (R : data.incidence.proposition1217Run) (start : R.start = Finset.univ) :
    q97ActualPrimitivePortRunProgram data d R := by
  obtain ⟨cutting, one, legal, same⟩ := q1217_actual_run_operation
    (Definition73RealAssociatedVariables d data.incidence) R Set.univ
  rw [start] at legal same
  exact ⟨cutting, one, legal, congrArg OperationTree.State.molecule same⟩

/-- The same actual partial Run reader, exported for a native witness
consumer without repeating the operation algorithm. -/
theorem q97_actual_primitive_port_run_program (data : MoleculeData) (d : ℕ)
    (R : data.incidence.proposition1217Run) (start : R.start = Finset.univ) :
    q97ActualPrimitivePortRunProgram data d R :=
  actual_run_program data d R start

namespace Proposition97Qualified

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

private theorem actual_leaf_segment_constant
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    (word.target leaf.1).incidence.SegmentConstant
      (goodnessContext input word leaf).restriction := by
  intro state member first second same
  obtain ⟨_current, ⟨original, ⟨inSupport, _inLeaf⟩, rfl⟩, rfl⟩ := member
  have contact := q1218_actual_prefix_regularContact (word.trace leaf.1)
    input.presentations epsilon
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full original)
    inSupport.2 (word.trace leaf.1).target_wellFormed.definition73AtomBranchPresentationFamily
  have phases := (word.trace leaf.1).target_wellFormed.linePathWellFormed.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
      (word.trace leaf.1).target_wellFormed.definition73AtomBranchPresentationFamily epsilon _ contact same
  simpa only [stageMap, MeasurableEquiv.apply_symm_apply] using phases

/-- Real regular contacts supply the same actual leaf segment phases. -/
theorem q97_actual_leaf_segment_constant
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (word : Word source d) (leaf : Leaf word) :
    (word.target leaf.1).incidence.SegmentConstant
      (goodnessContext input word leaf).restriction :=
  actual_leaf_segment_constant input word leaf

/-- Execute each actual completed-layer fiber of the original non-NONE E
witness on the SAME existing prefix and target. The genuine source forests
and cluster caps feed the existing Choice13 algorithm once per queried
layer; native full/regular/noTwo and physical support are produced internally.
Both original Runs keep their actual cut-program lineage. -/
theorem q97_actual_primitive_port_word_retained_completed_choice13_execution
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source factorFamily d D.eps)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (constants : CombinationConstants) (word : Word source d) (old : Leaf word)
    (code : Fin (Fintype.card (q97PrimitivePortWitness source.molecule.data
      (q97PrimitivePortWitnessRhoThreshold source constants))))
    (parameters : MoleculeData.Definition320Parameters)
    (chosen : Finset (AtomLayer source.molecule.data.layers.bounds))
    (sourceCaps : ∀ layer ∈ chosen, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.recollisionCap : ℤ))
    (completed : (word.trace old.1).IsCompletedOriginalLayerRefinement rfl chosen.toList) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let witness := q97PrimitivePortWitnessAt source.molecule.data k code
    let leaf : Leaf (primitivePortWord input D constants word) :=
      ⟨.split code.castSucc old.1, old.2⟩
    let trace := word.trace old.1
    let N := word.target old.1
    let native := q97PrimitivePortRetainedOriginalFamily trace witness
    let ctx := goodnessContext input (primitivePortWord input D constants word) leaf
    let nativeD := q1218_actual_prefix_splittingData trace D
    native.card ≤ k ∧ k ≤ native.card + trace.stepCount ∧
    ∀ layer ∈ chosen,
      let layerFamily := native.filter fun pr =>
        N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer
      ctx.restriction = ∅ ∨ ∃ runs : ActualUniformOriginalChoice13Runs N
        (N.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
        nativeD ctx.restriction layerFamily parameters.recollisionCap,
        q97ActualPrimitivePortRunProgram N d runs.one ∧
          q97ActualPrimitivePortRunProgram N d runs.three := by
  intro k witness leaf trace N native ctx nativeD
  obtain ⟨_deletedCard, _deletedReader, upperCard, lowerCard, _restriction,
    evidence, apart, _physicalLayers, _layerPartition⟩ :=
    q97_actual_primitive_port_word_retained_original_family D input constants word old code
  have full : N.IsFull := trace.target_isFull input.full
  have regular : N.incidence.IsRegular := N.incidence.isRegular_of_isFull full
  have noTwo : N.incidence.NoTwoOvSegments := trace.noTwoOvSegments sourceNoTwo
  have constant : N.incidence.SegmentConstant ctx.restriction :=
    actual_leaf_segment_constant input (primitivePortWord input D constants word) leaf
  refine ⟨upperCard, lowerCard, ?_⟩
  intro layer present layerFamily
  let current : LabeledMolecule :=
    { data := N
      wellFormed := trace.target_wellFormed
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
  have selected : ∀ pr ∈ layerFamily, pr ∈ native := by
    intro pr member
    exact (Finset.mem_filter.mp member).1
  have onLayer : ∀ pr ∈ layerFamily,
      N.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer := by
    intro pr member
    exact (Finset.mem_filter.mp member).2
  have geometry : ∀ pr ∈ layerFamily,
      N.incidence.ActualUniformStrongPairPorts nativeD ctx.restriction pr.1 pr.2 ∧
      N.incidence.PrimitivePair N.layers pr.1 pr.2 := by
    intro pr member
    exact (evidence pr (selected pr member)).2
  have disjoint : ∀ pr ∈ layerFamily, ∀ other ∈ layerFamily, pr ≠ other →
      Disjoint (pairAtoms pr) (pairAtoms other) := by
    intro pr member other otherMember different
    exact apart pr (selected pr member) other (selected other otherMember) different
  rcases q1217_source_abc_uniform_completed_original_family_choice13_run
    source.molecule current sourceForests chosen sourceCaps trace completed layer present
    regular full noTwo nativeD ctx.restriction constant layerFamily onLayer geometry disjoint with
    empty | executed
  · exact Or.inl empty
  · obtain ⟨runs⟩ := executed
    exact Or.inr ⟨runs, actual_run_program N d runs.one runs.oneStart,
      actual_run_program N d runs.three runs.threeStart⟩

end Proposition97Qualified
end
end Boltzmann.HardSphere
