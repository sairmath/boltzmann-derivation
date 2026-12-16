module

public import Boltzmann.Estimates.Prop97ActualNativePrimitivePortWitness
public import Boltzmann.Estimates.Prop97ActualPrimitivePortRetainedChoice13
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses

/-!
# One native E classification on the same actual completed prefix

The existing witness cells are pulled back through the actual prefix and
the original full chart. The Word keeps that prefix and target, and the
native witnesses use the original corrected-rho threshold. On a SOME cell
all kE owner pairs are already native, so the all-layer completed source
feeds the existing Choice13 executor without an original deletion debt.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

variable {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}

/-- The real original full-chart state after this literal prefix. -/
def actualNativePrimitivePortState
    (input : QualifiedSourceInput source factorFamily d epsilon)
    {target : MoleculeData} (trace : ODeletionPrefix source.molecule.data target) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence →
      Definition94Variables d target.incidence :=
  fun state => trace.stateTransport
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)

/-- Pull back the existing native first-hit cells, with original kappaE. -/
def actualNativePrimitivePortSplit
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) :
    OperationTree source.molecule.data.incidence
      (Definition73RealAssociatedVariables d source.molecule.data.incidence) :=
  .split (Fintype.card (q97PrimitivePortWitness target
    (q97PrimitivePortWitnessRhoThreshold source constants)) + 1)
    (fun code => actualNativePrimitivePortState input trace ⁻¹'
      q97PrimitivePortWitnessCell target (q1218_actual_prefix_splittingData trace D)
        (q97PrimitivePortWitnessRhoThreshold source constants) code)
    (fun _ => .leaf)

private theorem native_split_certified
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) :
    SplitCertified (actualNativePrimitivePortSplit input D constants target trace) := by
  refine ⟨?_, ?_, fun _ => True.intro⟩
  · intro state
    exact q97_primitive_port_witness_cell_partition target
      (q1218_actual_prefix_splittingData trace D)
      (q97PrimitivePortWitnessRhoThreshold source constants)
      (actualNativePrimitivePortState input trace state)
  · intro code
    exact (q97_primitive_port_witness_cell_measurable target
      (q1218_actual_prefix_splittingData trace D)
      (q97PrimitivePortWitnessRhoThreshold source constants) code).preimage
        ((trace.measurable_stateTransport (d := d)).comp
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).measurable)

/-- The actual native-only E Word: same original source, same target and
same completed prefix. Its target program is the literal leaf shell. -/
def actualNativePrimitivePortWord
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) : Word source d where
  preSplit := actualNativePrimitivePortSplit input D constants target trace
  preSplit_noCut := fun _ => True.intro
  preSplit_certified := native_split_certified input D constants target trace
  target _ := target
  trace _ := trace
  tree _ := OperationTree.leaf
  tree_certified _ := True.intro

/-- Codes identify the literal native E Word leaves. -/
def actualNativePrimitivePortLeafEquiv
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) :
    Leaf (actualNativePrimitivePortWord input D constants target trace) ≃
      Fin (Fintype.card (q97PrimitivePortWitness target
        (q97PrimitivePortWitnessRhoThreshold source constants)) + 1) where
  toFun leaf := match leaf.1 with | .split code .leaf => code
  invFun code := ⟨.split code .leaf, .leaf⟩
  left_inv leaf := by
    rcases leaf with ⟨first, second⟩
    cases first with
    | split code rest => cases rest; cases second; rfl
  right_inv _ := rfl

/-- The actual Word has precisely the native witness classifier's cases. -/
theorem actual_native_primitive_port_word_card
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) :
    Fintype.card (Leaf (actualNativePrimitivePortWord input D constants target trace)) =
      (q97PrimitivePortWitnessTree target (q1218_actual_prefix_splittingData trace D)
        (q97PrimitivePortWitnessRhoThreshold source constants)).subCases := by
  rw [q97_primitive_port_witness_tree_cases]
  exact (Fintype.card_congr (actualNativePrimitivePortLeafEquiv input D constants target trace)).trans
    (Fintype.card_fin _)

/-- Every actual physical leaf support lies in its native witness cell. -/
theorem actual_native_primitive_port_word_cell
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target)
    (code : Fin (Fintype.card (q97PrimitivePortWitness target
      (q97PrimitivePortWitnessRhoThreshold source constants)) + 1)) :
    let word := actualNativePrimitivePortWord input D constants target trace
    let leaf := (actualNativePrimitivePortLeafEquiv input D constants target trace).symm code
    (goodnessContext input word leaf).restriction ⊆
      q97PrimitivePortWitnessCell target (q1218_actual_prefix_splittingData trace D)
        (q97PrimitivePortWitnessRhoThreshold source constants) code := by
  intro word leaf
  rintro state ⟨current, ⟨original, ⟨_support, cell⟩, rfl⟩, rfl⟩
  have native : actualNativePrimitivePortState input trace original ∈
      q97PrimitivePortWitnessCell target (q1218_actual_prefix_splittingData trace D)
        (q97PrimitivePortWitnessRhoThreshold source constants) code := cell.1.1
  change
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) (trace.target_isFull input.full))
      (stageMap (d := d) trace input.full original) ∈
        q97PrimitivePortWitnessCell target (q1218_actual_prefix_splittingData trace D)
          (q97PrimitivePortWitnessRhoThreshold source constants) code
  exact
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (d := d) (trace.target_isFull input.full)).apply_symm_apply
        (actualNativePrimitivePortState input trace original)).symm ▸ native

/-- Actual native Word case count is paid by the one original E envelope. -/
theorem actual_native_primitive_port_word_cases_le_original
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (D : source.molecule.data.incidence.SplittingData d)
    (constants : CombinationConstants) (target : MoleculeData)
    (trace : ODeletionPrefix source.molecule.data target) :
    Fintype.card (Leaf (actualNativePrimitivePortWord input D constants target trace)) ≤
      (primitivePortOriginalSplit input D constants).subCases := by
  rw [actual_native_primitive_port_word_card]
  exact actual_native_primitive_port_witness_cases_le_original input D constants target trace

/-- All kE native owners are accounted once, and every physical-layer
fiber uses the same all-layer completed prefix's genuine Choice13 runs.
The point choosing each Run stays inside the actual native SOME cell.
No original endpoint-survival or count/gain budget is a premise. -/
theorem actual_native_primitive_port_word_completed_choice13_execution
    (D : source.molecule.data.incidence.SplittingData d)
    (input : QualifiedSourceInput source factorFamily d D.eps)
    (constants : CombinationConstants) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data)
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (parameters : MoleculeData.Definition320Parameters)
    (sourceCaps : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList)
    (code : Fin (Fintype.card (q97PrimitivePortWitness N.data
      (q97PrimitivePortWitnessRhoThreshold source constants)))) :
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    let nativeD := q1218_actual_prefix_splittingData trace D
    let witness := q97PrimitivePortWitnessAt N.data k code
    let word := actualNativePrimitivePortWord input D constants N.data trace
    let leaf := (actualNativePrimitivePortLeafEquiv input D constants N.data trace).symm code.castSucc
    let support := (goodnessContext input word leaf).restriction
    (q97PrimitivePortOriginalOwnerFamily N.data witness).card = k ∧
    (∑ layer : AtomLayer N.data.layers.bounds,
      (q97PrimitivePortOriginalLayerFamily N.data witness layer).card) = k ∧
    ∀ layer : AtomLayer N.data.layers.bounds,
      support = ∅ ∨ ∃ result : ActualUniformOriginalChoice13Runs N.data
        (N.data.layers.atomsAt layer) nativeD support
        (q97PrimitivePortOriginalLayerFamily N.data witness layer) parameters.recollisionCap,
          q97ActualPrimitivePortRunProgram N.data d result.one ∧
          q97ActualPrimitivePortRunProgram N.data d result.three := by
  intro k nativeD witness word leaf support
  obtain ⟨cardinal, recorded, _primitive, apart, _layers, total⟩ :=
    q97_primitive_port_owner_family_ledger N.data witness
  have inside : support ⊆ q97PrimitivePortWitnessCell N.data nativeD k code.castSucc :=
    actual_native_primitive_port_word_cell input D constants N.data trace code.castSucc
  have evidence : ∀ pr ∈ q97PrimitivePortOriginalOwnerFamily N.data witness,
      N.data.incidence.ActualUniformStrongPairPorts nativeD support pr.1 pr.2 ∧
        N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 := by
    intro pr member
    obtain ⟨i, rfl⟩ := recorded pr member
    have uniform := q97_primitive_port_witness_large_uniform N.data nativeD k code i
    exact ⟨uniform.2.restrict inside, uniform.1⟩
  have full := trace.target_isFull input.full
  have regular := N.data.incidence.isRegular_of_isFull full
  have noTwo := q1218_actual_prefix_noTwo trace sourceNoTwo
  have constant := q97_actual_leaf_segment_constant input word leaf
  refine ⟨cardinal, total, ?_⟩
  intro layer
  let originalLayer := AtomLayer.cast trace.bounds_eq.symm layer
  have same : AtomLayer.cast trace.bounds_eq originalLayer = layer := by
    apply Subtype.ext
    simp only [originalLayer, AtomLayer.val_cast]
  let family := q97PrimitivePortOriginalLayerFamily N.data witness layer
  have onLayer : ∀ pr ∈ family,
      N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq originalLayer := by
    intro pr member
    exact (Finset.mem_filter.mp member).2.trans same.symm
  have members : family ⊆ q97PrimitivePortOriginalOwnerFamily N.data witness :=
    Finset.filter_subset _ _
  have result := q1217_source_abc_uniform_completed_original_family_choice13_run
    source.molecule N sourceForests Finset.univ (fun ell _ cluster => sourceCaps ell cluster)
    trace completed originalLayer (Finset.mem_univ _) regular full noTwo nativeD support
    constant family onLayer (fun pr member => evidence pr (members member))
    (fun pr member other otherMember different =>
      apart pr (members member) other (members otherMember) different)
  rw [same] at result
  rcases result with empty | ⟨result⟩
  · exact Or.inl empty
  · obtain ⟨result⟩ := result
    exact Or.inr ⟨result,
      q97_actual_primitive_port_run_program N.data d result.one result.oneStart,
      q97_actual_primitive_port_run_program N.data d result.three result.threeStart⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
