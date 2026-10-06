module

public import Boltzmann.Estimates.Prop97ActualLeafUniformStrongReflection
public import Boltzmann.Estimates.Prop97PrimitiveExceptionFamily
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflection

/-!
# The exact profile exception family on the original qualified leaf

Call the existing finished-profile family producer once on the same actual
prefix target, then map every pair by the retained original atom embedding.
Cardinality is the original profile-cell bad index count, without a new
dense-layer choice or a recomputation on the restricted original support.

The upstream finished-refinement input, the final list and the profile code
remain explicit. This does not construct their graft into the global word
or identify this bad index count with the original molecule's badCount.
Uniform ports hold on the exact profile preimage inside the original leaf.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Preserve the literal finite family and its exact exception count through
the SAME prefix. No original strong-pair or exception-budget premise is used. -/
theorem actual_leaf_primitive_exception_family_reflection_of_source_noTwo
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (word : Word source d) (leaf : Leaf word)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let nativeD := q1218_actual_prefix_splittingData (word.trace leaf.1) originalD
    ∀ (A : Finset N.incidence.Atom)
      (_convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
        Relation.TransGen N.incidence.Parent a c →
        Relation.TransGen N.incidence.Parent c b → c ∈ A),
    let F := generalCutOutputData N wf A true
    let atoms := generalCutOutputAtomEquiv N wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    let freeD := p1218_actual_output_splittingData N wf A true nativeD
    ∀ (mol : F.incidence.CutMolecule) (_sound : mol.Sound)
      (R : Set (Definition94Variables d F.incidence)) (gain : InitialGainSet F)
      (_finished : ∀ j X, List.get?Internal mol j = some X → X.IsThirtyThreeA →
        ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
          ¬ F.incidence.PrimitivePair F.layers n n' →
          InitialGainGoodness.Component.IsGood gain
            (GoodnessContext.mk freeD.eps R F.links F.layers) (mol.take j) X)
      (code : Fin (q1217ActualPrimitivePortCellSplitting F
        (generalCutOutputData_wellFormed N wf A true) mol d freeD.eps).numCases),
    let cell := q1217ActualPrimitivePortCell F
      (generalCutOutputData_wellFormed N wf A true) mol d freeD.eps R code
    let cellCtx : GoodnessContext d F.incidence := ⟨freeD.eps, cell, F.links, F.layers⟩
    let bad := q1217FinalBadIndices F gain cellCtx mol
    let nativeCell := (q1217ActualOutputState N wf A true d) ⁻¹' cell
    let embedding := (word.trace leaf.1).retainedAtomEmbedding
    let originalBase := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full '' (input.support ∩ originalCell input word leaf)
    let originalRestriction := originalBase ∩ (word.trace leaf.1).stateTransport ⁻¹' nativeCell
    ∃ pairs : Finset (Finset source.molecule.data.incidence.Atom),
      pairs = (bad.image (fun i : Fin mol.length => (List.get mol i).atoms.image decode)).image
        (fun pair => pair.image embedding) ∧
      pairs.card = bad.card ∧
      (∀ pair ∈ pairs, ∀ atom ∈ pair, atom ∈ A.image embedding) ∧
      (∀ first ∈ pairs, ∀ second ∈ pairs, first ≠ second → Disjoint first second) ∧
      ∀ pair ∈ pairs, ∃ n n', n ≠ n' ∧ pair = {n, n'} ∧
        source.molecule.data.incidence.PrimitivePair source.molecule.data.layers n n' ∧
        source.molecule.data.incidence.ActualUniformStrongPairPorts originalD
          originalRestriction n n' := by
  dsimp only
  intro A convex mol sound R gain finished code
  let N : MoleculeData := word.target leaf.1
  let wf : N.WellFormed := (word.trace leaf.1).target_wellFormed
  let nativeD : N.incidence.SplittingData d :=
    q1218_actual_prefix_splittingData (word.trace leaf.1) originalD
  let F : MoleculeData := generalCutOutputData N wf A true
  let freeD : F.incidence.SplittingData d :=
    p1218_actual_output_splittingData N wf A true nativeD
  let cell : Set (Definition94Variables d F.incidence) :=
    q1217ActualPrimitivePortCell F (generalCutOutputData_wellFormed N wf A true)
      mol d freeD.eps R code
  let nativeCell : Set (Definition94Variables d N.incidence) :=
    (q1217ActualOutputState N wf A true d) ⁻¹' cell
  let embedding : N.incidence.Atom ↪ source.molecule.data.incidence.Atom :=
    (word.trace leaf.1).retainedAtomEmbedding
  have full : N.IsFull := (word.trace leaf.1).target_isFull input.full
  have regular : N.incidence.IsRegular := N.incidence.isRegular_of_isFull full
  have noTwo : N.incidence.NoTwoOvSegments :=
    q1218_actual_prefix_noTwo (word.trace leaf.1) sourceNoTwo
  have produced :=
    q97_actual_primitive_exception_family N wf regular full noTwo A convex nativeD
      mol sound R gain finished code
  dsimp only at produced
  obtain ⟨nativePairs, identity, count, owned, apart, certified⟩ := produced
  let pairs := nativePairs.image (fun pair => pair.image embedding)
  have nativeEpsilon : nativeD.eps = epsilon :=
    (q1218_actual_prefix_splittingData_readers (word.trace leaf.1) originalD).1.trans
      originalEpsilon
  refine ⟨pairs, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun collection : Finset (Finset N.incidence.Atom) =>
      collection.image (fun pair => pair.image embedding)) identity
  · exact (Finset.card_image_of_injective nativePairs
      (Finset.image_injective embedding.injective)).trans count
  · intro pair member atom belongs
    obtain ⟨nativePair, nativeMember, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨nativeAtom, nativeBelongs, rfl⟩ := Finset.mem_image.mp belongs
    exact Finset.mem_image_of_mem embedding (owned nativePair nativeMember nativeAtom nativeBelongs)
  · intro first firstMem second secondMem different
    obtain ⟨nativeFirst, firstNativeMem, rfl⟩ := Finset.mem_image.mp firstMem
    obtain ⟨nativeSecond, secondNativeMem, rfl⟩ := Finset.mem_image.mp secondMem
    apply (Finset.disjoint_image embedding.injective).mpr
    apply apart nativeFirst firstNativeMem nativeSecond secondNativeMem
    intro equal
    exact different (congrArg (fun pair : Finset N.incidence.Atom => pair.image embedding) equal)
  · intro pair member
    obtain ⟨nativePair, nativeMember, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨n, n', different, carrier, primitive, uniform, _atState⟩ :=
      certified nativePair nativeMember
    have reflected := actual_leaf_primitive_uniform_strong_pair_reflection_on
      input word leaf originalD nativeD originalEpsilon nativeEpsilon nativeCell n n'
        primitive uniform
    refine ⟨embedding n, embedding n', ?_, ?_, reflected.1, reflected.2⟩
    · intro equal
      exact different (embedding.injective equal)
    · simp only [carrier, Finset.image_insert, Finset.image_singleton]


end
end Boltzmann.HardSphere.Proposition97Qualified
