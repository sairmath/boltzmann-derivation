module

public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflection
public import Boltzmann.Estimates.Prop97PrimitivePortWordPreSplit
public import Boltzmann.Estimates.Prop1217ActualInitialGainTransport
public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudget
public import Boltzmann.Estimates.Prop97ActualLeafExceptionFamilyReflectionSourceClauses

/-!
# The original NONE budget for the same finished profile

Keep the actual E word's old leaf, the actual free set, the inherited gain,
and the same finished CF list and profile.  The profile restriction lies in
the literal full free image, so a state on it has an original source witness
in the exact pulled-back restriction Q.  The old E code is read from this
very word; when it is NONE, its original cell pays the exact profile 33A
exception family.  No tally, refiner, phase or word is chosen again.

This pays only the profile exception count.  It does not bound Four/EMPTY
or identify the native exceptions with every assembled source component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The SAME original E code pays this finished profile's exception count.
Convexity is the actual geometric qualification of the chosen free set;
Sound, subset and finished are the outputs of that same CF branch.  Original
nonemptiness and containment in NONE are derived, rather than supplied. -/
theorem actual_profile_none_exception_budget_of_source_noTwo
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (constants : CombinationConstants) (baseWord : Word source d)
    (old : Leaf (primitivePortWord input originalD constants baseWord)) :
    let word := primitivePortWord input originalD constants baseWord
    let N := word.target old.1
    let wf : N.WellFormed := (word.trace old.1).target_wellFormed
    ∀ (A : Finset N.incidence.Atom)
      (_convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
        Relation.TransGen N.incidence.Parent a c →
        Relation.TransGen N.incidence.Parent c b → c ∈ A),
    let F := generalCutOutputData N wf A true
    let wfF : F.WellFormed := generalCutOutputData_wellFormed N wf A true
    let reader := q1217ActualOutputState N wf A true d
    let oldBase : Set (Definition94Variables d source.molecule.data.incidence) :=
      definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
        (input.support ∩ originalCell input word old)
    let fullImage : Set (Definition94Variables d F.incidence) :=
      (reader ∘ (word.trace old.1).stateTransport) '' oldBase
    let gain : InitialGainSet F :=
      q1217ActualOutputGain N wf A (inheritedGain word old) true
    ∀ (mol : F.incidence.CutMolecule) (_sound : mol.Sound)
      (Rref : Set (Definition94Variables d F.incidence)) (_subset : Rref ⊆ fullImage)
      (_finished : ∀ (j : ℕ) (X : F.incidence.CutComponent),
        List.get?Internal mol j = some X → X.IsThirtyThreeA →
        ∀ n n', X.atoms = {n, n'} → F.incidence.OvParent n n' →
          ¬ F.incidence.PrimitivePair F.layers n n' →
          InitialGainGoodness.Component.IsGood gain
            (GoodnessContext.mk epsilon Rref F.links F.layers) (mol.take j) X)
      (profile : Fin (q1217ActualPrimitivePortCellSplitting F wfF mol d epsilon).numCases),
    let cell := q1217ActualPrimitivePortCell F wfF mol d epsilon Rref profile
    let cellCtx : GoodnessContext d F.incidence := ⟨epsilon, cell, F.links, F.layers⟩
    let bad := q1217FinalBadIndices F gain cellCtx mol
    let Q : Set (Definition94Variables d source.molecule.data.incidence) :=
      oldBase ∩ (word.trace old.1).stateTransport ⁻¹' (reader ⁻¹' cell)
    primitivePortWordCode input originalD constants baseWord old =
        Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
          (q97PrimitivePortWitnessRhoThreshold source constants))) →
      cell.Nonempty → Q.Nonempty ∧
        (bad.card : ℝ) ≤ constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
  intro word N wf A convex F wfF reader oldBase fullImage gain mol sound Rref subset
    finished profile cell cellCtx bad Q none present
  have profileSubset : cell ⊆ Rref :=
    q1217_actual_primitive_port_cell_subset F wfF mol d epsilon Rref profile
  have originalPresent : Q.Nonempty := by
    obtain ⟨state, inCell⟩ := present
    obtain ⟨original, inBase, reads⟩ := subset (profileSubset inCell)
    refine ⟨original, inBase, ?_⟩
    change reader ((word.trace old.1).stateTransport original) ∈ cell
    change reader ((word.trace old.1).stateTransport original) = state at reads
    rw [reads]
    exact inCell
  have noneSubset : Q ⊆ q97PrimitivePortWitnessCell source.molecule.data originalD
      (q97PrimitivePortWitnessRhoThreshold source constants)
      (Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
        (q97PrimitivePortWitnessRhoThreshold source constants)))) := by
    intro state belongs
    have inCell := primitive_port_word_original_image_subset
      input originalD constants baseWord old belongs.1
    rw [none] at inCell
    exact inCell
  have nativeEpsilonRead :
      (p1218_actual_output_splittingData N wf A true
        (q1218_actual_prefix_splittingData (word.trace old.1) originalD)).eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  dsimp only [N, wf] at nativeEpsilonRead
  have profileCellRead :
      q1217ActualPrimitivePortCell F wfF mol d
        (p1218_actual_output_splittingData (word.target old.1)
          (word.trace old.1).target_wellFormed A true
          (q1218_actual_prefix_splittingData (word.trace old.1) originalD)).eps Rref profile =
        cell := by
    dsimp only [cell, q1217ActualPrimitivePortCell, q1217ActualPrimitivePortCellSplitting,
      Splitting.Part]
    rw [nativeEpsilonRead]
  dsimp only [F, wfF, N, wf] at profileCellRead
  have produced := actual_leaf_primitive_exception_family_reflection_of_source_noTwo
    input sourceNoTwo word old originalD originalEpsilon A convex
  dsimp only at produced
  obtain ⟨pairs, _identity, count, _owned, apart, certified⟩ :=
    produced mol sound Rref gain (by simpa only [nativeEpsilonRead] using finished) profile
  simp only [nativeEpsilonRead, profileCellRead] at count certified
  have paid := q97_primitive_port_witness_none_rho_budget source constants originalD Q
    noneSubset originalPresent pairs apart certified
  rw [count] at paid
  exact ⟨originalPresent, paid⟩


end
end Boltzmann.HardSphere.Proposition97Qualified
