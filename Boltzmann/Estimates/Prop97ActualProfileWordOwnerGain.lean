module

public import Boltzmann.Estimates.Prop97ActualProfileOwnerChoice13Gain
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCost
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217CompletedOriginalFamilyChoiceOneRunSourceClauses
public import Boltzmann.Estimates.Prop1217OriginalComponentChoiceOneTallySourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafFreeRefinementInputsSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses
public import Boltzmann.Estimates.Prop97PrimitivePortWitnessCaseCostSourceClauses

/-!
# Full-J gain on the literal actual Word leaf

The same leaf's inherited gain, physical cell and prefix determine the
entire native profile family. Original source forests/caps and actual
completion feed the existing full-family executor. All target full,
noTwo, segment-constant and epsilon readers are produced internally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Consume the actual retained profile certificate at this SAME Word leaf.
No target full/forest/count/gain or geometric success is a new premise:
the source clauses and the literal physical reader supply those facts. -/
theorem q97_actual_profile_word_leaf_full_owner_choice13_gain_of_completed
    {source : InitialGainMolecule} {factorFamily : Family} {d : ℕ} {epsilon : ℝ}
    {parameters : MoleculeData.Definition320Parameters}
    (sourceForests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (sourceCaps : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      ∀ cluster : source.molecule.data.ExactLayerCluster layer,
        source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
          (parameters.recollisionCap : ℤ))
    (input : QualifiedSourceInput source factorFamily d epsilon)
    (originalD : source.molecule.data.incidence.SplittingData d)
    (originalEpsilon : originalD.eps = epsilon)
    (word : Word source d) (leaf : Leaf word)
    (completed : (word.trace leaf.1).IsCompletedOriginalLayerRefinement rfl
      (Finset.univ : Finset (AtomLayer source.molecule.data.layers.bounds)).toList)
    (A : Finset (word.target leaf.1).incidence.Atom)
    (output : OperationTree.State
      (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence
      (Definition94Variables d
        (generalCutOutputData (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true).incidence))
    (owners : q97ActualProfileOwnerFamily (word.target leaf.1) (word.trace leaf.1).target_wellFormed A
      (q1218_actual_prefix_splittingData (word.trace leaf.1)
        (q97ActualFreeSparseSourceData source.molecule.data originalD)) epsilon
      (q1217ActualOutputGain (word.target leaf.1) (word.trace leaf.1).target_wellFormed A
        (inheritedGain word leaf) true) output)
    (image : q1217ActualOutputState (word.target leaf.1) (word.trace leaf.1).target_wellFormed A true d ''
      (goodnessContext input word leaf).restriction ⊆ output.restriction)
    (L : ℕ) (lowest : source.molecule.data.layers.bounds.ellLo = 1)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ L) :
    let N := word.target leaf.1
    let wf := (word.trace leaf.1).target_wellFormed
    let D := q1218_actual_prefix_splittingData (word.trace leaf.1)
      (q97ActualFreeSparseSourceData source.molecule.data originalD)
    let F := generalCutOutputData N wf A true
    let gain := q1217ActualOutputGain N wf A (inheritedGain word leaf) true
    let decode := fun a : F.incidence.Atom => (generalCutOutputAtomEquiv N wf A true a).val
    let bad := q1217FinalBadIndices F gain
      (⟨epsilon, output.restriction, F.links, F.layers⟩ : GoodnessContext d F.incidence) output.molecule
    D.eps = epsilon ∧
      ∃ family : Finset (N.incidence.Atom × N.incidence.Atom),
        family.card = bad.card ∧
        family.image pairAtoms = bad.image (fun i => (output.molecule[i.val]).atoms.image decode) ∧
        (∀ pr ∈ family, pr.1 ∈ A ∧ pr.2 ∈ A ∧
          N.layers.atomLayer pr.1 = N.layers.atomLayer pr.2 ∧
          N.incidence.PrimitivePair N.layers pr.1 pr.2 ∧
          N.incidence.ActualUniformStrongPairPorts D
            (goodnessContext input word leaf).restriction pr.1 pr.2) ∧
        (∀ pr ∈ family, ∀ other ∈ family, pr ≠ other →
          Disjoint (pairAtoms pr) (pairAtoms other)) ∧
        q97ActualUniformOwnerFamilyChoice13Gain N D (goodnessContext input word leaf).restriction
          family parameters.recollisionCap L := by
  intro N wf D F gain decode bad
  let trace := word.trace leaf.1
  let current : LabeledMolecule :=
    { data := N
      wellFormed := wf
      labels := ⟨trace.lineEquiv.symm.toEmbedding.trans source.molecule.labels.toEmbedding⟩ }
  have full : N.IsFull := trace.target_isFull input.full
  have noTwo : N.incidence.NoTwoOvSegments := q1218_actual_prefix_noTwo trace sourceNoTwo
  have constant : N.incidence.SegmentConstant (goodnessContext input word leaf).restriction :=
    q97_actual_leaf_segment_constant input word leaf
  have epsilonRead : D.eps = epsilon := by
    change originalD.eps = epsilon
    exact originalEpsilon
  exact ⟨epsilonRead, q97_actual_same_profile_owner_family_choice13_gain_of_completed
    source.molecule current trace sourceForests sourceCaps completed full noTwo A D epsilon epsilonRead
    gain output owners (goodnessContext input word leaf).restriction image constant L lowest highest⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
