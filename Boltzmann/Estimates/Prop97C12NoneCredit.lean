module

public import Boltzmann.Estimates.Prop97ActualProfileNoneExceptionBudget
public import Boltzmann.Estimates.Prop1217ActualRefinementChargeSurvival
public import Boltzmann.Estimates.Prop97ActualWordFreeSparseGoodReflection

/-!
# Reduction 1's credit on a NONE profile cell

Locked arXiv:2408.07818v3, Reduction 1 (printed p. 135): after Proposition
12.5 and Lemma 12.6, "each {33A} molecule must be good with at most
(C12*)⁻¹ ρ exceptions", the exceptions being the disjoint strongly
degenerate primitive pairs.

On the actual E pre-split word, at an old leaf whose original E code is
NONE, take the free output of the chosen convex set, a finished CF list on it
(Sound, inside the literal full free image, every non-primitive 33A good,
as produced by the Lemma 12.6 refiner) and one primitive-port profile cell.
A position is *charged* when its component is good or a 33A.  The published
charge bound splits the charged positions into good positions and the final
bad 33A indices on that cell; the published NONE budget bounds the latter by
`(C12*)⁻¹ ρ` with the corrected Definition 7.1 rho.  Hence

  #charged ≤ #good + (C12*)⁻¹ ρ.

This is the credit through which the Section 12 producers, which count
"good or 33A", are converted into genuinely good positions on the same cell.

## Nonclaims

No word, tally, refiner or profile is chosen here, and no Four/EMPTY,
(9.51) or Output field is asserted.  The binders of the published NONE
budget are reused verbatim; only the context restriction `R0`, which both
position sets override by the cell, is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq


/-- **Reduction 1's credit on a NONE profile cell.** On the same finished CF
list and profile cell as the published NONE budget, the positions charged as
"good or 33A" exceed the genuinely good positions by at most `(C12*)⁻¹ ρ`. -/
theorem c12_profile_none_charged_credit
    {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput source family d epsilon)
    (qualification : SourceQualification family source)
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
      (profile : Fin (q1217ActualPrimitivePortCellSplitting F wfF mol d epsilon).numCases)
      (R0 : Set (Definition94Variables d F.incidence))
      (s : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      (_same : s = ⟨mol, q1217ActualPrimitivePortCell F wfF mol d epsilon Rref profile⟩),
    let ctx : GoodnessContext d F.incidence := ⟨epsilon, R0, F.links, F.layers⟩
    primitivePortWordCode input originalD constants baseWord old =
        Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
          (q97PrimitivePortWitnessRhoThreshold source constants))) →
      s.restriction.Nonempty →
      ((q1217ActualRefinementChargedPositions gain ctx s).card : ℝ) ≤
        ((q1217ActualRefinementGoodPositions gain ctx s).card : ℝ) +
          constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
  intro word N wf A convex F wfF reader oldBase fullImage gain mol sound Rref subset finished
    profile R0 s same ctx none nonempty
  have cellNonempty : (q1217ActualPrimitivePortCell F wfF mol d epsilon Rref profile).Nonempty := by
    subst same
    exact nonempty
  have budget := (actual_profile_none_exception_budget input qualification originalD
    originalEpsilon constants baseWord old A convex mol sound Rref subset finished profile
    none cellNonempty).2
  have charge := q1217_actual_refinement_charge_count_bound gain ctx s
  have chargeReal : ((q1217ActualRefinementChargedPositions gain ctx s).card : ℝ) ≤
      ((q1217ActualRefinementGoodPositions gain ctx s).card : ℝ) +
        ((q1217FinalBadIndices F gain
          ({ ctx with restriction := s.restriction } : GoodnessContext d F.incidence)
          s.molecule).card : ℝ) := by
    exact_mod_cast charge
  have budgetReal : ((q1217FinalBadIndices F gain
      ({ ctx with restriction := s.restriction } : GoodnessContext d F.incidence)
      s.molecule).card : ℝ) ≤ constants.cTwelve⁻¹ * (source.definition71Rho : ℝ) := by
    subst same
    exact budget
  linarith

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **Reduction 1's credit on every NONE leaf of the actual sparse word.** On the
E pre-split word refined, at each old leaf, by the published free sparse
program on a convex free set: at every final leaf whose original E code is
NONE, the native positions charged as "good or 33A" exceed the genuinely good
components of the qualified final leaf by at most `(C12*)⁻¹ ρ`. The tally,
refiner and phases are exactly those of `actual_word_free_sparse_good_reflection`. -/
theorem c12_none_word_charged_credit
    (parameters : MoleculeData.Definition320Parameters)
    (member : QualifiedMember parameters family source)
    (input : QualifiedSourceInput source family d epsilon) (baseWord : Word source d)
    (D : source.molecule.data.incidence.SplittingData d) (epsilonRead : D.eps = epsilon)
    (constants : CombinationConstants)
    (selection : ∀ old : Leaf (primitivePortWord input D constants baseWord),
      Finset ((primitivePortWord input D constants baseWord).target old.1).incidence.Atom)
    (convex : ∀ old : Leaf (primitivePortWord input D constants baseWord),
      ∀ a ∈ selection old, ∀ b ∈ selection old, ∀ c,
        Relation.TransGen ((primitivePortWord input D constants baseWord).target old.1).incidence.Parent
          a c →
        Relation.TransGen ((primitivePortWord input D constants baseWord).target old.1).incidence.Parent
          c b → c ∈ selection old) :
    let word := primitivePortWord input D constants baseWord
    let N := fun old : Leaf word => word.target old.1
    let wf := fun old : Leaf word => (word.trace old.1).target_wellFormed
    let F := fun old : Leaf word => generalCutOutputData (N old) (wf old) (selection old) true
    let freeD := fun old : Leaf word => p1218_actual_output_splittingData
      (N old) (wf old) (selection old) true
      (q1218_actual_prefix_splittingData (word.trace old.1)
        (q97ActualFreeSparseSourceData source.molecule.data D))
    let R := fun old : Leaf word =>
      (q1217ActualOutputState (N old) (wf old) (selection old) true d ∘
        (word.trace old.1).stateTransport) ''
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full ''
          (input.support ∩ originalCell input word old))
    let gain := fun old : Leaf word => q1217ActualOutputGain
      (N old) (wf old) (selection old) (inheritedGain word old) true
    let k := q97PrimitivePortWitnessRhoThreshold source constants
    ∃ tally : ∀ old : Leaf word, (F old).incidence.proposition1217Tally,
    ∃ refiner : ∀ old : Leaf word,
      Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases →
        OperationTree (F old).incidence (Definition94Variables d (F old).incidence),
    ∃ phases : ∀ old : Leaf word, CutStaged d (.leaf (N old) (wf old)),
      let program := fun old : Leaf word => q1217RefinementTreeCompose
        (OperationTree.ofCuts (F old).incidence (Definition94Variables d (F old).incidence)
          ((tally old).steps.map Prod.snd) 0)
        (fun _ => OperationTree.split
          (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases
          (fun index : Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases =>
            {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state})
          (fun index : Fin (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).numCases =>
            q1217RefinementTreeCompose (refiner old index) (fun branch : (refiner old index).Branch =>
            let output : OperationTree.State (F old).incidence
                (Definition94Variables d (F old).incidence) := branch.run ⟨q1217TallyComponents (tally old),
              R old ∩ {state | (q1217ActualSparseWitnessSplitting (freeD old) (tally old) k).Part index state}⟩
            OperationTree.split
              (q1217ActualPrimitivePortCellSplitting (F old)
                (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                output.molecule d epsilon).numCases
              (fun profile : Fin (q1217ActualPrimitivePortCellSplitting (F old)
                  (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                  output.molecule d epsilon).numCases => {state | (q1217ActualPrimitivePortCellSplitting (F old)
                (generalCutOutputData_wellFormed (N old) (wf old) (selection old) true)
                output.molecule d epsilon).Part profile state}) (fun _ => .leaf))))
      let assembled := leafPhaseWord input word phases
      ∀ leaf : Leaf assembled,
        let old := leafPhaseWordBranchEquiv input word phases leaf.1
        let ctx : GoodnessContext d (F old).incidence :=
          ⟨epsilon, R old, (F old).links, (F old).layers⟩
        primitivePortWordCode input D constants baseWord old =
            Fin.last (Fintype.card (q97PrimitivePortWitness source.molecule.data
              (q97PrimitivePortWitnessRhoThreshold source constants))) →
        ∃ native : (program old).Branch,
          let initial : OperationTree.State (F old).incidence
              (Definition94Variables d (F old).incidence) :=
            ⟨CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ), R old⟩
          let output : OperationTree.State (F old).incidence
              (Definition94Variables d (F old).incidence) := native.run initial
          q1217ActualOutputState (N old) (wf old) (selection old) true d ''
              (goodnessContext input assembled leaf).restriction = output.restriction ∧
          (output.restriction.Nonempty →
            ((q1217ActualRefinementChargedPositions (gain old) ctx output).card : ℝ) ≤
              (goodComponentCount input assembled leaf : ℝ) +
                constants.cTwelve⁻¹ * (source.definition71Rho : ℝ)) := by
  intro word N wf F freeD R gain k
  obtain ⟨tally, refiner, phases, perOld, perLeaf⟩ :=
    actual_word_free_sparse_good_reflection parameters member input word D epsilonRead selection
      constants
  refine ⟨tally, refiner, phases, ?_⟩
  intro program assembled leaf old ctx none
  obtain ⟨native, _legal, _cells, _cutList, image, _transfer, goodBound, index, refined, profile,
    outputEq, _outputSub, _filled⟩ := perLeaf leaf
  refine ⟨native, image, ?_⟩
  intro nonempty
  obtain ⟨_start, _noB, _noFF, _four, perIndex, _cases, _sub, _subBound, _cert⟩ := perOld old
  obtain ⟨_refinerCases, _refinerCert, branchFacts⟩ := perIndex index
  obtain ⟨_branchLegal, sound, inside, _elementary, _fourEq, _chargedMono, finished, _positions⟩ :=
    branchFacts refined
  have credit := c12_profile_none_charged_credit input member.2 D epsilonRead constants baseWord old
    (selection old) (convex old) _ sound _ (inside.trans Set.inter_subset_left) finished profile
    (R old) _ outputEq none nonempty
  have goodReal : ((q1217ActualRefinementGoodPositions (gain old) ctx
      (native.run ⟨CutMolecule.optional (CutComponent.remainderOf (F old).incidence Finset.univ),
        R old⟩)).card : ℝ) ≤ (goodComponentCount input assembled leaf : ℝ) := by
    exact_mod_cast goodBound
  linarith


end

end Boltzmann.HardSphere.Proposition97Qualified
