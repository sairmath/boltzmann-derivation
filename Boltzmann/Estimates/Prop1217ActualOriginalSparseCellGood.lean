module

public import Boltzmann.Estimates.Prop1217ActualOriginalWitnessGood
public import Boltzmann.Estimates.Prop1217ActualSparseWitnessCells
public import Boltzmann.Molecule.Definition83GeneralCutOutputRegular

/-!
# Actual sparse cells carry genuine Definition 9.4 goodness

An occupied sparse slot names one fixed actual step and original witness.
On a nonempty cell this gives support-wide goodness in the actual output
context.  Original pre-deletion links and layers produce the metadata;
original current regularity produces output regularity.  Only the SAME
step's geometric shape exclusions remain to be supplied by its cutting.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Every occupied actual sparse-cell slot is a genuine support-wide
good component, with the actual links, layers, ports and earlier list. -/
theorem q1217_actual_original_sparse_cell_good
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (A : Finset target.incidence.Atom) (side : Bool) {d : ℕ} (D : source.incidence.SplittingData d)
    (originalLinks : ∀ e f : source.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ source.links.linkPairFinset)
    (originalLayers : ∀ n : source.incidence.Atom, D.layer n = (source.layers.atomLayer n).val)
    (regular : target.incidence.IsRegular)
    (T : (generalCutOutputData target trace.target_wellFormed A side).incidence.proposition1217Tally) :
    let data := generalCutOutputData target trace.target_wellFormed A side
    let actual := p1218_actual_output_splittingData target trace.target_wellFormed A side
      (q1218_actual_prefix_splittingData trace D)
    ∀ (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting actual T k).numCases)
      (slot : Fin k) (step : T.steps.toFinset) (w : q1217GoodWitness data.incidence),
      ((Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm index) slot = some (step, w) →
      ∀ i : ℕ, T.steps[i]? = some step.val →
      ¬ data.incidence.PieceIsThirtyThreeB step.val.1 step.val.2 →
      ¬ data.incidence.PieceIsFortyFour step.val.1 step.val.2 →
      {z | (q1217ActualSparseWitnessSplitting actual T k).Part index z}.Nonempty →
      let ctx : GoodnessContext d data.incidence := ⟨D.eps,
        {z | (q1217ActualSparseWitnessSplitting actual T k).Part index z}, data.links, data.layers⟩
      ctx.IsGood ((q1217TallyComponents T).take i)
        ((CutComponent.remainderOf data.incidence step.val.1).piece step.val.2) := by
  intro data actual k index slot step w selected i atIndex noB no44 nonempty ctx
  exact q1217_actual_original_uniform_witness_good trace A side D originalLinks originalLayers
    (generalCutOutputData_isRegular target trace.target_wellFormed A regular side) T
    {z | (q1217ActualSparseWitnessSplitting actual T k).Part index z} i step.val atIndex noB no44 w
    nonempty (q1217_actual_sparse_witness_cell_uniform actual T k index slot step w selected)

end Boltzmann.HardSphere
