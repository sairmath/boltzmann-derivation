module

public import Boltzmann.Estimates.Prop1217ActualSparseInitialChargeCount

/-!
# The same sparse cell transports charges to the actual refined output

Use the support-wide finite Ov refinement and the actual sparse witness
cell together. Either the initial old context already contains k good
positions, or every original raw good-or-33A charge is bounded by corrected
good positions plus the exact final bad indices of this SAME output.
This preserves the original support; it does not classify a bad pair as
uniformly close, and it does not replace raw and final bad counts by equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The actual wide-support refinement and sparse producer determine one
output and its final exception count, without an assumed charge budget. -/
theorem q1217_actual_sparse_refined_charge_dichotomy
    (source : MoleculeData) (wf : source.WellFormed)
    (regular : source.incidence.IsRegular) (full : source.IsFull)
    (forest : ∀ layer, source.ExactLayerClusterGraphIsForest wf layer)
    (A : Finset source.incidence.Atom) {d : ℕ} :
    let data := generalCutOutputData source wf A true
    ∀ (D : data.incidence.SplittingData d)
      (R : Set (Definition94Variables d data.incidence)) (gain : InitialGainSet data)
      (_phase : ∀ z ∈ R, ∀ e f,
        data.incidence.SameMaximalOvSegment e f → z.1 e = z.1 f)
      (_monotone : TimeMonotone data.incidence R)
      (T : data.incidence.proposition1217Tally) (_whole : T.start = Finset.univ),
    let ctx : GoodnessContext d data.incidence := ⟨D.eps, R, data.links, data.layers⟩
    ∀ (_links : ∀ p q : data.incidence.Port,
        D.initialLink (data.incidence.portEdge p) (data.incidence.portEdge q) →
        LinksEdges ctx.links (data.incidence.portEdge p) (data.incidence.portEdge q))
      (_layers : ∀ n : data.incidence.Atom, D.layer n = (ctx.layers.atomLayer n).val)
      (_shapes : ∀ sa ∈ T.steps,
        data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting D T k).numCases)
      (point : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (_member : point ∈ R)
      (_cell : ∀ z ∈ R, (q1217ActualSparseWitnessSplitting D T k).Part index z),
    ∃ tree : OperationTree data.incidence (Definition94Variables d data.incidence),
      tree.subCases ≤ 2 ^ Fintype.card data.incidence.Atom ∧
      ∀ branch : tree.Branch,
        let output := branch.run ⟨q1217TallyComponents T, R⟩
        let outputCtx : GoodnessContext d data.incidence := { ctx with restriction := output.restriction }
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧ output.molecule.Sound ∧ output.restriction ⊆ R ∧
        (∀ Y ∈ output.molecule, Y.IsElementary) ∧
        GoodnessContext.fourCount output.molecule = T.fourCount ∧
        (k ≤ ctx.goodCount (q1217TallyComponents T) ∨
          T.steps.countP (fun sa => decide
            (data.incidence.IsGoodPiece sa.1 sa.2
              (q1217_actual_tally_splittingData (q1217PhysicalStateData D point) T) ∨
              data.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ≤
            (q1217ActualRefinementGoodPositions gain ctx output).card +
              (q1217FinalBadIndices data gain outputCtx output.molecule).card) ∧
        (∀ (i : ℕ) (X : data.incidence.CutComponent),
          output.molecule[i]? = some X → X.IsThirtyThreeA →
          ∀ (n n' : data.incidence.Atom), X.atoms = {n, n'} → data.incidence.OvParent n n' →
            ¬ data.incidence.PrimitivePair ctx.layers n n' →
            InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take i) X) ∧
        (∃ kept : ℕ → ℕ, StrictMono kept ∧ ∀ (j : ℕ) (Y : data.incidence.CutComponent),
          (q1217TallyComponents T)[j]? = some Y →
          InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
            ∃ Z, output.molecule[kept j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain outputCtx (output.molecule.take (kept j)) Z) := by
  intro data D R gain phase monotone T whole ctx links layers shapes k index point member cell
  have wfData := generalCutOutputData_wellFormed source wf A true
  have regularData := generalCutOutputData_isRegular source wf A regular true
  have sparse := q1217_actual_sparse_initial_charge_dichotomy wfData.linePathWellFormed
    wfData.parentAcyclic regularData gain D T ctx rfl links layers shapes k index point member cell
  obtain ⟨tree, bound, outputs⟩ := q1217_actual_free_finite_ov_charge_refinement
    source wf regular full forest A D D.eps R gain phase monotone T whole
  refine ⟨tree, bound, ?_⟩
  intro branch
  have info := outputs branch
  refine ⟨info.1, info.2.1, info.2.2.1, info.2.2.2.1, info.2.2.2.2.1, ?_,
    info.2.2.2.2.2.2.1, info.2.2.2.2.2.2.2⟩
  exact sparse.elim Or.inl (fun captured => Or.inr
    (captured.trans (info.2.2.2.2.2.1.trans
      (q1217_actual_refinement_charge_count_bound gain ctx
        (branch.run ⟨q1217TallyComponents T, R⟩)))))

end
end Boltzmann.HardSphere
