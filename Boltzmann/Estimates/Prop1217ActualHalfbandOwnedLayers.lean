module

public import Boltzmann.Estimates.Prop1217ActualCompletedUniformSparseRuns
public import Boltzmann.Molecule.Cutting.RefinedLayers

/-!
# Actual halfband owners in the original completed layer prefix

Definition 12.12 refines the cutoff layer and every lower physical layer.
The actual physical-source producers therefore select exactly the original
layers whose values are at most `one.val`, and retain the equality between
that original cutoff and the physical layer of their actual upper thin
layer. Membership in the actual thin interval gives the same inequality
for each atom's physical layer, including atoms in a zero thin fiber.

This produces the ownership input of the completed uniform sparse Runs
on that literal prefix. The specialization below calls their producer
once and retains its physical source intersections, certified tree, NEW
bad indices and both sparse charge cases. No selected-layer membership,
final exception budget or different choice of layers is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The actual thin interval lies in the original bounded layer prefix.
The physical-source equality of the upper layer and the original cutoff
is the only selection input. -/
theorem q1217_actual_halfband_owned_layers
    (M N : LabeledMolecule) (one : AtomLayer M.data.layers.bounds)
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    (lower upper : ThinLayer N.data.layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast trace.bounds_eq one) :
    ∀ a ∈ R.atomsThinIcc lower upper,
      ∃ layer ∈ (Finset.univ.filter
          (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
        N.data.layers.atomLayer a = AtomLayer.cast trace.bounds_eq layer := by
  intro a member
  let layer := AtomLayer.cast trace.bounds_eq.symm (N.data.layers.atomLayer a)
  have high := ((R.mem_atomsThinIcc lower upper a).mp member).2.2
  change (N.data.layers.atomLayer a).val < upper.layer.val ∨
    (N.data.layers.atomLayer a).val = upper.layer.val ∧ R.index a ≤ upper.index at high
  rw [cutoff] at high
  have present : layer ∈ (Finset.univ.filter
      (fun original : AtomLayer M.data.layers.bounds => original.val ≤ one.val)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, layer, AtomLayer.val_cast]
    simp only [AtomLayer.val_cast] at high
    omega
  refine ⟨layer, present, ?_⟩
  apply Subtype.ext
  simp only [layer, AtomLayer.val_cast]

/-- Apply the SAME completed uniform sparse producer to the actual
halfband and the unchanged original cutoff prefix. Its ownership field
is produced above, including the zero thin fibers; all other inputs and
all final branch conclusions remain those of the actual sparse producer. -/
theorem q1217_actual_halfband_completed_uniform_sparse_runs
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (completed : trace.IsCompletedOriginalLayerRefinement rfl
      (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)).toList)
    (regular : N.data.incidence.IsRegular) (full : N.data.IsFull)
    (noTwo : N.data.incidence.NoTwoOvSegments)
    (forest : ∀ layer, N.data.ExactLayerClusterGraphIsForest N.wellFormed layer)
    (refinement : N.data.layers.Refinement)
    (lower upper : ThinLayer N.data.layers.bounds)
    (cutoff : upper.layer = AtomLayer.cast trace.bounds_eq one)
    (convex : ∀ a ∈ refinement.atomsThinIcc lower upper,
      ∀ b ∈ refinement.atomsThinIcc lower upper, ∀ c,
        Relation.TransGen N.data.incidence.Parent a c →
        Relation.TransGen N.data.incidence.Parent c b →
          c ∈ refinement.atomsThinIcc lower upper)
    {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (lowest : N.data.layers.bounds.ellLo = 1)
    (highest : N.data.layers.bounds.ellHi ≤ L) :
    let chosen := Finset.univ.filter
      (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    let A := refinement.atomsThinIcc lower upper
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
    ∀ (_links : ∀ p q : F.incidence.Port,
        nativeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
          LinksEdges ctx.links (F.incidence.portEdge p) (F.incidence.portEdge q))
      (_layers : ∀ n : F.incidence.Atom, nativeD.layer n = (ctx.layers.atomLayer n).val)
      (_shapes : ∀ sa ∈ T.steps,
        F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (k : ℕ) (index : Fin (q1217ActualSparseWitnessSplitting nativeD T k).numCases)
      (point : Definition73AllEdgeRealAssociatedVariables d F.incidence)
      (_pointMember : point ∈ R)
      (_sparseCell : ∀ z ∈ R, (q1217ActualSparseWitnessSplitting nativeD T k).Part index z),
    ∃ tree : OperationTree F.incidence (Definition94Variables d F.incidence),
      tree.subCases ≤ 8 ^ Fintype.card F.incidence.Atom ∧
      OperationTree.P818.SplitCertified tree ∧
      ∀ branch : tree.Branch,
        let output := branch.run ⟨q1217TallyComponents T, R⟩
        let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
        let bad : Finset (Fin output.molecule.length) := q1217FinalBadIndices F gain outputCtx output.molecule
        let support := S ∩ reader ⁻¹' output.restriction
        let finalCorrected := (q1217ActualRefinementGoodPositions gain ctx output).card
        let initialCharge := (q1217ActualRefinementChargedPositions gain ctx
          ⟨q1217TallyComponents T, R⟩).card
        let rawUnion := T.steps.countP (fun sa => decide
          (F.incidence.IsGoodPiece sa.1 sa.2
            (q1217_actual_tally_splittingData (q1217PhysicalStateData nativeD point) T) ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
        branch.Legal ⟨q1217TallyComponents T, R⟩ ∧
        output.molecule.Sound ∧ output.restriction ⊆ R ∧ MeasurableSet output.restriction ∧
        (∀ Y : F.incidence.CutComponent, Y ∈ output.molecule → Y.IsElementary) ∧
        GoodnessContext.fourCount output.molecule = T.fourCount ∧
        (q1217ActualRefinementChargedPositions gain ctx ⟨q1217TallyComponents T, R⟩).card ≤
          (q1217ActualRefinementChargedPositions gain ctx output).card ∧
        support ⊆ S ∧ reader '' support ⊆ output.restriction ∧ reader '' support ⊆ R ∧
        (∃ position : ℕ → ℕ, StrictMono position ∧ ∀ (j : ℕ) (Y : F.incidence.CutComponent),
          (q1217TallyComponents T)[j]? = some Y →
          InitialGainGoodness.Component.IsGood gain ctx ((q1217TallyComponents T).take j) Y →
            ∃ Z : F.incidence.CutComponent, output.molecule[position j]? = some Z ∧
              InitialGainGoodness.Component.IsGood gain outputCtx
                (output.molecule.take (position j)) Z) ∧
        ctx.goodCount (q1217TallyComponents T) ≤ finalCorrected ∧
        finalCorrected ≤ outputCtx.goodCount output.molecule + gain.ends.card ∧
        ((k ≤ ctx.goodCount (q1217TallyComponents T) ∧ k ≤ finalCorrected ∧
          k ≤ outputCtx.goodCount output.molecule + gain.ends.card) ∨
          (rawUnion ≤ initialCharge ∧ rawUnion ≤ finalCorrected + bad.card ∧
            rawUnion ≤ outputCtx.goodCount output.molecule + gain.ends.card + bad.card)) ∧
        (support = ∅ ∨ bad.card = 0 ∨
          ∃ layer : AtomLayer M.data.layers.bounds, layer ∈ chosen ∧ ∃ family : Finset (N.data.incidence.Atom × N.data.incidence.Atom),
            bad.card ≤ L * family.card ∧
            (∀ pr : N.data.incidence.Atom × N.data.incidence.Atom, pr ∈ family → pr.1 ∈ A ∧ pr.2 ∈ A ∧
              N.data.layers.atomLayer pr.1 = AtomLayer.cast trace.bounds_eq layer ∧
              N.data.layers.atomLayer pr.2 = AtomLayer.cast trace.bounds_eq layer ∧
              N.data.incidence.PrimitivePair N.data.layers pr.1 pr.2 ∧
              N.data.incidence.ActualUniformStrongPairPorts D support pr.1 pr.2 ∧
              ∀ z ∈ support, N.data.incidence.definition124IsStronglyDegenerate N.data.layers
                (q1217PhysicalStateData D z) pr.1 pr.2) ∧
            (∀ pr : N.data.incidence.Atom × N.data.incidence.Atom, pr ∈ family → ∀ pr' : N.data.incidence.Atom × N.data.incidence.Atom, pr' ∈ family → pr ≠ pr' →
              Disjoint (pairAtoms pr) (pairAtoms pr')) ∧
            ∃ result : ActualUniformOriginalChoice13Runs N.data
              (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
              D support family parameters.recollisionCap,
              upsilon d ^ (2 : ℕ) /
                (8 * (upsilon d * ((parameters.recollisionCap : ℝ) + 1) + (d : ℝ)) * (L : ℝ)) *
                  (bad.card : ℝ) ≤
                max (upsilon d / 2 * (result.selected.card : ℝ))
                  (proposition1217Gain d
                    ((GoodnessContext.mk D.eps support N.data.links N.data.layers :
                      GoodnessContext d N.data.incidence).goodCount (result.three.steps.map
                        (fun sa : Finset N.data.incidence.Atom × Finset N.data.incidence.Atom =>
                          (CutComponent.remainderOf N.data.incidence sa.1).piece sa.2)))
                    result.three.fourCount)) := by
  intro chosen A F nativeD reader S constant R initialSource measurable gain phase monotone T whole ctx
    links layers shapes k index point pointMember sparseCell
  have ownedLayers : ∀ a ∈ A, ∃ layer : AtomLayer M.data.layers.bounds, layer ∈ chosen ∧
      N.data.layers.atomLayer a = AtomLayer.cast trace.bounds_eq layer :=
    q1217_actual_halfband_owned_layers M N one trace refinement lower upper cutoff
  exact q1217_actual_completed_uniform_sparse_runs M N member chosen trace completed regular full
    noTwo forest A convex ownedLayers D L lowest highest S constant R initialSource
    measurable gain phase monotone T whole links layers shapes k index point pointMember sparseCell

end
end Boltzmann.HardSphere
