module

public import Boltzmann.Estimates.Prop1217ActualPreOSparseFarSplitting

/-!
# Actual Definition9.4 counts on each original-domain support cell

Intersect the original pre-O classifier cell with the actual original
support, then take its image under the SAME prefix/native physical map.
Each decoded sparse witness is uniformly valid on that precise image.
Original raw-link and layer metadata yield genuine support-wide goodness
and its count bound. No larger substitute support or separately chosen
cutting is used. Nonemptiness is explicit; empty cells stay in the full
partition and have the separately proved zero original integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- Image of the precise original support cell under the SAME actual
prefix and native output-state reader. -/
noncomputable def q1217ActualPreOCellNativeSupport (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) (k : ℕ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (index : Fin (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).numCases) :
    Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData N.data N.wellFormed A true).incidence) :=
  (fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)) ''
    (support ∩ {state | (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).Part index state})

/-- The precise occupied original support cell supplies actual analytic
component counts and a gain at least as large as its sparse witness gain. -/
theorem q1217_actual_preO_cell_context_counts (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (lowest : N.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule N.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    {d : ℕ} (D : M.data.incidence.SplittingData d)
    (originalLinks : ∀ e f : M.data.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ M.data.links.linkPairFinset)
    (originalLayers : ∀ n : M.data.incidence.Atom, D.layer n = (M.data.layers.atomLayer n).val)
    (regular : N.data.incidence.IsRegular)
    (T : (generalCutOutputData N.data N.wellFormed A true).incidence.proposition1217Tally) :
    let data := generalCutOutputData N.data N.wellFormed A true
    (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
      data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) →
    ∀ (k : ℕ) (support : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
      (index : Fin (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).numCases)
      (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence),
      state ∈ support → (q1217ActualPreOSparseFarSplitting M N trace lowest A candidate D T k).Part index state →
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true
        (q1218_actual_prefix_splittingData trace D)
      let good := q1217ActualSparseWitnessSplitting nativeD T k
      let far := q1217ActualFarSplitting N lowest A candidate d D.eps
      let decoded := (Fintype.equivFin (Fin good.numCases × Fin far.numCases)).symm index
      let code := (Fintype.equivFin (q1217ActualSparseWitnessCode T k)).symm decoded.1
      let ctx : GoodnessContext d data.incidence := ⟨D.eps,
        q1217ActualPreOCellNativeSupport M N trace lowest A candidate D T k support index, data.links, data.layers⟩
      ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
        q1217SparseWitnessCount code ≤ ctx.goodCount (q1217TallyComponents T) ∧
        GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
        proposition1217Gain d (q1217SparseWitnessCount code) T.fourCount ≤
          proposition1217Gain d (ctx.goodCount (q1217TallyComponents T))
            (GoodnessContext.fourCount (q1217TallyComponents T)) := by
  intro data shapes k support index state member part nativeD good far decoded code ctx
  let wf := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have nativeRegular := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  obtain ⟨epsilon, links, layers⟩ :=
    q1217_actual_original_goodness_metadata trace A true D originalLinks originalLayers
  have inhabited : ctx.restriction.Nonempty :=
    ⟨q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state),
      state, ⟨member, part⟩, rfl⟩
  have uniform : ∀ z ∈ ctx.restriction, q1217SparseWitnessAdmissible nativeD T code z := by
    rintro z ⟨original, ⟨_, originalPart⟩, rfl⟩
    exact (q1217_actual_preO_sparse_far_part_spec M N trace lowest A candidate D T k
      index original originalPart).1
  have count := q1217_actual_sparse_count_le_context_good wf.linePathWellFormed wf.parentAcyclic
    nativeRegular nativeD T ctx epsilon.symm (fun p q => links _ _) layers shapes code inhabited uniform
  have four := q1217_actual_tally_context_four_count wf.linePathWellFormed wf.parentAcyclic nativeRegular T
  refine ⟨q1217_actual_tally_only_good_normal_bad wf.linePathWellFormed wf.parentAcyclic
    nativeRegular T ctx shapes, count, four, ?_⟩
  rw [four]
  have realCount : (q1217SparseWitnessCount code : ℝ) ≤
      (ctx.goodCount (q1217TallyComponents T) : ℝ) := by exact_mod_cast count
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left realCount
    (div_nonneg (upsilon_pos d).le (by norm_num))) _

end Boltzmann.HardSphere
