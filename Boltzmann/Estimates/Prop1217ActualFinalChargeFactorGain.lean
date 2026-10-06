module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneChargeDensity
public import Boltzmann.Estimates.Prop1217ActualNearChargedTally
public import Boltzmann.Estimates.Prop1217ActualCompletedUniformSparseRuns
public import Boltzmann.Estimates.Prop1217OriginalExceptionNumericAbsorption

/-!
# Original half-none charge and one gain factor on the SAME final branch

The actual source OWN near/far/unary density is consumed on the already
selected near tally. The initial sparse cell, retained good positions and
charge survival reach the SAME final corrected-good and literal NEW bad
counts. The one actual free gain pays corrected good and retained unary;
the original gain is its exact free/fixed product, with fixed factor at
most one. The far OWN product is paid once.

The original component, boundary-loss, C4/C8 and rho producers then give
the final unabsorbed factor and the C12-small to C11 absorption. These are
scalar consumers of the completed uniform branch, not an integral bound
for the whole original physical test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem sparse_charge_gain_numeric
    (d rho raw corrected bad far unary next total initialFour finalFour : ℕ)
    (density : (rho : ℝ) / 2 ≤ 16 * (raw : ℝ) + 2 * far + unary + 2 * next + 4 * total)
    (sparse : rho ≤ corrected ∨ raw ≤ corrected + bad)
    (four : finalFour ≤ initialFour) :
    upsilon d / 64 * (rho : ℝ) - upsilon d / 16 * (next : ℝ) -
      upsilon d / 8 * (total : ℝ) - (d : ℝ) * (initialFour : ℝ) -
        upsilon d / 2 * (bad : ℝ) ≤
      proposition1217Gain d corrected finalFour +
        upsilon d / 2 * (unary : ℝ) + upsilon d * (far : ℝ) := by
  have uPositive := upsilon_pos d
  have fourReal : (finalFour : ℝ) ≤ initialFour := by exact_mod_cast four
  have cost := mul_le_mul_of_nonneg_left fourReal (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have rhoNonnegative : 0 ≤ upsilon d * (rho : ℝ) :=
    mul_nonneg uPositive.le (Nat.cast_nonneg _)
  have unaryNonnegative : 0 ≤ upsilon d * (unary : ℝ) :=
    mul_nonneg uPositive.le (Nat.cast_nonneg _)
  have farNonnegative : 0 ≤ upsilon d * (far : ℝ) :=
    mul_nonneg uPositive.le (Nat.cast_nonneg _)
  have nextNonnegative : 0 ≤ upsilon d * (next : ℝ) :=
    mul_nonneg uPositive.le (Nat.cast_nonneg _)
  have totalNonnegative : 0 ≤ upsilon d * (total : ℝ) :=
    mul_nonneg uPositive.le (Nat.cast_nonneg _)
  have badNonnegative : 0 ≤ upsilon d * (bad : ℝ) :=
    mul_nonneg uPositive.le (Nat.cast_nonneg _)
  dsimp only [proposition1217Gain]
  rcases sparse with many | captured
  · have realMany : (rho : ℝ) ≤ corrected := by exact_mod_cast many
    have weighted := mul_le_mul_of_nonneg_left realMany
      (show 0 ≤ upsilon d / 2 by positivity)
    nlinarith
  · have realCaptured : (raw : ℝ) ≤ (corrected : ℝ) + bad := by exact_mod_cast captured
    have weighted := mul_le_mul_of_nonneg_left realCaptured
      (show 0 ≤ upsilon d / 2 by positivity)
    have scaled := mul_le_mul_of_nonneg_left density
      (show 0 ≤ upsilon d / 32 by positivity)
    nlinarith

private theorem decorated_prefix_reduction
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data) (K : LayerSelectionConstants)
    (reduction : q1213OriginalReduction M K) : q1213OriginalReduction N K := by
  have forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer :=
    fun layer => member.2.2.2.2.2.1.1 layer
  constructor
  · rw [q1213_actual_prefix_root_count trace, q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.root_card_le
  · rw [q1213_actual_prefix_total_recollisions_eq M N trace forests,
      q1213_actual_prefix_original_rho M N trace forests]
    exact reduction.recollisions_le

/-- The actual source density and initial sparse cell pay this already
selected final output. The literal NEW bad indices are charged; the
original G is split exactly and only its ONE free factor is consumed. -/
theorem q1217_actual_final_charge_unabsorbed_factor
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (regular : N.data.incidence.IsRegular)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) →
      InitialLinkBoundaryConvention) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let near := q1217ActualSupportedNearEdges N lowest A closed candidate entry D
    let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let unary := (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card
    let next := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain trace gain) true
    let fixedGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain trace gain) false
    ∀ (T : F.incidence.proposition1217Tally)
      (_shapes : ∀ sa ∈ T.steps,
        F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_nearCount : near.card ≤ 8 * T.steps.countP (fun sa => decide
        (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2)))
      (_fourBudget : T.fourCount ≤
        N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU))
      (restriction : Set (Definition94Variables d F.incidence)),
    let ctx : GoodnessContext d F.incidence := ⟨D.eps, restriction, F.links, F.layers⟩
    ∀ (_links : ∀ p q : F.incidence.Port,
        nativeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
          LinksEdges ctx.links (F.incidence.portEdge p) (F.incidence.portEdge q))
      (_layers : ∀ n : F.incidence.Atom, nativeD.layer n = (ctx.layers.atomLayer n).val)
      (index : Fin (q1217ActualSparseWitnessSplitting nativeD T lower.rhoThird).numCases)
      (_pointMember : ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t) ∈ restriction)
      (_cell : ∀ z ∈ restriction,
        (q1217ActualSparseWitnessSplitting nativeD T lower.rhoThird).Part index z)
      (output : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      (_sound : output.molecule.Sound)
      (_charge : (q1217ActualRefinementChargedPositions freeGain ctx
        ⟨q1217TallyComponents T, restriction⟩).card ≤
          (q1217ActualRefinementChargedPositions freeGain ctx output).card)
      (_kept : ∃ position : ℕ → ℕ, StrictMono position ∧ ∀ (j : ℕ) (X : F.incidence.CutComponent),
        (q1217TallyComponents T)[j]? = some X →
        InitialGainGoodness.Component.IsGood freeGain ctx ((q1217TallyComponents T).take j) X →
          ∃ Z : F.incidence.CutComponent, output.molecule[position j]? = some Z ∧
            InitialGainGoodness.Component.IsGood freeGain
              ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
              (output.molecule.take (position j)) Z)
      (_four : GoodnessContext.fourCount output.molecule ≤ T.fourCount),
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    let corrected := (q1217ActualRefinementGoodPositions freeGain ctx output).card
    let bad : Finset (Fin output.molecule.length) := q1217FinalBadIndices F freeGain outputCtx output.molecule
    let rawUnion := T.steps.countP (fun sa => decide
      (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
        F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
    let factor := Real.rpow D.eps
      (proposition1217Gain d (outputCtx.goodCount output.molecule)
        (GoodnessContext.fourCount output.molecule)) *
          (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary)
    GoodnessContext.fourCount output.molecule ≤ T.fourCount ∧
    GoodnessContext.fourCount output.molecule ≤
      N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
    corrected ≤ outputCtx.goodCount output.molecule + freeGain.ends.card ∧
    (lower.rhoThird ≤ corrected ∨ rawUnion ≤ corrected + bad.card) ∧
    gain.factor d D.eps = freeGain.factor d D.eps * fixedGain.factor d D.eps ∧
    fixedGain.factor d D.eps ≤ 1 ∧
    upsilon d / 64 * (lower.rhoThird : ℝ) - upsilon d / 16 * (next : ℝ) -
      upsilon d / 8 * (total : ℝ) - (d : ℝ) * (T.fourCount : ℝ) -
        upsilon d / 2 * (bad.card : ℝ) ≤
      proposition1217Gain d corrected (GoodnessContext.fourCount output.molecule) +
        upsilon d / 2 * (unary : ℝ) + upsilon d * (far.card : ℝ) ∧
    factor ≤ Real.rpow D.eps
      (upsilon d / 64 * (lower.rhoThird : ℝ) - upsilon d / 16 * (next : ℝ) -
        upsilon d / 8 * (total : ℝ) - (d : ℝ) * (T.fourCount : ℝ) -
          upsilon d / 2 * (bad.card : ℝ)) := by
  intro lowest Y A closed F atoms nativeY view entry near far unary next total nativeD
    freeGain fixedGain T shapes nearCount fourBudget restriction ctx links layers index
    pointMember cell output sound charge kept four outputCtx corrected bad rawUnion factor
  have wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  obtain ⟨_, correctedCount, sparse⟩ := q1217_actual_same_branch_sparse_budget
    wfF regularF freeGain nativeD T ctx rfl links layers shapes lower.rhoThird index
      ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t)
        pointMember cell output sound charge kept
  have finalSparse : lower.rhoThird ≤ corrected ∨ rawUnion ≤ corrected + bad.card := by
    rcases sparse with many | captured
    · exact Or.inl many.2.1
    · apply Or.inr
      convert captured.2.1 using 1
      simp only [F, rawUnion, q1217_physical_state_data_self]
      congr 1
  have density := (q1217_initialGain_actual_half_none_charge_density M N gain member trace
    chosen budget R empty cap ordered sel lower absent five candidate D).2
  have realNear : (near.card : ℝ) ≤ 8 * (rawUnion : ℝ) := by exact_mod_cast nearCount
  have count : (lower.rhoThird : ℝ) / 2 ≤
      16 * (rawUnion : ℝ) + 2 * far.card + unary + 2 * next + 4 * total := by
    change (lower.rhoThird : ℝ) / 2 ≤
      2 * ((near.card : ℝ) + far.card) + unary + 2 * next + 4 * total at density
    linarith
  have exponent := sparse_charge_gain_numeric d lower.rhoThird rawUnion corrected bad.card
    far.card unary next total T.fourCount (GoodnessContext.fourCount output.molecule)
      count finalSparse four
  have partition : gain.factor d D.eps =
      freeGain.factor d D.eps * fixedGain.factor d D.eps := by
    rw [← q1218_actual_initialGain_factor trace gain d D.eps]
    exact q1217_actual_output_gain_factor_partition N.data N.wellFormed A
      (q1218ActualInitialGain trace gain) d D.eps
  have fixedSmall : fixedGain.factor d D.eps ≤ 1 := fixedGain.factor_le_one d D.eps_pos small
  have originalFree : gain.factor d D.eps ≤ freeGain.factor d D.eps := by
    rw [partition]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left fixedSmall
      (freeGain.factor_pos d D.eps_pos).le
  have oneGain := (q1217_actual_same_branch_sparse_single_gain ⟨M, gain⟩ N trace
    lowest empty ordered sel ctx output sound D.eps_pos small).2
  have productNonnegative : 0 ≤
      q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary := by
    unfold q1217ActualFreeEffectiveProduct
    exact Finset.prod_nonneg fun edge _ =>
      (initialLinkRelaxedFactor_pos (boundary edge.val.val) D.eps_pos).le
  have farPayment := q1217_actual_free_effective_far_payment N lowest A closed candidate D small boundary
  have farPower : initialLinkFarFactor d D.eps ^ far.card =
      Real.rpow D.eps (upsilon d * (far.card : ℝ)) := by
    change (Real.rpow D.eps (upsilon d)) ^ far.card = _
    exact (Real.rpow_mul_natCast D.eps_pos.le _ _).symm
  refine ⟨four, four.trans fourBudget, correctedCount, finalSparse, partition, fixedSmall,
    exponent, ?_⟩
  calc
    factor = (Real.rpow D.eps
        (proposition1217Gain d (outputCtx.goodCount output.molecule)
          (GoodnessContext.fourCount output.molecule)) * gain.factor d D.eps) *
            q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary := by
      dsimp only [factor]
      ring
    _ ≤ (Real.rpow D.eps
        (proposition1217Gain d (outputCtx.goodCount output.molecule)
          (GoodnessContext.fourCount output.molecule)) * freeGain.factor d D.eps) *
            q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left originalFree (Real.rpow_nonneg D.eps_pos.le _))
          productNonnegative
    _ ≤ Real.rpow D.eps
        (proposition1217Gain d corrected (GoodnessContext.fourCount output.molecule) +
          upsilon d / 2 * (unary : ℝ)) *
            q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary :=
      mul_le_mul_of_nonneg_right oneGain productNonnegative
    _ ≤ Real.rpow D.eps
        (proposition1217Gain d corrected (GoodnessContext.fourCount output.molecule) +
          upsilon d / 2 * (unary : ℝ)) * initialLinkFarFactor d D.eps ^ far.card :=
      mul_le_mul_of_nonneg_left farPayment (Real.rpow_nonneg D.eps_pos.le _)
    _ = Real.rpow D.eps
        (proposition1217Gain d corrected (GoodnessContext.fourCount output.molecule) +
          upsilon d / 2 * (unary : ℝ) + upsilon d * (far.card : ℝ)) := by
      rw [farPower]
      exact (Real.rpow_add D.eps_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge D.eps_pos small exponent

/-- Absorb the original boundary loss and component Four budget on this
SAME final output. Its literal NEW bad count is kept in the unabsorbed
factor. On the actual C12-small case the original C11 factor follows,
using original rho and the ONE original gain factor. -/
theorem q1217_actual_final_charge_original_factor_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (trace : ODeletionPrefix M.data N.data)
    (chosen : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
        (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (regular : N.data.incidence.IsRegular)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (small : D.eps ≤ 1)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) →
      InitialLinkBoundaryConvention)
    (zeroClosed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber
          (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (six : 32 ≤ K.cSix) (reduction : q1213OriginalReduction M K)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (cTwo cThree cFour : ℝ) (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ)) (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)) ≤ cTwo)
    (cEight : ℝ) (eightOrder : K.cFive ≤ cEight)
    (scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation
      (q1213BoundaryLines N sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let F := generalCutOutputData N.data N.wellFormed A true
    let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let near := q1217ActualSupportedNearEdges N lowest A closed candidate entry D
    let _far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate D
    let _unary := (q1217HalfGainOnlyRetained ⟨M, gain⟩ N trace sel).card
    let _next := q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1)
    let _total := layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    let freeGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain trace gain) true
    let fixedGain := q1217ActualOutputGain N.data N.wellFormed A
      (q1218ActualInitialGain trace gain) false
    ∀ (T : F.incidence.proposition1217Tally)
      (_shapes : ∀ sa ∈ T.steps,
        F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
        F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThreeA sa.1 sa.2)
      (_nearCount : near.card ≤ 8 * T.steps.countP (fun sa => decide
        (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2)))
      (_fourBudget : T.fourCount ≤
        N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU))
      (restriction : Set (Definition94Variables d F.incidence)),
    let ctx : GoodnessContext d F.incidence := ⟨D.eps, restriction, F.links, F.layers⟩
    ∀ (_links : ∀ p q : F.incidence.Port,
        nativeD.initialLink (F.incidence.portEdge p) (F.incidence.portEdge q) →
          LinksEdges ctx.links (F.incidence.portEdge p) (F.incidence.portEdge q))
      (_layers : ∀ n : F.incidence.Atom, nativeD.layer n = (ctx.layers.atomLayer n).val)
      (index : Fin (q1217ActualSparseWitnessSplitting nativeD T lower.rhoThird).numCases)
      (_pointMember : ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t) ∈ restriction)
      (_cell : ∀ z ∈ restriction,
        (q1217ActualSparseWitnessSplitting nativeD T lower.rhoThird).Part index z)
      (output : OperationTree.State F.incidence (Definition94Variables d F.incidence))
      (_sound : output.molecule.Sound)
      (_charge : (q1217ActualRefinementChargedPositions freeGain ctx
        ⟨q1217TallyComponents T, restriction⟩).card ≤
          (q1217ActualRefinementChargedPositions freeGain ctx output).card)
      (_kept : ∃ position : ℕ → ℕ, StrictMono position ∧ ∀ (j : ℕ) (X : F.incidence.CutComponent),
        (q1217TallyComponents T)[j]? = some X →
        InitialGainGoodness.Component.IsGood freeGain ctx ((q1217TallyComponents T).take j) X →
          ∃ Z : F.incidence.CutComponent, output.molecule[position j]? = some Z ∧
            InitialGainGoodness.Component.IsGood freeGain
              ({ ctx with restriction := output.restriction } : GoodnessContext d F.incidence)
              (output.molecule.take (position j)) Z)
      (_four : GoodnessContext.fourCount output.molecule ≤ T.fourCount),
    let outputCtx : GoodnessContext d F.incidence := { ctx with restriction := output.restriction }
    let corrected := (q1217ActualRefinementGoodPositions freeGain ctx output).card
    let bad : Finset (Fin output.molecule.length) := q1217FinalBadIndices F freeGain outputCtx output.molecule
    let rawUnion := T.steps.countP (fun sa => decide
      (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
        F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
    let factor := Real.rpow D.eps
      (proposition1217Gain d (outputCtx.goodCount output.molecule)
        (GoodnessContext.fourCount output.molecule)) *
          (gain.factor d D.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D boundary)
    GoodnessContext.fourCount output.molecule ≤ T.fourCount ∧
    corrected ≤ outputCtx.goodCount output.molecule + freeGain.ends.card ∧
    (lower.rhoThird ≤ corrected ∨ rawUnion ≤ corrected + bad.card) ∧
    gain.factor d D.eps = freeGain.factor d D.eps * fixedGain.factor d D.eps ∧
    fixedGain.factor d D.eps ≤ 1 ∧
    (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
    (GoodnessContext.fourCount output.molecule : ℝ) ≤
      100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
    cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) ∧
    factor ≤ Real.rpow D.eps
      (cFour⁻¹ * (lower.rhoThird : ℝ) - upsilon d / 2 * (bad.card : ℝ)) ∧
    factor ≤ Real.rpow D.eps
      ((((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ * (M.definition71Rho : ℝ) -
        upsilon d / 2 * (bad.card : ℝ)) ∧
    ((bad.card : ℝ) ≤ ((((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ *
      (M.definition71Rho : ℝ) →
        factor ≤ Real.rpow D.eps
          ((((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ * (M.definition71Rho : ℝ))) := by
  intro lowest Y A closed F atoms nativeY view entry near far unary next total nativeD
    freeGain fixedGain T shapes nearCount fourBudget restriction ctx links layers index
    pointMember cell output sound charge kept four outputCtx corrected bad rawUnion factor
  obtain ⟨fourSame, _componentsFinal, correctedCount, finalSparse, partition, fixedSmall,
    _unabsorbedNumeric, unabsorbed⟩ := q1217_actual_final_charge_unabsorbed_factor
      M N gain member trace chosen budget R empty cap ordered sel lower absent five candidate
        regular D small boundary T shapes nearCount fourBudget restriction links layers index
          pointMember cell output sound charge kept four
  have components := q1213_initialGain_actual_half_none_four_budget M N gain member trace
    chosen budget R empty cap ordered zeroClosed positive zero sel lower absent
      (by linarith) reduction L layerCap thin hierarchy
  have castBudget : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) : ℝ) := by
    exact_mod_cast fourBudget
  have nonnegative : 0 ≤ K.cFive⁻¹ * (lower.rhoThird : ℝ) :=
    mul_nonneg (LayerSelectionConstants.inv_nonneg_of_one_le K.one_le_cFive)
      (Nat.cast_nonneg _)
  have numeric : (T.fourCount : ℝ) ≤
      100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) := by linarith
  have finalFourReal : (GoodnessContext.fourCount output.molecule : ℝ) ≤ T.fourCount := by
    exact_mod_cast fourSame
  have finalNumeric := finalFourReal.trans numeric
  have sourceReduction := decorated_prefix_reduction M N gain member trace K reduction
  have nativeCap : N.data.layers.bounds.ellHi ≤ L := by
    rw [← trace.bounds_eq]
    exact layerCap
  have loss := q1217_half_none_exception_loss_quarter sel lower absent six
    sourceReduction L nativeCap thin
  have scaledLoss := mul_le_mul_of_nonneg_left loss
    (show 0 ≤ upsilon d / 32 from div_nonneg (upsilon_pos d).le (by norm_num))
  have cost := mul_le_mul_of_nonneg_left numeric (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have coefficient : cFour⁻¹ ≤ upsilon d / 128 - 100 * (d : ℝ) * K.cFive⁻¹ := by
    rw [fivePower, fourPower, threePower]
    exact q1217_half_none_constants_original_powers d large
  have scaledCoefficient := mul_le_mul_of_nonneg_right coefficient
    (Nat.cast_nonneg lower.rhoThird)
  have absorbed : cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 64 * (lower.rhoThird : ℝ) - upsilon d / 16 * (next : ℝ) -
        upsilon d / 8 * (total : ℝ) - (d : ℝ) * (T.fourCount : ℝ) := by
    change cFour⁻¹ * (lower.rhoThird : ℝ) ≤
      upsilon d / 64 * (lower.rhoThird : ℝ) -
        upsilon d / 16 *
          (q1213BoundaryUShift N R sel.boundary sel.layerOne (sel.thinIndex + 1) : ℝ) -
        upsilon d / 8 *
          (layerSelectionTotalRecollisions N.data.layers N.wellFormed.bondOrientation : ℝ) -
        (d : ℝ) * (T.fourCount : ℝ)
    nlinarith
  have factorFour := unabsorbed.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small
    (sub_le_sub_right absorbed (upsilon d / 2 * (bad.card : ℝ))))
  have selectedScale := (q1213_half_scale_uniform lowest L nativeCap sel lower).trans scale
  have density : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) := by
    have scalePositive : 0 < 4 * K.cSeven ^ q1213BoundaryIndex sel.boundary *
        K.cSix ^ sel.thinIndex * K.cFive ^ lower.exponent := by
      have sevenPositive := zero_lt_one.trans_le K.one_le_cSeven
      have sixPositive := zero_lt_one.trans_le K.one_le_cSix
      have fivePositive := zero_lt_one.trans_le K.one_le_cFive
      positivity
    have eightPositive : 0 < cEight := scalePositive.trans_le selectedScale
    have originalDensity := q1213_half_original_density lower (by linarith)
    rw [q1213_actual_prefix_original_rho M N trace
      (fun layer => member.2.2.2.2.2.1.1 layer)] at originalDensity
    have enlarged := originalDensity.trans
      (mul_le_mul_of_nonneg_right selectedScale (Nat.cast_nonneg lower.rhoThird))
    calc
      _ ≤ cEight⁻¹ * (cEight * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]
  have twoTwo : 2 ≤ cTwo := (le_max_left _ _).trans large
  have twoOne : 1 ≤ cTwo := le_trans (by norm_num) twoTwo
  have threeOne : 1 ≤ cThree := by
    rw [threePower]
    exact one_le_pow₀ twoOne
  have fourOne : 1 ≤ cFour := by
    rw [fourPower]
    exact one_le_pow₀ threeOne
  have twoThree : cTwo ≤ cThree := by
    rw [threePower]
    exact le_self_pow₀ twoOne (by norm_num)
  have threeFour : cThree ≤ cFour := by
    rw [fourPower]
    exact le_self_pow₀ threeOne (by norm_num)
  have fourFive : cFour ≤ K.cFive := by
    rw [fivePower]
    exact le_self_pow₀ fourOne (by norm_num)
  have fourEight := fourFive.trans eightOrder
  have eightTwo : 2 ≤ cEight := twoTwo.trans (twoThree.trans (threeFour.trans fourEight))
  have constant := q1217_original_small_exception_constants d cFour cEight
    fourOne fourEight eightTwo
  dsimp only at constant
  have uPositive := upsilon_pos d
  have eightPositive : 0 < cEight := by linarith
  have penaltyNonnegative : 0 ≤ upsilon d / 2 *
      ((((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ := by positivity
  have finalCoefficient : (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ ≤
      cFour⁻¹ * cEight⁻¹ := by linarith
  have weighted := mul_le_mul_of_nonneg_right finalCoefficient
    (Nat.cast_nonneg M.definition71Rho)
  have retained := mul_le_mul_of_nonneg_left density
    (inv_nonneg.mpr (zero_le_one.trans fourOne))
  have originalExponent : (((cEight ^ (100 : ℕ)) ^ (100 : ℕ)) ^ (100 : ℕ))⁻¹ * (M.definition71Rho : ℝ) ≤
      cFour⁻¹ * (lower.rhoThird : ℝ) := by
    apply le_trans ?_ retained
    simpa only [mul_assoc] using weighted
  have factorOriginal := factorFour.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small
    (sub_le_sub_right originalExponent (upsilon d / 2 * (bad.card : ℝ))))
  refine ⟨fourSame, correctedCount, finalSparse, partition, fixedSmall, numeric, finalNumeric,
    density, factorFour, factorOriginal, ?_⟩
  intro smallExceptions
  have smallExponent := q1217_original_small_exception_absorption d cFour cEight
    (M.definition71Rho : ℝ) (lower.rhoThird : ℝ) (bad.card : ℝ)
      fourOne fourEight eightTwo (Nat.cast_nonneg _) density smallExceptions
  exact factorFour.trans (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small smallExponent)

end
end Boltzmann.HardSphere
