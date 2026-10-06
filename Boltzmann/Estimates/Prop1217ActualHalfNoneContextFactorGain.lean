module

public import Boltzmann.Estimates.Prop1217ActualHalfNoneSparseShapeFactorGain
public import Boltzmann.Estimates.Prop1217ActualOriginalSparseContextCounts

/-!
# Original full-rho factor gain with actual Definition9.4 counts

The SAME geometry-only cutting is chosen before every original physical
state and OWN candidate. Actual prefix transport supplies contact and
native metadata. On the occupied sparse cell, its genuine good/Four
component counts dominate the sparse gain, so the source-produced full
pre-O rho gain holds with these actual analytic counts. Reduction1 is
still an explicit physical premise; this is not yet the complete integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents
open scoped BigOperators

/-- The actual support-wide good components of the SAME constructive
cutting consume its original full-rho sparse/far gain. -/
theorem q1217_actual_half_none_context_factor_gain
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative parameters M)
    (trace : ODeletionPrefix M.data N.data)
    (chosenLayers : Finset (AtomLayer M.data.layers.bounds))
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosenLayers,
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ a b, N.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (zeroClosed : ∀ layer, N.data.incidence.tr129ZeroThinLayerClosed R layer)
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    {K : LayerSelectionConstants} (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (absent : lower.zetaD = none)
    (five : 2 * K.cFive⁻¹ ≤ 1) (six : 32 ≤ K.cSix)
    (reduction : q1213OriginalReduction M K) (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤ K.cSix⁻¹ ^ (parameters.recollisionCap + 2))
    (hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull)
    (forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
    (d : ℕ) (D : M.data.incidence.SplittingData d) (_small : D.eps ≤ 1)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    (_originalLinks : ∀ e f : M.data.incidence.BottomEnd,
      D.initialLink e.val f.val ↔ Sym2.mk e f ∈ M.data.links.linkPairFinset)
    (_originalLayers : ∀ n : M.data.incidence.Atom, D.layer n = (M.data.layers.atomLayer n).val)
    (_reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B (q1218_actual_prefix_splittingData trace D))
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention)
    (cTwo cThree cFour : ℝ) (_threePower : cThree = cTwo ^ 100)
    (_fourPower : cFour = cThree ^ 100) (_fivePower : K.cFive = cFour ^ 100)
    (_large : max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo)
    (cEight : ℝ) (_eightOrder : K.cFive ≤ cEight)
    (_scale : 4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
      K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight),
      let current := q1218_actual_prefix_splittingData trace D
      let far := q1217ActualFreeFarEffectiveEdges N lowest A closed candidate current
      let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true current
      let splitting := q1217ActualSparseWitnessSplitting nativeD T lower.rhoThird
      let index := splitting.subCase ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t)
      let ctx : GoodnessContext d free.incidence :=
        ⟨D.eps, {z | splitting.Part index z}, free.links, free.layers⟩
      ctx.OnlyGoodNormalBad (q1217TallyComponents T) ∧
      GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
      cFour⁻¹ * (lower.rhoThird : ℝ) ≤
        proposition1217Gain d (ctx.goodCount (q1217TallyComponents T))
          (GoodnessContext.fourCount (q1217TallyComponents T)) +
          upsilon d / 16 * (far.card : ℝ) ∧
      Real.rpow D.eps
          (proposition1217Gain d (ctx.goodCount (q1217TallyComponents T))
            (GoodnessContext.fourCount (q1217TallyComponents T))) *
        q1217ActualFreeEffectiveProduct N lowest A closed candidate current boundary ≤
          Real.rpow D.eps ((((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ)) := by
  intro lowest Y A closed free
  obtain ⟨T, start, fourBudget, numeric, shapes, uniform⟩ :=
    q1217_actual_half_none_uniform_sparse_shape_factor_gain M N member trace chosenLayers budget
      R empty cap ordered zeroClosed positive zero sel lower absent five six reduction L layerCap
      thin hierarchy regular noTwo full forestUpper
  refine ⟨T, start, fourBudget, numeric, shapes, ?_⟩
  intro candidate d D small presentations contact originalLinks originalLayers reductionOne boundary
    cTwo cThree cFour threePower fourPower fivePower large cEight eightOrder scale
    current far nativeD splitting index ctx
  let currentPresentations := N.wellFormed.definition73AtomBranchPresentationFamily
  have currentContact : ∀ atom, ((fun e => (current.x e, current.v e)), current.t) ∈
      (currentPresentations atom).definition73RegularContactStateSet current.eps :=
    q1218_actual_prefix_regularContact trace presentations D.eps
      ((fun e => (D.x e, D.v e)), D.t) contact currentPresentations
  obtain ⟨_, _, joint, _, factor⟩ := uniform candidate d current small currentPresentations
    currentContact reductionOne boundary cTwo cThree cFour threePower fourPower fivePower
    large cEight eightOrder scale
  obtain ⟨classification, _, four, gain⟩ :=
    q1217_actual_original_sparse_context_counts trace A true D originalLinks originalLayers regular
      T shapes lower.rhoThird index ((fun edge => (nativeD.x edge, nativeD.v edge)), nativeD.t) rfl
  have nonnegative : 0 ≤ q1217ActualFreeEffectiveProduct N lowest A closed candidate current boundary := by
    unfold q1217ActualFreeEffectiveProduct
    exact Finset.prod_nonneg fun edge _ =>
      (initialLinkRelaxedFactor_pos (boundary edge.val.val) current.eps_pos).le
  refine ⟨classification, four, joint.trans (add_le_add gain le_rfl), ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge D.eps_pos small gain) nonnegative).trans factor

end Boltzmann.HardSphere
