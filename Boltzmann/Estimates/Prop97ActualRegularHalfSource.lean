module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop1213InitialGainActualSource
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpper
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudget
public import Boltzmann.Estimates.Prop1213ActualHalfSelectorDensity
public import Boltzmann.Estimates.Prop1217ActualHalfOriginalSourceChargeDensity
public import Boltzmann.Estimates.ActualOriginalLinkEndpoints
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses

/-!
# The actual natural small-recollision half source

The original corrected small-root and bare-dominant branch gives the
literal bare-rho reduction. The actual original boundary then selects one
completed prefix and its canonical thin refinement. The same upper/lower
selector supplies one none-branch tally before physical states, with its
original regional Four payment. All selected source/fiber evidence stays
with that witness. This is the structural predecessor of the regular
small-root producer; terminal far/unary counting and the fixed continuation
are separate consumers. The original regular entry is a projection of
the same natural source construction; its selected tally also retains
corrected source charges and conditional density.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents Boltzmann.Molecule.ActualLayerThinFiberTransport
open Boltzmann.Molecule.Section10
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem half_root_branch_bounds (r g H : ℕ) (C c : ℝ)
    (Cpositive : 0 < C) (cpositive : 0 < c) (compare : 9 * c ≤ C)
    (small : (H : ℝ) < C⁻¹ * ((r + g : ℕ) : ℝ)) (gainSmall : g < 8 * r) :
    0 < r ∧ r + g < 9 * r ∧ (H : ℝ) ≤ c⁻¹ * (r : ℝ) := by
  have positive : 0 < r := by omega
  have nine : r + g < 9 * r := by omega
  have realNine : ((r + g : ℕ) : ℝ) ≤ 9 * (r : ℝ) := by exact_mod_cast nine.le
  have inverse := inv_anti₀ (show 0 < 9 * c by positivity) compare
  have coefficient : C⁻¹ * 9 ≤ c⁻¹ := by
    calc
      _ ≤ (9 * c)⁻¹ * 9 := mul_le_mul_of_nonneg_right inverse (by norm_num)
      _ = _ := by rw [mul_inv_rev]; ring
  refine ⟨positive, nine, small.le.trans ?_⟩
  calc
    C⁻¹ * ((r + g : ℕ) : ℝ) ≤ C⁻¹ * (9 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left realNine (inv_pos.mpr Cpositive).le
    _ = (C⁻¹ * 9) * (r : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (Nat.cast_nonneg r)

private theorem half_boundary_index_map {a b : LayerBounds} (eq : a = b)
    (boundary : q1213Boundary a) :
    q1213BoundaryIndex (boundary.map (AtomLayer.cast eq)) = q1213BoundaryIndex boundary := by
  cases boundary <;> simp only [Option.map_none, Option.map_some, q1213BoundaryIndex, AtomLayer.val_cast]

private theorem half_boundary_count_prefix (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (boundary : q1213Boundary M.data.layers.bounds) :
    q1213BoundaryCount N (boundary.map (AtomLayer.cast trace.bounds_eq)) =
      q1213BoundaryCount M boundary := by
  unfold q1213BoundaryCount
  rw [← q1213_actual_prefix_boundary_lines M N trace boundary, Finset.card_map]

private theorem half_source_cutoff_preserved (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    {R : N.data.layers.Refinement} {gamma : ℕ} {K : LayerSelectionConstants}
    (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds)
    (adjacent : q1213BoundaryIndex boundary + 1 = one.val)
    (crossing : K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
      (q1213BoundaryCount M boundary : ℝ))
    (later : ∀ other : q1213Boundary M.data.layers.bounds,
      q1213BoundaryIndex boundary < q1213BoundaryIndex other →
      (q1213BoundaryCount M other : ℝ) <
        K.cSeven⁻¹ ^ q1213BoundaryIndex other * ((M.definition71Rho : ℝ) / 2))
    (sel : q1213OriginalHalfUpper N R gamma K) :
    sel.layerOne = AtomLayer.cast trace.bounds_eq one := by
  let target := boundary.map (AtomLayer.cast trace.bounds_eq)
  let original := sel.boundary.map (AtomLayer.cast trace.bounds_eq.symm)
  have originalBack : original.map (AtomLayer.cast trace.bounds_eq) = sel.boundary := by
    cases h : sel.boundary with
    | none => simp only [original, h, Option.map_none]
    | some layer =>
      simp only [original, h, Option.map_some]
      apply congrArg some
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
  have targetIndex : q1213BoundaryIndex target = q1213BoundaryIndex boundary :=
    half_boundary_index_map trace.bounds_eq boundary
  have originalIndex : q1213BoundaryIndex original = q1213BoundaryIndex sel.boundary :=
    half_boundary_index_map trace.bounds_eq.symm sel.boundary
  have targetCount : q1213BoundaryCount N target = q1213BoundaryCount M boundary :=
    half_boundary_count_prefix M N trace boundary
  have originalCount : q1213BoundaryCount N sel.boundary = q1213BoundaryCount M original := by
    rw [← originalBack]
    exact half_boundary_count_prefix M N trace original
  have rho := q1213_actual_prefix_original_rho M N trace forests
  have sameIndex : q1213BoundaryIndex sel.boundary = q1213BoundaryIndex boundary := by
    rcases lt_trichotomy (q1213BoundaryIndex sel.boundary) (q1213BoundaryIndex boundary) with h | h | h
    · have upper := sel.crossing_lt target (by simpa only [targetIndex] using h)
      rw [targetIndex, targetCount, rho] at upper
      exact False.elim ((not_lt_of_ge crossing) upper)
    · exact h
    · have upper := later original (by simpa only [originalIndex] using h)
      have lower := sel.crossing_ge
      rw [originalCount, rho] at lower
      rw [originalIndex] at upper
      exact False.elim ((not_lt_of_ge lower) upper)
  apply Subtype.ext
  have currentAdjacent := sel.adjacent
  rw [AtomLayer.val_cast]
  omega

/-- Genuine source clauses and the actual qualified input produce one
original half source. Its NONE branch selects one owner tally and retains
raw-native near, corrected source charges and conditional density. -/
private theorem actual_half_source_core (allLayers : Bool)
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 2 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (parameters : Proposition325Parameters)
    (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {factorFamily : Family}
    (input : QualifiedSourceInput source factorFamily d parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    let M := source.molecule
    q1213OriginalReduction M K ∧ 0 < M.definition71Rho ∧
      source.definition71Rho < 9 * M.definition71Rho ∧
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
    let chosen := cond allLayers Finset.univ
      (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val))
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      N.definition71Rho = M.definition71Rho ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ empty : R.deleted = ∅,
    ∃ ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
        (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.Gamma + 2)).biUnion
            (fun k => R.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (R.atomsAtThin zeta) (R.atomsAtThin xi)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          R.survivors = Finset.univ ∧
          (R.atomsThinIcc lower upper)ᶜ = R.atomsThinIoi upper ∪ R.atomsThinIio lower ∧
          R.atomsThinIoi upper ⊆ (R.atomsThinIcc lower upper)ᶜ ∧
          (R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper = R.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (R.atomsThinIcc lower upper)ᶜ
            (R.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ R.atomsThinIcc lower upper, ∀ b ∈ R.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ R.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      upper.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) ∧
      0 < lower.rhoThird ∧ lower.rhoThird ≤ upper.rhoSecond ∧
      N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
        (R.atomsAtThin upper.zetaU) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer M.data.layers.bounds,
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
          N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
      ∀ _absent : lower.zetaD = none,
      let lowest : N.data.layers.bounds.ellLo = 1 := by
        rw [← trace.bounds_eq]
        exact lowestSource
      let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N upper.boundary)
        upper.lineSet none upper.zetaU
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
        N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
          q1217_actual_half_band_descendant_closed N.data R empty ordered upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
      let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
      let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
      let entry := Finset.univ \ (view.atomsThinIio upper.zetaU \ nativeY)
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension)
          (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          (q1217ActualSupportedNearEdges N lowest
            A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                F.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
        (∀ (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (q1217HalfNoneRetained upper).card ≤ 20 * count +
            2 * q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) +
            4 * trace.stepCount) ∧
        ∀ (_five : 2 * K.cFive⁻¹ ≤ 1) (_six32 : 32 ≤ K.cSix)
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
            cEight⁻¹ * (M.definition71Rho : ℝ) / 80 ≤ (count : ℝ) := by
  intro M
  have originalRootSmall : (M.data.layers.rootLines.card : ℝ) < constants.cTwelve⁻¹ *
      ((M.definition71Rho + source.gain.ends.card : ℕ) : ℝ) := by
    have bound := rootSmall
    rw [source.definition71Rho_eq] at bound
    change ((M.data.layers.linesCrossingAt M.data.layers.bounds.top).card : ℝ) <
      constants.cTwelve⁻¹ * ((M.definition71Rho + source.gain.ends.card : ℕ) : ℝ) at bound
    rw [LayerData.linesCrossingAt_top_eq_rootLines] at bound
    exact bound
  obtain ⟨positive, rhoNine, rootBound⟩ := half_root_branch_bounds
    M.definition71Rho source.gain.ends.card M.data.layers.rootLines.card
    constants.cTwelve K.cTwelve constants.cTwelve_pos
    (zero_lt_one.trans_le K.one_le_cTwelve) rootConstants originalRootSmall gainSmall
  have reduction : q1213OriginalReduction M K := ⟨rootBound, recSmall⟩
  have correctedNine : source.definition71Rho < 9 * M.definition71Rho := by
    rw [source.definition71Rho_eq]
    exact rhoNine
  obtain ⟨boundary, one, adjacent, crossing, later, _boundaryDensity, _next⟩ :=
    q1213_original_half_boundary_choice M lowestSource K reduction positive seven ten
      parameters.L layerCap top
  let chosen := cond allLayers Finset.univ
    (Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val))
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, ordered, unchosen, forests, components, criterion,
    bands, convex, zero, current, positiveFibers⟩ :=
    q1213_exists_actual_selected_component_source_of_layer_caps M input.full parameters.Gamma chosen
      (fun layer _ => sourceForests layer) (fun layer _ cluster => clusterCaps layer cluster)
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  obtain ⟨upper⟩ := q1213_actual_original_half_upper_of_source_clauses M N lowestSource
    clauseB sourceForests parameters.Gamma trace chosen count R empty cap K reduction positive seven ten
      parameters.L layerCap top thin
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ lowestSource
  obtain ⟨lower⟩ := q1213_original_half_lower_exists lowest upper
  have sameCutoff := half_source_cutoff_preserved M N trace sourceForests
    boundary one adjacent crossing later upper
  have rho := q1213_actual_prefix_original_rho M N trace sourceForests
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull targetFull
  have noTwo := q1218_actual_prefix_noTwo trace sourceNoTwo
  have nativeCap : N.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [← trace.bounds_eq]
    exact layerCap
  have localScale := (q1213_half_scale_uniform lowest parameters.L nativeCap upper lower).trans scale
  have fivePositive : 0 < K.cFive := zero_lt_one.trans_le K.one_le_cFive
  have sixPositive : 0 < K.cSix := zero_lt_one.trans_le K.one_le_cSix
  have sevenPositive : 0 < K.cSeven := zero_lt_one.trans_le K.one_le_cSeven
  have scalePositive : 0 < 4 * K.cSeven ^ q1213BoundaryIndex upper.boundary *
      K.cSix ^ upper.thinIndex * K.cFive ^ lower.exponent := by positivity
  have eightPositive : 0 < cEight := scalePositive.trans_le localScale
  have sourceDensity := q1213_half_original_density lower six
  rw [rho] at sourceDensity
  have density : cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) := by
    have enlarged := sourceDensity.trans
      (mul_le_mul_of_nonneg_right localScale (Nat.cast_nonneg lower.rhoThird))
    calc
      _ ≤ cEight⁻¹ * (cEight * (lower.rhoThird : ℝ)) :=
        mul_le_mul_of_nonneg_left enlarged (inv_pos.mpr eightPositive).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ eightPositive.ne', one_mul]
  have lowerDensity := q1213_half_lower_density lower six
  let originalUpper := AtomLayer.cast trace.bounds_eq.symm upper.layerOne
  have selectedUpper : originalUpper ∈ chosen := by
    cases allLayers with
    | false =>
      change originalUpper ∈ Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have same := congrArg Subtype.val sameCutoff
      simp only [AtomLayer.val_cast] at same
      change originalUpper.val ≤ one.val
      simpa only [originalUpper, AtomLayer.val_cast] using same.le
    | true =>
      change originalUpper ∈ (Finset.univ : Finset (AtomLayer M.data.layers.bounds))
      exact Finset.mem_univ _
  have sameLayer : AtomLayer.cast trace.bounds_eq originalUpper = upper.layerOne := by
    apply Subtype.ext
    simp only [originalUpper, AtomLayer.val_cast]
  have forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin upper.zetaU) := by
    have result := forests originalUpper selectedUpper upper.thinIndex
    rw [sameLayer] at result
    exact result
  have zeroClosed : ∀ layer : AtomLayer N.data.layers.bounds,
      N.data.incidence.tr129ZeroThinLayerClosed R layer := by
    intro layer
    have same : AtomLayer.cast trace.bounds_eq (AtomLayer.cast trace.bounds_eq.symm layer) = layer := by
      apply Subtype.ext
      simp only [AtomLayer.val_cast]
    have result := (zero (AtomLayer.cast trace.bounds_eq.symm layer)).1
    rw [same] at result
    exact result
  refine ⟨reduction, positive, correctedNine, boundary, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, rho, indices, empty, ordered,
    cap, partition, disjoint, unchosen, forests, components, criterion, bands, convex,
    zero, current, positiveFibers, upper, lower, sameCutoff, density, lowerDensity.2.1,
    lowerDensity.2.2, forestUpper, zeroClosed, (fun layer => (zero layer).2), ?_⟩
  intro absent lowest Y A closed F gain atoms nativeY view entry
  obtain ⟨T, whole, four, shapes, charges, correctedDensity, near⟩ :=
    q1217_actual_half_none_uniform_original_source_charge_packet_of_clauses source input.full
      lowestSource parameters.L layerCap clauseB sourceForests lowerD sourceNoTwo loopless degree
      parameters.Gamma N trace chosen completed R empty ordered cap upper lower absent forestUpper
      reduction six thin cEight scale
  have regionalBudget := q1213_actual_half_four_budget_of_source_clauses M N lowestSource
    clauseB sourceForests parameters.Gamma trace chosen count R empty cap ordered zeroClosed
      positiveFibers (fun layer => (zero layer).2) upper lower absent six reduction
      parameters.L layerCap thin hierarchy
  have castFour : (T.fourCount : ℝ) ≤
      (N.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) : ℝ) +
        (N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) : ℝ) := by
    exact_mod_cast four
  exact ⟨T, whole, four, castFour.trans regionalBudget, shapes, near, charges, correctedDensity⟩

/-- Completing every original layer before the same half selection retains
its actual canonical thin refinement, original rho, and unique NONE tally.
All original layer forests and cluster caps remain genuine source inputs. -/
theorem actual_all_layer_half_source_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 2 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (parameters : Proposition325Parameters)
    (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {factorFamily : Family}
    (input : QualifiedSourceInput source factorFamily d parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    let M := source.molecule
    q1213OriginalReduction M K ∧ 0 < M.definition71Rho ∧
      source.definition71Rho < 9 * M.definition71Rho ∧
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
    let chosen := (Finset.univ : Finset (AtomLayer M.data.layers.bounds))
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      N.definition71Rho = M.definition71Rho ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ empty : R.deleted = ∅,
    ∃ ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
        (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.Gamma + 2)).biUnion
            (fun k => R.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (R.atomsAtThin zeta) (R.atomsAtThin xi)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          R.survivors = Finset.univ ∧
          (R.atomsThinIcc lower upper)ᶜ = R.atomsThinIoi upper ∪ R.atomsThinIio lower ∧
          R.atomsThinIoi upper ⊆ (R.atomsThinIcc lower upper)ᶜ ∧
          (R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper = R.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (R.atomsThinIcc lower upper)ᶜ
            (R.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ R.atomsThinIcc lower upper, ∀ b ∈ R.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ R.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      upper.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) ∧
      0 < lower.rhoThird ∧ lower.rhoThird ≤ upper.rhoSecond ∧
      N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
        (R.atomsAtThin upper.zetaU) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer M.data.layers.bounds,
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
          N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
      ∀ _absent : lower.zetaD = none,
      let lowest : N.data.layers.bounds.ellLo = 1 := by
        rw [← trace.bounds_eq]
        exact lowestSource
      let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N upper.boundary)
        upper.lineSet none upper.zetaU
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
        N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
          q1217_actual_half_band_descendant_closed N.data R empty ordered upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
      let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
      let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
      let entry := Finset.univ \ (view.atomsThinIio upper.zetaU \ nativeY)
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension)
          (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          (q1217ActualSupportedNearEdges N lowest
            A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                F.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
        (∀ (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (q1217HalfNoneRetained upper).card ≤ 20 * count +
            2 * q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) +
            4 * trace.stepCount) ∧
        ∀ (_five : 2 * K.cFive⁻¹ ≤ 1) (_six32 : 32 ≤ K.cSix)
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
            cEight⁻¹ * (M.definition71Rho : ℝ) / 80 ≤ (count : ℝ) := by
  exact actual_half_source_core true d constants K cEight six seven ten rootConstants
    parameters source lowestSource layerCap clauseB sourceForests clusterCaps sourceNoTwo
    lowerD loopless degree input rootSmall gainSmall recSmall top thin hierarchy scale

/-- The existing cutoff entry projects the single source construction with
its original layer selection; its complete public type is unchanged. -/
theorem actual_half_source_of_source_clauses
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 2 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (parameters : Proposition325Parameters)
    (source : InitialGainMolecule)
    (lowestSource : source.molecule.data.layers.bounds.ellLo = 1)
    (layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L)
    (clauseB : ∀ layer,
      source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
    (sourceForests : ∀ layer,
      source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
    (clusterCaps : ∀ layer, ∀ cluster : source.molecule.data.ExactLayerCluster layer,
      source.molecule.data.exactLayerClusterRecollisionNumber source.molecule.wellFormed layer cluster ≤
        (parameters.Gamma : ℤ))
    (sourceNoTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (lowerD : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
      layer.val < source.molecule.data.layers.bounds.ellHi →
        source.gain.Definition320ClauseDAt source.molecule.wellFormed layer)
    (loopless : source.molecule.data.LinksLoopless)
    (degree : source.molecule.data.AtMostTwoLinksPerEnd)
    {factorFamily : Family}
    (input : QualifiedSourceInput source factorFamily d parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    let M := source.molecule
    q1213OriginalReduction M K ∧ 0 < M.definition71Rho ∧
      source.definition71Rho < 9 * M.definition71Rho ∧
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
    let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      N.definition71Rho = M.definition71Rho ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ empty : R.deleted = ∅,
    ∃ ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
        (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.Gamma + 2)).biUnion
            (fun k => R.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (R.atomsAtThin zeta) (R.atomsAtThin xi)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          R.survivors = Finset.univ ∧
          (R.atomsThinIcc lower upper)ᶜ = R.atomsThinIoi upper ∪ R.atomsThinIio lower ∧
          R.atomsThinIoi upper ⊆ (R.atomsThinIcc lower upper)ᶜ ∧
          (R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper = R.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (R.atomsThinIcc lower upper)ᶜ
            (R.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ R.atomsThinIcc lower upper, ∀ b ∈ R.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ R.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      upper.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) ∧
      0 < lower.rhoThird ∧ lower.rhoThird ≤ upper.rhoSecond ∧
      N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
        (R.atomsAtThin upper.zetaU) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer M.data.layers.bounds,
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
          N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
      ∀ _absent : lower.zetaD = none,
      let lowest : N.data.layers.bounds.ellLo = 1 := by
        rw [← trace.bounds_eq]
        exact lowestSource
      let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N upper.boundary)
        upper.lineSet none upper.zetaU
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
        N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
          q1217_actual_half_band_descendant_closed N.data R empty ordered upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let gain := q1217ActualOutputGain N.data N.wellFormed A
        (q1218ActualInitialGain trace source.gain) true
      let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
      let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
      let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
      let entry := Finset.univ \ (view.atomsThinIio upper.zetaU \ nativeY)
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        (∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension)
          (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          (q1217ActualSupportedNearEdges N lowest
            A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                F.incidence.PieceIsThirtyThreeA sa.1 sa.2))) ∧
        (∀ (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (q1217HalfNoneRetained upper).card ≤ 20 * count +
            2 * q1213BoundaryUShift N R upper.boundary upper.layerOne (upper.thinIndex + 1) +
            4 * trace.stepCount) ∧
        ∀ (_five : 2 * K.cFive⁻¹ ≤ 1) (_six32 : 32 ≤ K.cSix)
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          let inherited := q1217_inherited_link_splittingData nativeD F.links
          let actual := q1217_actual_tally_splittingData inherited T
          let count := T.steps.countP (fun sa => decide
            (InitialGainGoodness.Piece.IsGood gain actual sa.1 sa.2 ∨
              F.incidence.PieceIsThirtyThreeA sa.1 sa.2))
          (lower.rhoThird : ℝ) / 80 ≤ (count : ℝ) ∧
            cEight⁻¹ * (M.definition71Rho : ℝ) / 80 ≤ (count : ℝ) := by
  exact actual_half_source_core false d constants K cEight six seven ten rootConstants
    parameters source lowestSource layerCap clauseB sourceForests clusterCaps sourceNoTwo
    lowerD loopless degree input rootSmall gainSmall recSmall top thin hierarchy scale

/-- The original regular signature projects the unique natural source
construction, retaining its complete original packet and raw near count. -/
theorem actual_regular_half_source
    (d : ℕ) (constants : CombinationConstants) (K : LayerSelectionConstants) (cEight : ℝ)
    (six : 2 ≤ K.cSix) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (rootConstants : 9 * K.cTwelve ≤ constants.cTwelve)
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (source : InitialGainMolecule)
    (member : QualifiedMember (parameters.fParameters ell) .regular source)
    (input : QualifiedSourceInput source .regular d parameters.epsilon)
    (rootSmall : (rootCard source : ℝ) < constants.cTwelve⁻¹ * (source.definition71Rho : ℝ))
    (gainSmall : source.gain.ends.card < 8 * source.molecule.definition71Rho)
    (recSmall : (layerSelectionTotalRecollisions source.molecule.data.layers
      source.molecule.wellFormed.bondOrientation : ℝ) ≤
        K.cTen⁻¹ * (source.molecule.definition71Rho : ℝ))
    (top : 2 * K.cSeven ^ parameters.L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ parameters.L ≤
      K.cSix⁻¹ ^ (parameters.Gamma + 2))
    (hierarchy : (3 * (parameters.Gamma : ℝ) + 14) * K.cFive ≤ K.cSix)
    (scale : 4 * K.cSeven ^ parameters.L * K.cSix ^ (parameters.Gamma + 1) *
      K.cFive ^ (parameters.L * (parameters.Gamma + 2)) ≤ cEight) :
    let M := source.molecule
    q1213OriginalReduction M K ∧ 0 < M.definition71Rho ∧
      source.definition71Rho < 9 * M.definition71Rho ∧
    ∃ (boundary : q1213Boundary M.data.layers.bounds) (one : AtomLayer M.data.layers.bounds),
      q1213BoundaryIndex boundary + 1 = one.val ∧
      K.cSeven⁻¹ ^ q1213BoundaryIndex boundary * ((M.definition71Rho : ℝ) / 2) ≤
        (q1213BoundaryCount M boundary : ℝ) ∧
      (∀ later : q1213Boundary M.data.layers.bounds,
        q1213BoundaryIndex boundary < q1213BoundaryIndex later →
        (q1213BoundaryCount M later : ℝ) <
          K.cSeven⁻¹ ^ q1213BoundaryIndex later * ((M.definition71Rho : ℝ) / 2)) ∧
    let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
    ∃ N : LabeledMolecule, ∃ trace : ODeletionPrefix M.data N.data,
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧ N.data.IsFull ∧
      N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
      N.definition71Rho = M.definition71Rho ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ empty : R.deleted = ∅,
    ∃ ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first),
        (∀ atom, R.index atom ≤ parameters.Gamma + 1) ∧
        (∀ layer : AtomLayer N.data.layers.bounds,
          (Finset.range (parameters.Gamma + 2)).biUnion
            (fun k => R.atomsAtThin ⟨layer, k⟩) = N.data.layers.atomsAt layer) ∧
        (∀ zeta xi : ThinLayer N.data.layers.bounds, zeta ≠ xi →
          Disjoint (R.atomsAtThin zeta) (R.atomsAtThin xi)) ∧
        (∀ layer : AtomLayer M.data.layers.bounds, layer ∉ chosen →
          (∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0) ∧
          R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩ =
            N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer) ∧
          ∀ k : ℕ, 1 ≤ k →
            R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩ = ∅) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ,
          N.data.incidence.IsForestIn N.wellFormed.bondOrientation
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩)) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
                (M.data.layers.atomsAt layer)) ∧
        (∀ layer ∈ chosen,
          ∀ atom : (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.Atom,
            indices (AtomLayer.cast trace.bounds_eq layer) atom = 0 ↔
              ¬ ∃ cluster ∈ N.data.exactLayerClustersInComponent
                  (AtomLayer.cast trace.bounds_eq layer)
                  ((layerCutDefinition57ComponentEquiv N
                    (AtomLayer.cast trace.bounds_eq layer)).symm
                    ((N.layerCut (AtomLayer.cast trace.bounds_eq layer)).data.incidence.moleculeComponentOfAtom
                      (N.layerCut (AtomLayer.cast trace.bounds_eq layer)).wellFormed.atomsHaveTwoBottomPorts
                      atom)),
                0 < N.data.exactLayerClusterRecollisionNumber N.wellFormed
                  (AtomLayer.cast trace.bounds_eq layer) cluster) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds, lower.Le upper →
          R.survivors = Finset.univ ∧
          (R.atomsThinIcc lower upper)ᶜ = R.atomsThinIoi upper ∪ R.atomsThinIio lower ∧
          R.atomsThinIoi upper ⊆ (R.atomsThinIcc lower upper)ᶜ ∧
          (R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper = R.atomsThinIio lower ∧
          N.data.incidence.NoCTopFixedEndIn (R.atomsThinIcc lower upper)ᶜ
            (R.atomsThinIoi upper) ∧
          N.data.incidence.NoCBottomFixedEndIn
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)
            ((R.atomsThinIcc lower upper)ᶜ \ R.atomsThinIoi upper)) ∧
        (∀ lower upper : ThinLayer N.data.layers.bounds,
          ∀ a ∈ R.atomsThinIcc lower upper, ∀ b ∈ R.atomsThinIcc lower upper, ∀ c,
            Relation.TransGen N.data.incidence.Parent a c →
            Relation.TransGen N.data.incidence.Parent c b →
            c ∈ R.atomsThinIcc lower upper) ∧
        (∀ layer : AtomLayer M.data.layers.bounds,
          N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
            N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer ∈ chosen, ∀ k : ℕ, 1 ≤ k →
          (N.data.incidence.bondComponentNumber
            (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩) : ℤ) ≤
              N.data.incidence.recollisionNumber N.wellFormed.bondOrientation
                (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
        (∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
          N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
            RawIncidence.layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer) ∧
    ∃ (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
      (lower : q1213OriginalHalfLower upper),
      upper.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      cEight⁻¹ * (M.definition71Rho : ℝ) ≤ (lower.rhoThird : ℝ) ∧
      0 < lower.rhoThird ∧ lower.rhoThird ≤ upper.rhoSecond ∧
      N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
        (R.atomsAtThin upper.zetaU) ∧
      (∀ layer : AtomLayer N.data.layers.bounds,
        N.data.incidence.tr129ZeroThinLayerClosed R layer) ∧
      (∀ layer : AtomLayer M.data.layers.bounds,
        N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
          N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))) ∧
      ∀ _absent : lower.zetaD = none,
      let lowest : N.data.layers.bounds.ellLo = 1 := by
        rw [← trace.bounds_eq]
        exact member.1.1
      let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N upper.boundary)
        upper.lineSet none upper.zetaU
      let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) upper.zetaU
      let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
        N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
          q1217_actual_half_band_descendant_closed N.data R empty ordered upper.zetaU
      let F := generalCutOutputData N.data N.wellFormed A true
      let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
      let nativeY := Finset.univ.filter (fun a : F.incidence.Atom => (atoms a).val ∈ Y)
      let view := q1215_actual_output_thin_refinement N.data N.wellFormed A true R
      let entry := Finset.univ \ (view.atomsThinIio upper.zetaU \ nativeY)
      ∃ T : F.incidence.proposition1217Tally,
        T.start = Finset.univ ∧
        T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio upper.zetaU \ Y) +
          N.data.incidence.bondComponentNumber (R.atomsAtThin upper.zetaU) ∧
        (T.fourCount : ℝ) ≤ 2 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
        (∀ sa ∈ T.steps, F.incidence.PieceIsTwo sa.1 sa.2 ∨
          F.incidence.PieceIsThree sa.1 sa.2 ∨ F.incidence.PieceIsFour sa.1 sa.2 ∨
          F.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
        ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
          (physicalDimension : ℕ) (D : N.data.incidence.SplittingData physicalDimension)
          (presentations : N.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
          (q1217ActualSupportedNearEdges N lowest
            A closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (F.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                F.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  have exactMember : source.ExactIsFRepresentative (parameters.fParameters ell) := member.1
  have layerCap : source.molecule.data.layers.bounds.ellHi ≤ parameters.L := by
    rw [exactMember.2.1]
    exact (parameters.fParameters ell).ell_le_L
  have loopless : source.molecule.data.LinksLoopless := by
    intro link diagonal
    obtain ⟨first, second, pair, distinct, _⟩ :=
      Boltzmann.Estimates.ActualOriginalLinkEndpoints.exists_distinct_normalized_original_link_endpoints
        source.molecule.wellFormed exactMember.2.2.2.2.2.1.2
        (Identity.equivFin : NormalizedLineLabeling source.molecule.data.incidence) link
    rw [pair, Sym2.mk_isDiag_iff] at diagonal
    exact distinct diagonal
  have produced := actual_half_source_of_source_clauses d constants K cEight six seven ten rootConstants
    parameters source exactMember.1 layerCap (fun layer => exactMember.2.2.2.2.1 layer)
    (fun layer => exactMember.2.2.2.2.2.1.1 layer)
    (fun layer cluster => ((exactMember.2.2.2.1 layer).2.2 cluster).2)
    member.2.noTwoOvSegments (fun layer _ => exactMember.2.2.2.2.2.2 layer)
    loopless member.2.regularLinks.atMostTwo input rootSmall gainSmall recSmall top thin hierarchy scale
  dsimp only at produced
  obtain ⟨reduction, positive, correctedNine, boundary, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, rho, indices, empty, ordered,
    cap, partition, disjoint, unchosen, forests, components, criterion, bands, convex,
    zero, current, positiveFibers, upper, lower, sameCutoff, density, lowerPositive,
    lowerBound, forestUpper, zeroClosed, zeroCount, none⟩ := produced
  intro M
  refine ⟨reduction, positive, correctedNine, boundary, one, adjacent, crossing, later,
    N, trace, completed, targetFull, regular, noTwo, count, labels, rho, indices, empty, ordered,
    cap, partition, disjoint, unchosen, forests, components, criterion, bands, convex,
    zero, current, positiveFibers, upper, lower, sameCutoff, density, lowerPositive,
    lowerBound, forestUpper, zeroClosed, zeroCount, ?_⟩
  intro absent lowest Y A closed F atoms nativeY view entry
  have packet := none absent
  obtain ⟨T, whole, four, fourPaid, shapes, near, _charges, _correctedDensity⟩ := packet
  exact ⟨T, whole, four, fourPaid, shapes, near⟩

end
end Boltzmann.HardSphere.Proposition97Qualified
