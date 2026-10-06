module

public import Boltzmann.Estimates.Prop1213InitialGainActualSource
public import Boltzmann.Estimates.Prop1217InitialGainOriginalFactorGain
public import Boltzmann.Estimates.Prop1218ActualRealizedEntry
public import Boltzmann.Estimates.Prop1218ActualPrefixSplittingData

/-!
# Corrected initial-gain physical source and its original half-none factor

The same original half-threshold cutoff generates a real completed O-prefix
and canonical fibers. The unchanged exact lower stopping rule runs on that
actual view. Its absent branch constructs the existing actual free-output
tally and pays the source's original isolated scalar once. This is the
factor consumer, not the older positive-only Definition1212 or its pure
some-lower count conclusion. No target prefix, fiber law or final bound is
an input. Original physical D is transported along the real prefix.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents Boltzmann.Molecule.ActualLayerThinFiberTransport
open scoped BigOperators NNReal

private theorem boundary_index_map {a b : LayerBounds} (eq : a = b)
    (boundary : q1213Boundary a) :
    q1213BoundaryIndex (boundary.map (AtomLayer.cast eq)) = q1213BoundaryIndex boundary := by
  cases boundary <;> simp only [Option.map_none, Option.map_some, q1213BoundaryIndex, AtomLayer.val_cast]

private theorem boundary_count_prefix (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (boundary : q1213Boundary M.data.layers.bounds) :
    q1213BoundaryCount N (boundary.map (AtomLayer.cast trace.bounds_eq)) =
      q1213BoundaryCount M boundary := by
  unfold q1213BoundaryCount
  rw [← q1213_actual_prefix_boundary_lines M N trace boundary, Finset.card_map]

private theorem half_cutoff_preserved (M N : LabeledMolecule)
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
    boundary_index_map trace.bounds_eq boundary
  have originalIndex : q1213BoundaryIndex original = q1213BoundaryIndex sel.boundary :=
    boundary_index_map trace.bounds_eq.symm sel.boundary
  have targetCount : q1213BoundaryCount N target = q1213BoundaryCount M boundary :=
    boundary_count_prefix M N trace boundary
  have originalCount : q1213BoundaryCount N sel.boundary = q1213BoundaryCount M original := by
    rw [← originalBack]
    exact boundary_count_prefix M N trace original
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

/-- Generate the actual corrected physical source, exact half stopping and
its none-branch original C4/C11 factor consumer from the original source.
The source prefix and all required fiber laws are conclusions. -/
theorem q1217_initialGain_exists_actual_exact_stopping_physical_source
    {parameters : MoleculeData.Definition320Parameters} (M : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFRepresentative parameters)
    (full : M.data.IsFull)
    {dimension particles : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory dimension particles} {tau : ℝ≥0}
    (realization : AssociatedTopologicalReduction M.data epsilon gamma tau)
    (originalPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (nongrazing : ∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O →
      contactNormalVelocityScalar (gamma (realization.events.eventTime atom))
        (realization.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge (originalPresentations atom).bottomFirst))).1.particle
        (realization.segmentPieceEquiv (M.data.incidence.maximalOvSegmentOf
          (M.data.incidence.portEdge (originalPresentations atom).bottomSecond))).1.particle ≠ 0)
    (K : LayerSelectionConstants) (reduction : q1213OriginalReduction M K)
    (positive : 0 < M.definition71Rho) (seven : 3 ≤ K.cSeven) (ten : 4 ≤ K.cTen)
    (L : ℕ) (layerCap : M.data.layers.bounds.ellHi ≤ L)
    (top : 2 * K.cSeven ^ L < K.cTwelve)
    (thin : K.cSeven⁻¹ + 4 * K.cTen⁻¹ * K.cSeven ^ L ≤
      K.cSix⁻¹ ^ (parameters.recollisionCap + 2)) :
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
      trace.IsCompletedOriginalLayerRefinement rfl chosen.toList ∧
      N.data.IsFull ∧ N.data.incidence.IsRegular ∧ N.data.incidence.NoTwoOvSegments ∧
      (trace.stepCount : ℤ) ≤ ∑ layer ∈ chosen,
        M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) ∧
      (∀ line : M.data.incidence.Line, N.labels (trace.lineEquiv line) = M.labels line) ∧
    ∃ indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ,
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    ∃ (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
      (lower : q1213OriginalHalfLower sel),
      sel.layerOne = AtomLayer.cast trace.bounds_eq one ∧
      (lower.zetaD = none ↔ sel.layerOne.val = 1 ∨
        (q1213HalfVStar sel (layerSelectionLowestThin N.data.layers.bounds) : ℝ) ≤
          K.cFive⁻¹ * (sel.rhoSecond : ℝ)) ∧
    ∃ empty : R.deleted = ∅, ∃ ordered : ∀ a b, N.data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a),
    ∀ _absent : lower.zetaD = none,
    ∀ (_five : 2 * K.cFive⁻¹ ≤ 1) (_six : 32 ≤ K.cSix),
    ∀ _hierarchy : (3 * (parameters.recollisionCap : ℝ) + 14) * K.cFive ≤ K.cSix,
    ∀ (d : ℕ) (originalD : M.data.incidence.SplittingData d), originalD.eps ≤ 1 →
    ∀ (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily),
      (∀ atom, ((fun e => (originalD.x e, originalD.v e)), originalD.t) ∈
        (presentations atom).definition73RegularContactStateSet originalD.eps) →
    let D := q1218_actual_prefix_splittingData trace originalD
    ∀ _reductionOne : ∀ H : Finset N.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset N.data.incidence.Atom, B ⊆ H →
        N.data.incidence.PieceIsThirtyThreeA H B → N.data.incidence.IsGoodPiece H B D,
    ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet N)))
      (convention : Sym2 (Equation571InitialVertex (initialLinkLabelSet N)) → InitialLinkBoundaryConvention)
      (cTwo cThree cFour cEight : ℝ),
      cThree = cTwo ^ 100 → cFour = cThree ^ 100 → K.cFive = cFour ^ 100 →
      max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ 3 / 512)) ≤ cTwo → K.cFive ≤ cEight →
      4 * K.cSeven ^ L * K.cSix ^ (parameters.recollisionCap + 1) *
        K.cFive ^ (L * (parameters.recollisionCap + 2)) ≤ cEight →
    let lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin N.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : N.data.incidence.Atom}, ancestor ∈ A →
      N.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed N.data R empty ordered sel.zetaU
    let free := generalCutOutputData N.data N.wellFormed A true
    let nativeD := p1218_actual_output_splittingData N.data N.wellFormed A true D
    (∀ edge, (D.x (trace.edgeMap edge), D.v (trace.edgeMap edge)) =
      (originalD.x edge, originalD.v edge)) ∧
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ N.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        N.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (T.fourCount : ℝ) ≤ 100 * K.cFive⁻¹ * (lower.rhoThird : ℝ) ∧
      Real.rpow originalD.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d originalD.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D convention) ≤
          Real.rpow originalD.eps (cFour⁻¹ * (lower.rhoThird : ℝ)) ∧
      Real.rpow originalD.eps
          (proposition1217Gain d (T.goodCount (q1217_actual_tally_splittingData nativeD T)) T.fourCount) *
        (gain.factor d originalD.eps * q1217ActualFreeEffectiveProduct N lowest A closed candidate D convention) ≤
          Real.rpow originalD.eps ((((cEight ^ 100) ^ 100) ^ 100)⁻¹ * (M.definition71Rho : ℝ)) := by
  obtain ⟨boundary, one, adjacent, crossing, later, _density, _next⟩ :=
    q1213_original_half_boundary_choice M member.1 K reduction positive seven ten L layerCap top
  let chosen := Finset.univ.filter (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)
  obtain ⟨N, trace, completed, targetFull, count, labels, indices, empty, cap,
    partition, disjoint, ordered, unchosen, forests, components, criterion,
    bands, convex, zero, current, positiveFibers⟩ :=
    q1213_initialGain_exists_actual_selected_component_source M gain member full chosen
  let R := actualGlobalThinRefinement N.data N.wellFormed indices
  obtain ⟨sel⟩ := q1213_initialGain_actual_original_half_upper_exists M N gain member trace chosen count
    R empty cap K reduction positive seven ten L layerCap top thin
  have lowest : N.data.layers.bounds.ellLo = 1 := trace.bounds_eq ▸ member.1
  obtain ⟨lower⟩ := q1213_original_half_lower_exists lowest sel
  have sameCutoff := half_cutoff_preserved M N trace (fun layer => member.2.2.2.2.2.1.1 layer)
    boundary one adjacent crossing later sel
  have regular : N.data.incidence.IsRegular := N.data.incidence.isRegular_of_isFull targetFull
  have noTwo := q1218_actual_prefix_noTwo trace
    (q1218_original_realized_regular_noTwo realization originalPresentations nongrazing).2
  refine ⟨boundary, one, adjacent, crossing, later, N, trace, completed, targetFull,
    regular, noTwo, count, labels, indices, sel, lower, sameCutoff, lower.stopping, empty, ordered, ?_⟩
  intro absent five six hierarchy d originalD small presentations contact D reductionOne candidate convention
    cTwo cThree cFour cEight threePower fourPower fivePower large eightOrder scale lowest Y A closed free nativeD
  have forestUpper : N.data.incidence.IsForestIn N.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU) := by
    have selected : one ∈ chosen := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    have result := forests one selected sel.thinIndex
    change N.data.incidence.IsForestIn N.wellFormed.bondOrientation
      (R.atomsAtThin ⟨sel.layerOne, sel.thinIndex⟩)
    rw [sameCutoff]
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
  have currentContact := q1218_actual_prefix_regularContact trace presentations originalD.eps
    (fun e => (originalD.x e, originalD.v e), originalD.t) contact
    N.wellFormed.definition73AtomBranchPresentationFamily
  have result := q1217_initialGain_actual_half_none_original_factor_gain M N gain member trace chosen count
    R empty cap ordered zeroClosed positiveFibers (fun layer => (zero layer).2) sel lower absent
    five six reduction L layerCap thin hierarchy candidate regular noTwo targetFull forestUpper
    D small N.wellFormed.definition73AtomBranchPresentationFamily currentContact reductionOne convention
    cTwo cThree cFour threePower fourPower fivePower large cEight eightOrder scale
  exact ⟨q1218_actual_prefix_splittingData_phase trace originalD presentations contact, result⟩

end Boltzmann.HardSphere
