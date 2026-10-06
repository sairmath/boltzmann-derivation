module

public import Boltzmann.Estimates.Prop1217Remark102ForestLinks
public import Boltzmann.Estimates.Prop1217ActualHalfNoneUniformShapeNearCount

/-!
# Actual OWN link goodness without a near/far restriction

Read the actual internal replacement endpoint pairs along their literal
ov-segments. The degree bound belongs to these OWN pairs, never raw links.
The original source chooses ONE tally before the replacement or D, and
actual first-cut witnesses count distinct Remark 10.2 good pieces. No
position restriction or changed SplittingData.initialLink is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The explicit Remark 10.2 replacement relation at inherited variables. -/
def q1217Remark102Links (M : RawIncidence) (pairs : Finset (Sym2 M.BottomEnd))
    (e f : M.Edge) : Prop :=
  ∃ first second : M.BottomEnd, Sym2.mk first second ∈ pairs ∧
    M.SameMaximalOvSegment e first.val ∧ M.SameMaximalOvSegment f second.val

private theorem links_symmetric {M : RawIncidence} (pairs : Finset (Sym2 M.BottomEnd))
    (e f : M.Edge) (linked : q1217Remark102Links M pairs e f) :
    q1217Remark102Links M pairs f e := by
  obtain ⟨first, second, member, one, two⟩ := linked
  exact ⟨second, first, by rwa [Sym2.eq_swap], two, one⟩

private theorem links_inherited {M : RawIncidence} (pairs : Finset (Sym2 M.BottomEnd))
    (e f e' f' : M.Edge) (first : M.SameMaximalOvSegment e e')
    (second : M.SameMaximalOvSegment f f') (linked : q1217Remark102Links M pairs e f) :
    q1217Remark102Links M pairs e' f' := by
  obtain ⟨a, b, member, one, two⟩ := linked
  exact ⟨a, b, member, (M.sameMaximalOvSegment_symm first).trans one,
    (M.sameMaximalOvSegment_symm second).trans two⟩

/-- The actual count of pieces satisfying the explicit replacement-link
classification on this same tally, with its generated cut history. -/
noncomputable def q1217Remark102GoodCount {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally)
    (links : M.Edge → M.Edge → Prop) : ℕ := by
  classical
  exact T.steps.countP fun sa => decide
    (q1217Remark102IsGoodPiece M sa.1 sa.2 (q1217_actual_tally_splittingData D T) links)

/-- Supported actual OWN identities, without imposing any distance test. -/
noncomputable def q1217ActualSupportedEffectiveEdges (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (entry : Finset (generalCutOutputData M.data M.wellFormed A true).incidence.Atom) :
    Finset (q1217ActualFreeEffectiveEdge M lowest A candidate) := by
  classical
  let free := (generalCutOutputData M.data M.wellFormed A true).incidence
  exact Finset.univ.filter fun edge => ∃ first second : free.BottomEnd,
    first ≠ second ∧ free.edgeForm first.val ≠ .emptyEnd ∧ free.edgeForm second.val ≠ .emptyEnd ∧
    free.SegmentIntact entry first.val ∧
    q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge = Sym2.mk first second

private theorem uniform_linked_tally
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines source sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)))
    (d : ℕ) (D : source.data.incidence.SplittingData d)
    (_reductionOne : ∀ H : Finset source.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset source.data.incidence.Atom, B ⊆ H →
        source.data.incidence.PieceIsThirtyThreeA H B → source.data.incidence.IsGoodPiece H B D),
      let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
      ∀ first second : free.incidence.BottomEnd, first ≠ second →
        free.incidence.edgeForm first.val ≠ .emptyEnd →
        free.incidence.edgeForm second.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry first.val →
        Sym2.mk first second ∈ q1217ActualFreeEffectivePairs source lowest A
          (q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU) candidate →
        ∃ sa ∈ T.steps,
          q1217Remark102IsGoodPiece free.incidence sa.1 sa.2
            (q1217_actual_tally_splittingData nativeD T)
            (q1217Remark102Links free.incidence (q1217ActualFreeEffectivePairs source lowest A
              (q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU) candidate)) ∧
          (sa.2 ∩ (free.incidence.segmentAtoms first.val ∪
            free.incidence.segmentAtoms second.val)).Nonempty := by
  intro Y A free atoms nativeY view entry
  let wfFree := generalCutOutputData_wellFormed source.data source.wellFormed A true
  have regularFree := generalCutOutputData_isRegular source.data source.wellFormed A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments source.data source.wellFormed noTwo A true
  obtain ⟨nativeFull, _empty, _order, _whole⟩ := q1215_actual_free_band_thin_source source.data source.wellFormed full R ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  obtain ⟨_cuts, state, _outside, _sweep, P, _trace, _outsideStart, _outsideEnd, _sweepStart,
    _sweepEnd, _sweepSteps, _two, start, remaining, _steps, _cost, prefixBudget, prefixShapes,
    region, forest, noTop, keep, _freeY, four, terminal, segments⟩ :=
    q1217_actual_half_none_inner_prefix source lowest regular noTwo full R empty ordered sel forestUpper
  have convex := q1215_actual_thin_band_parent_convex source.data.incidence R empty ordered
    (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
  have forestRemaining : free.incidence.IsForestIn wfFree.linePathWellFormed.bondOrientation P.remaining :=
    remaining.symm ▸ forest
  have topRemaining : free.incidence.NoCTopFixedEndIn P.remaining P.remaining := remaining.symm ▸ noTop
  obtain ⟨tail, middle, noB, no44, tailBudget, fullStart, fullSteps, exactCost, good⟩ :=
    q1217_exists_remark102_forest_linked_tally free wfFree regularFree noTwoFree nativeFull
      wfFree.linePathWellFormed.bondOrientation P start forestRemaining topRemaining
  have count : (Finset.univ.filter (fun c : free.incidence.BondComponent Finset.univ =>
      (∀ a ∈ free.incidence.toyBondComponentAtoms Finset.univ c,
        free.incidence.degreeIn Finset.univ a = 4) ∧
        free.incidence.toyBondComponentAtoms Finset.univ c ⊆ P.remaining)).card ≤
      source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) :=
    q1217_actual_half_none_full_component_budget source R empty ordered sel P.remaining (remaining.symm ▸ region)
  have paid := tailBudget.trans count
  refine ⟨P, tail, middle, start, remaining.symm ▸ keep, ?_, ?_, prefixBudget,
    noB, no44, paid, fullStart, fullSteps, exactCost, ?_, ?_, ?_⟩
  · intro a selected
    rw [remaining]
    exact four a selected
  · intro a alive
    rw [remaining] at alive ⊢
    exact terminal a alive
  · rw [exactCost]
    exact Nat.add_le_add prefixBudget paid

  · intro sa member
    change sa ∈ P.steps ++ tail.steps at member
    rcases List.mem_append.mp member with before | later
    · exact prefixShapes sa before
    · rcases tail.elementary sa later with two | three | four | pair | pair44
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · refine Or.inr (Or.inr (Or.inr ?_))
        by_contra absent
        exact (List.countP_eq_zero.mp noB sa later) (decide_eq_true ⟨pair, absent⟩)
      · exact False.elim ((List.countP_eq_zero.mp no44 sa later) (decide_eq_true pair44))

  · intro candidate d D reductionOne nativeD
    have nativeReduction := q1218_actual_free_original_reductionOne source.data source.wellFormed regular A convex D reductionOne
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
        source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
      q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let pairs := q1217ActualFreeEffectivePairs source lowest A closed candidate
    let links := q1217Remark102Links free.incidence pairs
    intro first second distinct firstNonempty secondNonempty intact pair
    refine good d nativeD nativeReduction links (links_symmetric pairs) (links_inherited pairs)
      first second distinct firstNonempty secondNonempty ?_ ?_
    · rw [remaining]
      exact segments first firstNonempty intact
    · exact ⟨first, second, pair, free.incidence.sameMaximalOvSegment_refl _,
        free.incidence.sameMaximalOvSegment_refl _⟩

private theorem effective_good_count (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {d : ℕ} (D : (generalCutOutputData M.data M.wellFormed A true).incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (links : (generalCutOutputData M.data M.wellFormed A true).incidence.Edge →
      (generalCutOutputData M.data M.wellFormed A true).incidence.Edge → Prop)
    (selected : Finset (q1217ActualFreeEffectiveEdge M lowest A candidate))
    (witnesses : ∀ edge : {edge // edge ∈ selected}, ∃ sa ∈ T.steps,
      q1217Remark102IsGoodPiece (generalCutOutputData M.data M.wellFormed A true).incidence sa.1 sa.2
        (q1217_actual_tally_splittingData D T) links ∧
      ∃ ending ∈ q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge.val,
        (sa.2 ∩ (generalCutOutputData M.data M.wellFormed A true).incidence.segmentAtoms ending.val).Nonempty) :
    selected.card ≤ 8 * q1217Remark102GoodCount D T links := by
  let native := (generalCutOutputData M.data M.wellFormed A true).incidence
  let endpoints := fun edge : {edge // edge ∈ selected} =>
    q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge.val
  have injective : Function.Injective endpoints :=
    (q1217_actual_free_effective_endpoints_injective M lowest A closed candidate).comp Subtype.val_injective
  choose step member good hit using witnesses
  have fibers (sa : Finset native.Atom × Finset native.Atom) :
      (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa).card ≤ 8 := by
    by_cases present : sa ∈ T.steps
    · have subset : (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa).image endpoints ⊆
          q1217PieceEffectivePairs native (q1217ActualFreeEffectivePairs M lowest A closed candidate) sa.2 := by
        intro pair included
        obtain ⟨edge, inFiber, rfl⟩ := Finset.mem_image.mp included
        have same := (Finset.mem_filter.mp inFiber).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨edge.val, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa only [same] using hit edge
      have bound := (Finset.card_le_card subset).trans
        (q1217_actual_free_effective_piece_capacity M lowest A closed candidate sa.1 sa.2 (T.elementary sa present))
      rwa [Finset.card_image_of_injective _ injective] at bound
    · have empty : (Finset.univ.filter fun edge : {edge // edge ∈ selected} => step edge = sa) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro edge included
        exact present ((Finset.mem_filter.mp included).2 ▸ member edge)
      rw [empty, Finset.card_empty]
      exact Nat.zero_le _
  have count : (Finset.univ : Finset {edge // edge ∈ selected}).card ≤
      8 * q1217Remark102GoodCount D T links := by
    unfold q1217Remark102GoodCount
    apply q1217_card_le_mul_countP T.toproposition1217Run.steps_nodup (f := step)
    · exact fun edge _ => member edge
    · intro edge _
      exact decide_eq_true (good edge)
    · exact fibers
  simpa only [Finset.card_univ, Fintype.card_coe] using count

/-- The actual source chooses one cutting before D and the OWN candidate.
Every supported OWN identity has a witnessed Remark 10.2 good step, and
the genuine elementary-piece capacity gives the eight-to-one count. -/
theorem q1217_actual_half_none_remark102_count
    (source : LabeledMolecule) (lowest : source.data.layers.bounds.ellLo = 1)
    (regular : source.data.incidence.IsRegular) (noTwo : source.data.incidence.NoTwoOvSegments)
    (full : source.data.IsFull) (R : source.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, source.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper source R gamma K)
    (forestUpper : source.data.incidence.IsForestIn source.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R source.wellFormed.bondOrientation (q1213BoundaryLines source sel.boundary)
      sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin source.data.layers.bounds) sel.zetaU
    let closed : ∀ {ancestor descendant : source.data.incidence.Atom}, ancestor ∈ A →
      source.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed source.data R empty ordered sel.zetaU
    let free := generalCutOutputData source.data source.wellFormed A true
    let atoms := generalCutOutputAtomEquiv source.data source.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement source.data source.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    ∃ T : free.incidence.proposition1217Tally, T.start = Finset.univ ∧
      T.fourCount ≤ source.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        source.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
        free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet source)))
    (d : ℕ) (D : source.data.incidence.SplittingData d)
    (_reductionOne : ∀ H : Finset source.data.incidence.Atom, H ⊆ Finset.univ →
      ∀ B : Finset source.data.incidence.Atom, B ⊆ H →
        source.data.incidence.PieceIsThirtyThreeA H B → source.data.incidence.IsGoodPiece H B D),
      let nativeD := p1218_actual_output_splittingData source.data source.wellFormed A true D
      (q1217ActualSupportedEffectiveEdges source lowest A closed candidate entry).card ≤
        8 * q1217Remark102GoodCount nativeD T
          (q1217Remark102Links free.incidence (q1217ActualFreeEffectivePairs source lowest A closed candidate)) := by
  intro Y A closed free atoms nativeY view entry
  obtain ⟨P, tail, middle, _start, _keep, _four, _terminal, _prefixBudget, _noB, _no44,
    _tailBudget, fullStart, _fullSteps, _exactCost, fullBudget, shapes, good⟩ :=
    uniform_linked_tally source lowest regular noTwo full R empty ordered
      sel forestUpper
  let T := P.appendTally tail middle
  refine ⟨T, fullStart, fullBudget, shapes, ?_⟩
  intro candidate d D reductionOne nativeD
  apply effective_good_count source lowest A closed candidate nativeD T
  intro edge
  obtain ⟨first, second, distinct, firstNonempty, secondNonempty, intact, pair⟩ :=
    (Finset.mem_filter.mp edge.property).2
  obtain ⟨sa, member, actualGood, n, hit⟩ :=
    good candidate d D reductionOne first second distinct firstNonempty secondNonempty intact
      (Finset.mem_image.mpr ⟨edge.val, Finset.mem_univ _, pair⟩)
  obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
  refine ⟨sa, member, actualGood, ?_⟩
  rw [pair]
  rcases Finset.mem_union.mp onSegments with onFirst | onSecond
  · exact ⟨first, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
  · exact ⟨second, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩


end Boltzmann.HardSphere
