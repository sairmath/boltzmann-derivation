module

public import Boltzmann.Estimates.Prop97ActualRecLargeTailComponentBudget
public import Boltzmann.Molecule.Cutting.Prop1215ActualCurrentUpDownComposition
public import Boltzmann.Molecule.Cutting.Prop1215ActualThinBandGeometry
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyShapeContext
public import Boltzmann.Estimates.Prop1213ActualThinConvexity

/-!
# The complement of a marked union in a thin band (cc, P12.11 / P12.5)

Locked arXiv:2408.07818v3, proofs of Proposition 12.5 (printed p. 132: "Cut
`Q` as free, then cut `M_{>ℓ'}` as free from `M \ Q` and cut it into
elementary molecules using UP; then cut `M_{<ℓ'} ∪ (M_{ℓ'} \ Q)` into
elementary molecules using DOWN") and Proposition 12.11 (printed p. 141, the
same steps for `Y`).

Let `Q` be a union of components of a closed thin band `[lo, hi]` of an actual
refined full molecule (a subset of the band closed under its bonds, such as a
`p1211MarkedUnion`).
After `Q` is cut, the atoms strictly above `hi` go UP and the rest of the
complement (the band outside `Q` and everything below `lo`) goes DOWN:

* `c12_band_complement_directions`: the two entry conditions, read from the
  full source and the thin parent order;
* `c12_band_complement_tally`: one complete tally of the complement after any
  prefix, with `#{4} ≤ #comp(M_{>hi}) + #(full degree-4 components)`;
* `c12_recLarge_above_thin_component_budget`: on the recollision-large prefix,
  the components strictly above any thin layer number at most
  `|H| + 2σ + 2(Γ+1) Σ_{ℓ'>ℓ1} R_{ℓ'}` (the PL argument, through the
  published upper-only ascent inventory).

The band and `Q` are arbitrary: Case B of Proposition 12.11 uses the marked
union `Y` of `[bot, plus]`, and its `J_1` and `J_up` replacements use the
selected components of a single original layer.

Nonclaims: no Word, goodness or payment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open scoped BigOperators

noncomputable section

/-- **The entry conditions of the complement.**  Atoms strictly above the
band go UP; the band outside the marked union and everything below go
DOWN. -/
theorem c12_band_complement_directions
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lo hi : ThinLayer data.layers.bounds) (Q : Finset data.incidence.Atom)
    (markedSubset : Q ⊆ R.atomsThinIcc lo hi)
    (markedClosed : p1211ClosedIn data.incidence Q (R.atomsThinIcc lo hi)) :
    let M := data.incidence
    let S : Finset M.Atom := Finset.univ \ Q
    let U := R.atomsThinIoi hi
    U ⊆ S ∧ M.NoCTopFixedEndIn S U ∧ M.NoCBottomFixedEndIn (S \ U) (S \ U) := by
  classical
  intro M S U
  let A := R.atomsThinIcc lo hi
  have path := wf.linePathWellFormed
  have survives (a : M.Atom) : a ∉ R.deleted := by
    rw [empty]
    exact Finset.notMem_empty a
  have originalNoFixed (p : M.Port) : M.portForm Finset.univ p ≠ .nonemptyEnd .fixed := by
    rw [M.portForm_univ]
    exact M.isFull_iff_no_fixedEnd.mp full _
  have highNotBand (a : M.Atom) (high : hi.Lt (R.thinLayer a)) : a ∉ A := by
    intro inBand
    have upper := ((R.mem_atomsThinIcc lo hi a).mp inBand).2.2
    exact (ThinLayer.not_lt_iff_le hi (R.thinLayer a)).mpr upper high
  have upInside : U ⊆ S := by
    intro a member
    have high := ((R.mem_atomsThinIoi hi a).mp member).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
      fun marked => highNotBand a high (markedSubset marked)⟩
  refine ⟨upInside, ?_, ?_⟩
  · intro p member kind side fixed
    obtain ⟨b, _, absent, parent, _, _, _⟩ :=
      M.exists_cut_ovParent_of_newlyFixed_top path (Finset.subset_univ _)
        kind side (upInside member) (originalNoFixed p) fixed
    have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
    have mono := q1215_thin_parent_path_order M R ordered along
    have high := ((R.mem_atomsThinIoi hi _).mp member).2
    apply absent
    exact upInside ((R.mem_atomsThinIoi hi b).mpr
      ⟨survives b, ThinLayer.lt_of_lt_of_le high mono⟩)
  · intro p member kind side fixed
    obtain ⟨b, _, absent, parent, _, _, _⟩ :=
      M.exists_cut_ovChild_of_newlyFixed_bottom path (Finset.subset_univ _)
        kind side member (originalNoFixed p) fixed
    have along := M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parent)
    have mono := q1215_thin_parent_path_order M R ordered along
    obtain ⟨inS, notUp⟩ := Finset.mem_sdiff.mp member
    have aUnmarked : M.portAtom p ∉ Q := (Finset.mem_sdiff.mp inS).2
    have aLow : (R.thinLayer (M.portAtom p)).Le hi := by
      apply (ThinLayer.not_lt_iff_le hi (R.thinLayer (M.portAtom p))).mp
      intro high
      exact notUp ((R.mem_atomsThinIoi hi _).mpr ⟨survives _, high⟩)
    -- The cut child is not above `hi`, so it is marked.
    have bMarked : b ∈ Q := by
      by_contra unmarked
      apply absent
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, unmarked⟩, ?_⟩
      intro up
      have high := ((R.mem_atomsThinIoi hi b).mp up).2
      exact (ThinLayer.not_lt_iff_le hi (R.thinLayer b)).mpr
        (ThinLayer.le_trans mono aLow) high
    have bBand : b ∈ A := markedSubset bMarked
    have bLower : lo.Le (R.thinLayer b) := ((R.mem_atomsThinIcc lo hi b).mp bBand).2.1
    -- Every atom on the parent path down to the marked child is in the band,
    -- hence marked by closedness.
    have marked : ∀ c, Relation.TransGen M.Parent c b → (R.thinLayer c).Le hi → c ∈ Q := by
      intro c chain
      induction chain using Relation.TransGen.head_induction_on with
      | single step =>
          intro cLow
          have cBand : _ ∈ A := (R.mem_atomsThinIcc lo hi _).mpr
            ⟨survives _, ThinLayer.le_trans bLower (ordered _ _ step), cLow⟩
          exact markedClosed b bMarked _ cBand (Or.inr step)
      | head step rest ih =>
          intro cLow
          have restOrder := q1215_thin_parent_path_order M R ordered rest
          have nextLow := ThinLayer.le_trans (ordered _ _ step) cLow
          have nextMarked := ih nextLow
          have cBand : _ ∈ A := (R.mem_atomsThinIcc lo hi _).mpr
            ⟨survives _, ThinLayer.le_trans bLower
              (ThinLayer.le_trans restOrder (ordered _ _ step)), cLow⟩
          exact markedClosed _ nextMarked _ cBand (Or.inr step)
    exact aUnmarked (marked _ along aLow)

/-- **The complement tally.**  After any prefix ending with the optional
complement remainder, one complete UP/DOWN tally cuts the complement with no
`{33B}` or `{44}` piece and `#{4} ≤ #comp(M_{>hi}) + #(full degree-4
components inside the complement)`. -/
theorem c12_band_complement_tally
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b : data.incidence.Atom, data.incidence.Parent a b →
      (R.thinLayer b).Le (R.thinLayer a))
    (lo hi : ThinLayer data.layers.bounds) (Q : Finset data.incidence.Atom)
    (markedSubset : Q ⊆ R.atomsThinIcc lo hi)
    (markedClosed : p1211ClosedIn data.incidence Q (R.atomsThinIcc lo hi)) :
    let M := data.incidence
    let S : Finset M.Atom := Finset.univ \ Q
    let U := R.atomsThinIoi hi
    ∃ T : M.proposition1217Tally,
      T.start = S ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ C ∈ q1217TallyComponents T,
        C.IsTwo ∨ C.IsThree ∨ C.IsFour ∨ C.IsThirtyThreeA) ∧
      GoodnessContext.fourCount (q1217TallyComponents T) = T.fourCount ∧
      T.fourCount ≤ M.bondComponentNumber U +
        (Finset.univ.filter (fun c : M.BondComponent Finset.univ =>
          (∀ a ∈ M.toyBondComponentAtoms Finset.univ c,
            M.degreeIn Finset.univ a = 4) ∧
          M.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      ∀ (d : ℕ) (prefix_ : M.CutMolecule)
        (restriction : Set (Definition73RealAssociatedVariables d M)),
        let tree := OperationTree.ofCuts M (Definition73RealAssociatedVariables d M)
          (T.steps.map Prod.snd) prefix_.length
        let branch := OperationTree.branchOfCuts M (Definition73RealAssociatedVariables d M)
          (T.steps.map Prod.snd) prefix_.length
        let state : OperationTree.State M (Definition73RealAssociatedVariables d M) :=
          ⟨prefix_ ++ CutMolecule.optional (CutComponent.remainderOf M S), restriction⟩
        tree.IsCuttingSequence ∧ tree.subCases = 1 ∧ branch.Legal state ∧
          branch.run state = ⟨prefix_ ++ q1217TallyComponents T, restriction⟩ := by
  classical
  intro M S U
  have regular : M.IsRegular := M.isRegular_of_isFull full
  obtain ⟨inside, noTop, noBottom⟩ :=
    c12_band_complement_directions data wf full R empty ordered lo hi Q markedSubset markedClosed
  obtain ⟨_upSteps, _upFin, _upT, _downFin, _t, _f, _p, _downT,
      _upOriginal, _downOriginal, _fixedT, T,
      _upRun, _upEmpty, _upStart, _recorded, _downRun, _downEmpty, _downStart, _downFour,
      _pStart, _pEnd, _pSteps, _qStart, _qSteps, _fixedStart, _fixedSteps, _fixedFour,
      _fixedNoB, _fixedNo44, start, _originalSteps, _originalFour, noB, no44, cost, shapes⟩ :=
    q1215_actual_current_up_down_source_tally data wf regular noTwo S U inside noTop noBottom
  refine ⟨T, start, noB, no44, shapes, ?_, ?_, cost, ?_⟩
  · intro C member
    obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp member
    rcases shapes sa inSteps with two | three | four | pairA
    · exact Or.inl ((CutComponent.piece_remainderOf_isTwo_iff M
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr two)
    · exact Or.inr (Or.inl ((CutComponent.piece_remainderOf_isThree_iff M
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr three))
    · exact Or.inr (Or.inr (Or.inl ((CutComponent.piece_remainderOf_isFour_iff M
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr four)))
    · exact Or.inr (Or.inr (Or.inr ((CutComponent.piece_remainderOf_isThirtyThreeA_iff M
        wf.linePathWellFormed wf.parentAcyclic regular sa.1 sa.2).mpr pairA)))
  · exact q1217_actual_tally_context_four_count wf.linePathWellFormed
      wf.parentAcyclic regular T
  · intro d prefix_ restriction
    have tail := q1217_actual_tally_operation_after_prefix
      (Definition73RealAssociatedVariables d M) T prefix_ restriction
    simpa only [start] using tail

/-- **The components strictly above a thin layer** on the recollision-large
prefix: the PL ascent from that thin layer to the top pays the root lines, the
prefix steps and the original ranks strictly above `ℓ1`. -/
theorem c12_recLarge_above_thin_component_budget
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (clauseB : ∀ layer, M.data.Definition320ClauseBAt M.wellFormed layer)
    (forests : ∀ layer, M.data.ExactLayerClusterGraphIsForest M.wellFormed layer)
    (trace : ODeletionPrefix M.data N.data) (one : AtomLayer M.data.layers.bounds)
    (L : ℕ) (K : LayerSelectionConstants)
    (indices : ∀ layer : AtomLayer N.data.layers.bounds,
      (N.data.layerCutMoleculeData N.wellFormed layer).incidence.Atom → ℕ)
    (actual : q97ActualRecLargeUpperThinSource M N trace one L parameters.recollisionCap K indices)
    (hi : ThinLayer N.data.layers.bounds) :
    let R := actualGlobalThinRefinement N.data N.wellFormed indices
    N.data.incidence.bondComponentNumber (R.atomsThinIoi hi) ≤ M.data.layers.rootLineNumber +
      2 * trace.stepCount + 2 * ((parameters.recollisionCap + 1) *
        (∑ layer : AtomLayer N.data.layers.bounds,
          if one.val < layer.val then
            layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer
          else 0)) := by
  classical
  intro R
  let ground := R.atomsThinIoi hi
  have survives (a : N.data.incidence.Atom) : a ∉ R.deleted := by
    rw [actual.empty]
    exact Finset.notMem_empty a
  have region : q1213AscentRegion N.data R parameters.recollisionCap ground
      hi.layer N.data.layers.bounds.top (hi.index + 1) := by
    refine ⟨AtomLayer.le_upper _, ?_, ?_, ?_, ?_, ?_⟩
    · apply q1213_actual_thin_region_remark105 N.data N.wellFormed R actual.empty
        actual.ordered ground (fun thin => hi.Lt thin)
      · intro atom
        simp only [ground, R.mem_atomsThinIoi]
      · intro first middle _last lower _upper increasing _decreasing
        exact ThinLayer.lt_of_lt_of_le lower increasing
    · intro atom _member
      rw [R.mem_survivors]
      exact survives atom
    · intro atom member
      have high := ((R.mem_atomsThinIoi hi atom).mp member).2
      have layerOf : (R.thinLayer atom).layer = N.data.layers.atomLayer atom := rfl
      refine ⟨?_, AtomLayer.le_upper _⟩
      rcases high with strict | ⟨same, _⟩
      · rw [← layerOf]
        exact strict.le
      · rw [← layerOf]
        exact same.le
    · intro atom member sameLayer
      have high := ((R.mem_atomsThinIoi hi atom).mp member).2
      rcases high with strict | ⟨_, index⟩
      · have layerOf : (R.thinLayer atom).layer = N.data.layers.atomLayer atom := rfl
        rw [layerOf] at strict
        omega
      · exact index
    · intro layer index above _below _cap bottom atom member
      have thin := (R.mem_atomsAtThin ⟨layer, index⟩ atom).mp member
      apply (R.mem_atomsThinIoi hi atom).mpr
      refine ⟨survives atom, ?_⟩
      rw [thin.2]
      rcases Nat.lt_or_ge hi.layer.val layer.val with strict | weak
      · exact Or.inl strict
      · have same : layer.val = hi.layer.val := le_antisymm weak above
        exact Or.inr ⟨same.symm, Nat.lt_of_succ_le (bottom same)⟩
  let C := q1213ActualAscentContext N.data R parameters.recollisionCap ground
    hi.layer N.data.layers.bounds.top (hi.index + 1) actual.cap region
  have charged := q97_actual_recLarge_upper_ascent_inventory (parameters := parameters)
    M N clauseB forests trace one L K indices actual ground hi.layer
    N.data.layers.bounds.top (hi.index + 1) region
  have bound := (ascComponentNumber_le C).trans (Nat.add_le_add_left charged _)
  have top : C.rline C.hi = N.data.layers.rootLines := by
    change N.data.layers.linesCrossingAt
      (ascLayerOf N.data.layers hi.layer N.data.layers.bounds.top.val) = _
    have same : ascLayerOf N.data.layers hi.layer N.data.layers.bounds.top.val =
        N.data.layers.bounds.top :=
      Subtype.ext (ascLayerOf_val hi.layer N.data.layers.bounds.top.property)
    rw [same, N.data.layers.linesCrossingAt_top_eq_rootLines]
  change N.data.incidence.bondComponentNumber ground ≤ _ at bound
  rw [top, q1213_actual_prefix_root_count trace] at bound
  simpa only [LayerData.rootLineNumber, Nat.add_assoc] using bound

end

end Boltzmann.HardSphere.Proposition97Qualified
