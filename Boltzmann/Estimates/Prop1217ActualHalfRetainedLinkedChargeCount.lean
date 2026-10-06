module

public import Boltzmann.Estimates.Prop1217ActualHalfLinkedChargedTally
public import Boltzmann.Estimates.Prop1217ActualOriginalLinkChargeIdentity
public import Boltzmann.Estimates.Prop1217ActualHalfSupportCharges
public import Boltzmann.Estimates.Prop1217ActualReachedPairGeometry

/-!
# Actual retained original LINK charges on one selected half tally

Choose the same outside/sweep prefix and one forest tail before physical
data. The literal original identity candidate supplies injective first-end
charges for the linked retained lines. A nonempty reached partner receives
an actual inherited-LINK good-or-33A witness on this same tally. Each
unordered pair receives at most two source charges, and each elementary
step meets at most eight pairs. EMPTY or unreached partners retain their
explicit two-times-endpoint debt. The same selected tally also retains
the actual bottom-port owner degree and piece-shape law for unary charges.
No final error budget is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.Section10
open MoleculeData.GeneralCutComponents

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

private theorem original_source_charge_count
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (A : AtomSubmolecule M.data)
    (closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {ι : Type*} [Fintype ι]
    (charge : ι → q1217ActualFreeEffectiveEdge M lowest A candidate)
    (first second : ι → (generalCutOutputData M.data M.wellFormed A true).incidence.BottomEnd)
    (firstInjective : Function.Injective first)
    (pairs : ∀ p, q1217ActualFreeEffectiveEndpoints M lowest A closed candidate (charge p) =
      Sym2.mk (first p) (second p))
    {d : ℕ} (D : (generalCutOutputData M.data M.wellFormed A true).incidence.SplittingData d)
    (T : (generalCutOutputData M.data M.wellFormed A true).incidence.proposition1217Tally)
    (witnesses : ∀ p, ∃ sa ∈ T.steps,
      ((generalCutOutputData M.data M.wellFormed A true).incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData D T) ∨
        (generalCutOutputData M.data M.wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∃ ending ∈ q1217ActualFreeEffectiveEndpoints M lowest A closed candidate (charge p),
        (sa.2 ∩ (generalCutOutputData M.data M.wellFormed A true).incidence.segmentAtoms ending.val).Nonempty) :
    Fintype.card ι ≤ 16 * T.steps.countP (fun sa => decide
      ((generalCutOutputData M.data M.wellFormed A true).incidence.IsGoodPiece sa.1 sa.2
        (q1217_actual_tally_splittingData D T) ∨
        (generalCutOutputData M.data M.wellFormed A true).incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  let native := (generalCutOutputData M.data M.wellFormed A true).incidence
  let endpoints := fun p => q1217ActualFreeEffectiveEndpoints M lowest A closed candidate (charge p)
  have pairFibers (pair : Sym2 native.BottomEnd) :
      (Finset.univ.filter fun p : ι => endpoints p = pair).card ≤ 2 := by
    induction pair using Sym2.inductionOn with
    | hf left right =>
      have subset : (Finset.univ.filter fun p : ι => endpoints p = Sym2.mk left right).image first ⊆
          ({left, right} : Finset native.BottomEnd) := by
        intro ending member
        obtain ⟨p, inFiber, rfl⟩ := Finset.mem_image.mp member
        have equal := (pairs p).symm.trans (Finset.mem_filter.mp inFiber).2
        rcases Sym2.eq_iff.mp equal with aligned | swapped
        · rw [aligned.1]
          exact Finset.mem_insert_self _ _
        · rw [swapped.1]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have bound := (Finset.card_le_card subset).trans Finset.card_le_two
      rwa [Finset.card_image_of_injective _ firstInjective] at bound
  choose step member qualified hit using witnesses
  have fibers (sa : Finset native.Atom × Finset native.Atom) :
      (Finset.univ.filter fun p : ι => step p = sa).card ≤ 16 := by
    let fiber := Finset.univ.filter fun p : ι => step p = sa
    by_cases present : sa ∈ T.steps
    · have imageSubset : fiber.image endpoints ⊆
          q1217PieceEffectivePairs native (q1217ActualFreeEffectivePairs M lowest A closed candidate) sa.2 := by
        intro pair included
        obtain ⟨p, inFiber, rfl⟩ := Finset.mem_image.mp included
        have same := (Finset.mem_filter.mp inFiber).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨charge p, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa only [same] using hit p
      have imageBound : (fiber.image endpoints).card ≤ 8 :=
        (Finset.card_le_card imageSubset).trans
          (q1217_actual_free_effective_piece_capacity M lowest A closed candidate
            sa.1 sa.2 (T.elementary sa present))
      have chargeBound : fiber.card ≤ 2 * (fiber.image endpoints).card := by
        apply Finset.card_le_mul_card_image (f := endpoints) fiber 2
        intro pair _member
        have subset : (fiber.filter fun p => endpoints p = pair) ⊆
            Finset.univ.filter (fun p : ι => endpoints p = pair) := by
          intro p included
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp included).2⟩
        exact (Finset.card_le_card subset).trans (pairFibers pair)
      exact chargeBound.trans (Nat.mul_le_mul_left 2 imageBound)
    · have empty : fiber = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p included
        exact present ((Finset.mem_filter.mp included).2 ▸ member p)
      change fiber.card ≤ 16
      rw [empty, Finset.card_empty]
      exact Nat.zero_le _
  have count : (Finset.univ : Finset ι).card ≤ 16 * T.steps.countP (fun sa => decide
      (native.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) ∨
        native.PieceIsThirtyThreeA sa.1 sa.2)) := by
    apply q1217_card_le_mul_countP T.steps_nodup (f := step)
    · exact fun p _member => member p
    · exact fun p _member => decide_eq_true (qualified p)
    · exact fibers
  simpa only [Finset.card_univ] using count

/-- A single actual half tally pays the original linked retained source
count, with every EMPTY or unreached partner kept as a literal endpoint
debt. The same tally carries the actual retained bottom-port owner law.
The tally choice precedes all dimensions and physical data. -/
theorem q1217_actual_half_none_uniform_retained_linked_bottom_owner_charge_count
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (regular : M.data.incidence.IsRegular) (noTwo : M.data.incidence.NoTwoOvSegments)
    (full : M.data.IsFull) (loopless : M.data.LinksLoopless)
    (degree : M.data.AtMostTwoLinksPerEnd) (R : M.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper M R gamma K)
    (forestUpper : M.data.incidence.IsForestIn M.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R M.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines M sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU
    let _closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed M.data R empty ordered sel.zetaU
    let free := generalCutOutputData M.data M.wellFormed A true
    let atoms := generalCutOutputAtomEquiv M.data M.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement M.data M.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let bad := Finset.univ.filter (fun ending : M.data.incidence.BottomEnd =>
      (∃ link : M.data.incidence.Link, ending ∈ M.data.links.linkEnds link) ∧
        (M.data.incidence.edgeForm ending.val = .emptyEnd ∨
          ¬ M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)))
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ M.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ M.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ e : free.incidence.BottomEnd, free.incidence.edgeForm e.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry e.val → free.incidence.SegmentIntact P.remaining e.val) ∧
      (∀ sa ∈ tail.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ M.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        M.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact entry e.val →
        free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact entry e.val →
        ∀ p : free.incidence.Port, free.incidence.portEdge p = e.val → free.incidence.portAtom p ∈ sa.2 →
          3 ≤ free.incidence.degreeIn sa.1 (free.incidence.portAtom p) ∧
            (free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
              free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) ∧
      (∀ (d : ℕ) (D : M.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        (q1217HalfLinkedRetained sel).card ≤
          16 * T.steps.countP (fun sa => decide (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) + 2 * bad.card) ∧
      ∀ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
        ∀ (d : ℕ) (D : M.data.incidence.SplittingData d)
          (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
          (_contact : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
            (presentations atom).definition73RegularContactStateSet D.eps),
          let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
          (q1217ActualSupportedNearEdges M lowest A _closed candidate entry D).card ≤
            8 * T.steps.countP (fun sa => decide
              (free.incidence.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData nativeD T) ∨
                free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
  intro Y A closed free atoms nativeY view entry bad
  obtain ⟨P, tail, middle, start, keep, four, terminal, prefixBudget, noB, no44, tailBudget,
    survival, tailFirstShapes, fullStart, fullSteps, fullCost, fullBudget, shapes, firstShapes, wholeOwner, physical, rawNear⟩ :=
    q1217_actual_half_none_uniform_linked_bottom_owner_tally M lowest regular noTwo full R empty ordered
      sel forestUpper
  let T := P.appendTally tail middle
  let candidate := q1217OriginalLinkIdentityReplacement M lowest loopless degree
  let chosen := q1217HalfLinkedRetained sel
  obtain ⟨first, second, firstInjective, geometry, exceptions⟩ :=
    q1217_half_effective_retained_charges lowest empty ordered sel candidate
  let good := Finset.univ.filter (fun p : {p // p ∈ chosen} => second p ∉ bad)
  have firstReached (p : {p // p ∈ chosen}) :
      M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge (first p).val) :=
    q1217_half_supported_line_reaches_band R sel p.val (Finset.mem_filter.mp p.property).1
      _ (geometry p).2.2.2
  have secondIncident (p : {p // p ∈ chosen}) :
      ∃ link : M.data.incidence.Link, second p ∈ M.data.links.linkEnds link := by
    have paired := (geometry p).2.2.1
    rw [q1217_actual_original_link_identity_bottom_pairs] at paired
    obtain ⟨link, endpoints⟩ := (InitialLinkData.mem_linkPairFinset _ _).mp paired
    refine ⟨link, ?_⟩
    rw [endpoints]
    exact Sym2.mem_mk_right _ _
  have secondValid (p : {p // p ∈ good}) :
      M.data.incidence.edgeForm (second p.val).val ≠ .emptyEnd ∧
        M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge (second p.val).val) := by
    have excluded : second p.val ∉ bad := (Finset.mem_filter.mp p.property).2
    have valid : ¬ (M.data.incidence.edgeForm (second p.val).val = .emptyEnd ∨
        ¬ M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge (second p.val).val)) := by
      intro invalid
      exact excluded (Finset.mem_filter.mpr ⟨Finset.mem_univ _, secondIncident p.val, invalid⟩)
    exact ⟨fun isEmpty => valid (Or.inl isEmpty), by
      by_contra notReached
      exact valid (Or.inr notReached)⟩
  let embed := q1217ActualReachedBottomEmbedding M.data M.wellFormed A closed
  let firstNative (p : {p // p ∈ good}) := embed ⟨first p.val, firstReached p.val⟩
  let secondNative (p : {p // p ∈ good}) := embed ⟨second p.val, (secondValid p).2⟩
  have nativeFirstInjective : Function.Injective firstNative := by
    intro p q same
    exact Subtype.ext (firstInjective (congrArg Subtype.val (embed.injective same)))
  have identities (p : {p // p ∈ good}) :
      ∃ edge : q1217ActualFreeEffectiveEdge M lowest A candidate,
        initialLinkReplacementBottomEndpoints M lowest candidate edge.val =
          Sym2.mk (first p.val) (second p.val) ∧
        q1217ActualFreeEffectiveEndpoints M lowest A closed candidate edge =
          Sym2.mk (firstNative p) (secondNative p) :=
    q1217_exists_actual_reached_pair_identity M lowest A closed candidate
      ⟨first p.val, firstReached p.val⟩ ⟨second p.val, (secondValid p).2⟩ (geometry p.val).2.2.1
  choose charge _originalPairs nativePairs using identities
  refine ⟨P, tail, middle, start, keep, four, terminal, prefixBudget, noB, no44, tailBudget,
    survival, tailFirstShapes, fullStart, fullSteps, fullCost, fullBudget, shapes, firstShapes, wholeOwner, ?_, rawNear⟩
  intro d D nativeD inherited actual
  have linked := (physical d D).2
  have goodCount : good.card ≤ 16 * T.steps.countP (fun sa => decide
      (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
    have count : Fintype.card {p // p ∈ good} ≤ 16 * T.steps.countP (fun sa => decide
        (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) := by
      apply original_source_charge_count M lowest A closed candidate charge firstNative secondNative
        nativeFirstInjective nativePairs inherited T
      intro p
      have actualGeometry := q1217_actual_reached_support_pair_geometry M lowest R empty ordered sel candidate
        p.val.val (Finset.mem_filter.mp p.val.property).1 (first p.val) (second p.val)
        (geometry p.val).1 (secondValid p).1 (Ne.symm (geometry p.val).2.1)
        (geometry p.val).2.2.1 (geometry p.val).2.2.2 (secondValid p).2 D
      obtain ⟨distinct, firstNonempty, secondNonempty, intact, _distance, _identity⟩ := actualGeometry
      have rawPair := q1217_actual_original_link_identity_free_pair M lowest loopless degree A closed (charge p)
      rw [nativePairs p] at rawPair
      obtain ⟨sa, member, qualified, n, hit⟩ := linked (firstNative p) (secondNative p)
        distinct firstNonempty secondNonempty intact rawPair
      obtain ⟨inPiece, onSegments⟩ := Finset.mem_inter.mp hit
      refine ⟨sa, member, qualified, ?_⟩
      rw [nativePairs p]
      rcases Finset.mem_union.mp onSegments with onFirst | onSecond
      · exact ⟨firstNative p, Sym2.mem_mk_left _ _, n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
      · exact ⟨secondNative p, Sym2.mem_mk_right _ _, n, Finset.mem_inter.mpr ⟨inPiece, onSecond⟩⟩
    simpa only [Fintype.card_coe] using count
  have badCount := exceptions bad
  have partition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {p // p ∈ chosen})) (fun p => second p ∈ bad)
  have total : chosen.card = good.card + (Finset.univ.filter fun p : {p // p ∈ chosen} => second p ∈ bad).card := by
    rw [Finset.card_univ, Fintype.card_coe chosen] at partition
    exact partition.symm.trans (Nat.add_comm _ _)
  change chosen.card ≤ _
  rw [total]
  exact Nat.add_le_add goodCount badCount


/-- Compatibility entry point for the original linked source-count packet.
It uses the owner count core once and forgets the additional owner law and raw near bound. -/
theorem q1217_actual_half_none_uniform_retained_linked_charge_count
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (regular : M.data.incidence.IsRegular) (noTwo : M.data.incidence.NoTwoOvSegments)
    (full : M.data.IsFull) (loopless : M.data.LinksLoopless)
    (degree : M.data.AtMostTwoLinksPerEnd) (R : M.data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, M.data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    {gamma : ℕ} {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper M R gamma K)
    (forestUpper : M.data.incidence.IsForestIn M.wellFormed.linePathWellFormed.bondOrientation
      (R.atomsAtThin sel.zetaU)) :
    let Y := proposition1213Y R M.wellFormed.linePathWellFormed.bondOrientation
      (q1213BoundaryLines M sel.boundary) sel.lineSet none sel.zetaU
    let A := R.atomsThinIcc (layerSelectionLowestThin M.data.layers.bounds) sel.zetaU
    let _closed : ∀ {ancestor descendant : M.data.incidence.Atom}, ancestor ∈ A →
      M.data.incidence.IsDescendant descendant ancestor → descendant ∈ A :=
        q1217_actual_half_band_descendant_closed M.data R empty ordered sel.zetaU
    let free := generalCutOutputData M.data M.wellFormed A true
    let atoms := generalCutOutputAtomEquiv M.data M.wellFormed A true
    let nativeY := Finset.univ.filter (fun a : free.incidence.Atom => (atoms a).val ∈ Y)
    let view := q1215_actual_output_thin_refinement M.data M.wellFormed A true R
    let entry := Finset.univ \ (view.atomsThinIio sel.zetaU \ nativeY)
    let bad := Finset.univ.filter (fun ending : M.data.incidence.BottomEnd =>
      (∃ link : M.data.incidence.Link, ending ∈ M.data.links.linkEnds link) ∧
        (M.data.incidence.edgeForm ending.val = .emptyEnd ∨
          ¬ M.data.incidence.LineIntersectsAtomSet A (M.data.incidence.lineOfEdge ending.val)))
    ∃ (P : free.incidence.proposition1217Run) (tail : free.incidence.proposition1217Tally)
        (middle : tail.start = P.remaining),
      P.start = Finset.univ ∧ nativeY ⊆ P.remaining ∧
      (∀ a ∈ nativeY, free.incidence.degreeIn P.remaining a = 4) ∧
      (∀ a ∈ P.remaining, free.incidence.degreeIn P.remaining a ≠ 2) ∧
      P.fourCount ≤ M.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) ∧
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ M.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ e : free.incidence.BottomEnd, free.incidence.edgeForm e.val ≠ .emptyEnd →
        free.incidence.SegmentIntact entry e.val → free.incidence.SegmentIntact P.remaining e.val) ∧
      (∀ sa ∈ tail.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      let T := P.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = P.steps ++ tail.steps ∧
      T.fourCount = P.fourCount + tail.fourCount ∧
      T.fourCount ≤ M.data.incidence.bondComponentNumber (R.atomsThinIio sel.zetaU \ Y) +
        M.data.incidence.bondComponentNumber (R.atomsAtThin sel.zetaU) ∧
      (∀ sa ∈ T.steps, free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ T.steps, ∀ e : free.incidence.BottomEnd,
        free.incidence.edgeForm e.val ≠ .emptyEnd → free.incidence.SegmentIntact entry e.val →
        free.incidence.SegmentIntact sa.1 e.val →
        (sa.2 ∩ free.incidence.segmentAtoms e.val).Nonempty →
        free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 ∨
          free.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ (d : ℕ) (D : M.data.incidence.SplittingData d),
        let nativeD := p1218_actual_output_splittingData M.data M.wellFormed A true D
        let inherited := q1217_inherited_link_splittingData nativeD free.links
        let actual := q1217_actual_tally_splittingData inherited T
        (q1217HalfLinkedRetained sel).card ≤
          16 * T.steps.countP (fun sa => decide (free.incidence.IsGoodPiece sa.1 sa.2 actual ∨
            free.incidence.PieceIsThirtyThreeA sa.1 sa.2)) + 2 * bad.card := by
  intro _Y _A _closed _free _atoms _nativeY _view _entry _bad
  obtain ⟨P, tail, middle, start, keep, four, terminal, prefixBudget, noB, no44, tailBudget,
    survival, tailFirstShapes, fullStart, fullSteps, fullCost, fullBudget, shapes, firstShapes,
    _wholeOwner, count, _rawNear⟩ :=
    q1217_actual_half_none_uniform_retained_linked_bottom_owner_charge_count M lowest regular noTwo
      full loopless degree R empty ordered sel forestUpper
  exact ⟨P, tail, middle, start, keep, four, terminal, prefixBudget, noB, no44, tailBudget,
    survival, tailFirstShapes, fullStart, fullSteps, fullCost, fullBudget, shapes, firstShapes, count⟩

end

end Boltzmann.HardSphere
