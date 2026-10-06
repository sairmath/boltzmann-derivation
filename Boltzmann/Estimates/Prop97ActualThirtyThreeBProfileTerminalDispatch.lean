module

public import Boltzmann.Estimates.Prop97ActualThirtyThreeBProfileAssembledWord
public import Boltzmann.Molecule.Cutting.Prop1218LowerGoodThirtyThreeB
public import Boltzmann.Molecule.Cutting.Definition94Toy
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses

/-!
The same assembled profile word has an actual terminal dispatch. Produced
codes are classified on their own output and support; an empty-qualified
code retains its whole remainder and supplies the original weak guard on
its genuine source support. No new tally, refiner or phase is executed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open Proposition97Qualified
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The actual complementary weak guard on the original physical state. -/
def q97ActualProfileWeakDominance
    {parameters : MoleculeData.Definition320Parameters} {M N : LabeledMolecule}
    (trace : ODeletionPrefix M.data N.data) (R : N.data.layers.Refinement)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (lowerLayer : ThinLayer N.data.layers.bounds)
    {d : ℕ} (originalD : M.data.incidence.SplittingData d) (cTwo cThree : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence) : Prop :=
  let Y := proposition1213Y R N.wellFormed.bondOrientation
    (q1213BoundaryLines N sel.boundary) sel.lineSet (some lowerLayer) sel.zetaU
  let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
    R lowerLayer sel.zetaU Y
  let V := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
    R lowerLayer sel.zetaU Y
  (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
    cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
      (N.data.incidence.definition1216WeakDegeneracyCount
        (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD state)) V : ℝ)

private abbrev nativePiece {F : MoleculeData}
    (sa : Finset F.incidence.Atom × Finset F.incidence.Atom) : F.incidence.CutComponent :=
  (CutComponent.remainderOf F.incidence sa.1).piece sa.2

private def parentPiece (N : LabeledMolecule) (A : Finset N.data.incidence.Atom)
    (sa : Finset (q97ActualNonweakProfileNative N A).incidence.Atom ×
      Finset (q97ActualNonweakProfileNative N A).incidence.Atom) :
    N.data.incidence.CutComponent :=
  (CutComponent.remainderOf N.data.incidence
    (Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N.data N.wellFormed A true)))).piece
      (sa.2.map (outputAtomEmbedding N.data N.wellFormed A true))

private theorem parent_allowed (N : LabeledMolecule) (regular : N.data.incidence.IsRegular)
    (A : Finset N.data.incidence.Atom)
    (V B : Finset (q97ActualNonweakProfileNative N A).incidence.Atom)
    (inside : B ⊆ V)
    (allowed : (nativePiece (F := q97ActualNonweakProfileNative N A) (V, B)).IsTwo ∨
      (nativePiece (F := q97ActualNonweakProfileNative N A) (V, B)).IsThree ∨
      (nativePiece (F := q97ActualNonweakProfileNative N A) (V, B)).IsFour ∨
      (nativePiece (F := q97ActualNonweakProfileNative N A) (V, B)).IsThirtyThree) :
    (parentPiece N A (V, B)).IsTwo ∨ (parentPiece N A (V, B)).IsThree ∨
      (parentPiece N A (V, B)).IsFour ∨ (parentPiece N A (V, B)).IsThirtyThree := by
  let F := q97ActualNonweakProfileNative N A
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let decode := fun a : F.incidence.Atom => (atoms a).val
  let D := A \ V.image decode
  let S := Finset.univ \ D
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  have injective : Function.Injective decode :=
    fun _ _ equal => atoms.injective (Subtype.ext equal)
  have selected (a : F.incidence.Atom) : decode a ∈ A :=
    of_decide_eq_true (atoms a).property
  have state : (Finset.univ.filter fun a : F.incidence.Atom => decode a ∉ D) = V := by
    ext a
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
  have parentRead : parentPiece N A (V, B) =
      (CutComponent.remainderOf N.data.incidence S).piece (B.image decode) := by
    simp only [parentPiece, Finset.map_eq_image]
    rfl
  change ((CutComponent.remainderOf F.incidence V).piece B).IsTwo ∨
    ((CutComponent.remainderOf F.incidence V).piece B).IsThree ∨
    ((CutComponent.remainderOf F.incidence V).piece B).IsFour ∨
    ((CutComponent.remainderOf F.incidence V).piece B).IsThirtyThree at allowed
  rw [CutComponent.piece_remainderOf_isTwo_iff F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF V B,
    CutComponent.piece_remainderOf_isThree_iff F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF V B,
    CutComponent.piece_remainderOf_isFour_iff F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF V B,
    CutComponent.piece_remainderOf_isThirtyThree_iff F.incidence wfF.linePathWellFormed
      wfF.parentAcyclic regularF V B] at allowed
  rw [parentRead, CutComponent.piece_remainderOf_isTwo_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular S _,
    CutComponent.piece_remainderOf_isThree_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular S _,
    CutComponent.piece_remainderOf_isFour_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular S _,
    CutComponent.piece_remainderOf_isThirtyThree_iff N.data.incidence
      N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular S _]
  rcases allowed with two | three | four | pair
  · obtain ⟨a, single, atTwo⟩ := two
    have inV : a ∈ V := inside (by rw [single]; simp)
    have survives : decode a ∉ D :=
      fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨a, inV, rfl⟩)
    have read := p1218_actual_free_twoAt N.data N.wellFormed regular A D
      Finset.sdiff_subset a survives (by rw [state]; simpa only [single] using atTwo)
    exact Or.inl ⟨decode a, by rw [single, Finset.image_singleton],
      by simpa only [single, Finset.image_singleton] using read⟩
  · have read := (p1218_lower_actual_free_piece_shapes N.data N.wellFormed regular
      A D Finset.sdiff_subset B (by rwa [state])).2 (Or.inl (by rwa [state]))
    exact Or.inr read
  · have read := (p1218_lower_actual_free_piece_shapes N.data N.wellFormed regular
      A D Finset.sdiff_subset B (by rwa [state])).2 (Or.inr (Or.inl (by rwa [state])))
    exact Or.inr read
  · have read := (p1218_lower_actual_free_piece_shapes N.data N.wellFormed regular
      A D Finset.sdiff_subset B (by rwa [state])).2 (Or.inr (Or.inr (by rwa [state])))
    exact Or.inr read

private theorem phase_inventory (N : LabeledMolecule) (regular : N.data.incidence.IsRegular)
    (full : N.data.IsFull) (thinR : N.data.layers.Refinement)
    (upper : ThinLayer N.data.layers.bounds) (A : Finset N.data.incidence.Atom)
    {d : ℕ} (D : N.data.incidence.SplittingData d) (tau : PositiveLayerWidth)
    (code : Fin (q1217ActualWeakSplitting
      (p1218_actual_output_splittingData N.data N.wellFormed A true D)).numCases)
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
    (no44 : T.fortyFourCount = 0) (phase : CutStaged d (.leaf N.data N.wellFormed))
    (L : ℕ) (packet : q97ActualNonweakProfileExecutionPacket N full thinR upper A
      D tau code gain T phase L) :
    ∀ branch : (CutStaged.normalize phase).Branch,
      ∀ X ∈ (branch.run (initialState (d := d) N.data)).molecule,
        (∃ S B : Finset N.data.incidence.Atom,
          X = (CutComponent.remainderOf N.data.incidence S).piece B) ∧
        (X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThree) := by
  let F := q97ActualNonweakProfileNative N A
  let wfF := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have regularF := generalCutOutputData_isRegular N.data N.wellFormed A regular true
  let support := q97ActualNonweakProfileSupport N A D tau code
  let initial : OperationTree.State F.incidence (Definition94Variables d F.incidence) :=
    ⟨CutMolecule.optional (CutComponent.remainderOf F.incidence Finset.univ), support⟩
  intro branch X member
  obtain ⟨_legal, native, _nativeLegal, _cells, history, valid, nativeSame, parentSame⟩ :=
    packet.phaseRead branch
  rw [parentSame] at member
  rcases List.mem_append.mp member with inFree | inFixed
  · obtain ⟨sa, inHistory, rfl⟩ := List.mem_map.mp inFree
    have inNative : nativePiece (F := F) sa ∈ (native.run initial).molecule := by
      rw [nativeSame]
      exact List.mem_map.mpr ⟨sa, inHistory, rfl⟩
    obtain ⟨refined, same⟩ := packet.programRead native
    rw [same] at inNative
    obtain ⟨_legal, _sound, _subset, _measurable, elementary, _four, _charge,
      _owned, origins⟩ := packet.refinerOutputs refined
    have nativeNo44 : ¬ (nativePiece (F := F) sa).IsFortyFour := by
      intro shape
      obtain ⟨m, n, different, atoms, _bond, _degrees⟩ := shape
      have size : 2 ≤ (nativePiece (F := F) sa).atoms.card := by
        rw [atoms, Finset.card_pair different]
      obtain ⟨old, inT, equal⟩ := List.mem_map.mp (origins _ inNative size)
      have raw : F.incidence.PieceIsFortyFour old.1 old.2 := by
        apply (CutComponent.piece_remainderOf_isFortyFour_iff F.incidence
          wfF.linePathWellFormed wfF.parentAcyclic regularF old.1 old.2).mp
        rw [equal]
        exact ⟨m, n, different, atoms, _bond, _degrees⟩
      exact (List.countP_eq_zero.mp no44 old inT) (decide_eq_true raw)
    have nativeAllowed : (nativePiece (F := F) sa).IsTwo ∨
        (nativePiece (F := F) sa).IsThree ∨ (nativePiece (F := F) sa).IsFour ∨
        (nativePiece (F := F) sa).IsThirtyThree := by
      rcases elementary _ inNative with two | three | four | pair | bad
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · exact Or.inr (Or.inr (Or.inr pair))
      · exact (nativeNo44 bad).elim
    exact ⟨⟨Finset.univ \ (A \ sa.1.map (outputAtomEmbedding N.data N.wellFormed A true)),
      sa.2.map (outputAtomEmbedding N.data N.wellFormed A true), rfl⟩,
      parent_allowed N regular A sa.1 sa.2 (valid sa inHistory).1 nativeAllowed⟩
  · obtain ⟨sa, inT, rfl⟩ := List.mem_map.mp inFixed
    refine ⟨⟨sa.1, sa.2, rfl⟩, ?_⟩
    rw [CutComponent.piece_remainderOf_isTwo_iff N.data.incidence N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic regular sa.1 sa.2,
      CutComponent.piece_remainderOf_isThree_iff N.data.incidence N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic regular sa.1 sa.2,
      CutComponent.piece_remainderOf_isFour_iff N.data.incidence N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic regular sa.1 sa.2,
      CutComponent.piece_remainderOf_isThirtyThree_iff N.data.incidence N.wellFormed.linePathWellFormed
        N.wellFormed.parentAcyclic regular sa.1 sa.2]
    rcases packet.fixedShapes sa inT with two | three | four | pairA
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pairA.1))

private theorem highest_c_end {M : RawIncidence} (path : M.LinePathWellFormed)
    {S A : Finset M.Atom} {a : M.Atom} (highest : M.IsHighestIn A a)
    (kind : M.atomKind a = .C) {p : M.Port}
    (owner : M.portAtom p = a) (side : M.portSide p = .top) :
    ∃ status, M.piecePortForm S A p = .nonemptyEnd status := by
  have notSeen : ∀ b ∈ A, ¬ M.SeesAtom p b := by
    intro b member sees
    have parent := M.ovParent_of_seesAtom_top side sees
    rw [owner] at parent
    exact highest.2 b member (M.precedes_of_ovParent path parent)
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · by_cases inside : M.SegmentIntact A (M.portEdge p)
    · rw [M.piecePortForm_of_inside intact inside]
      cases form : M.edgeForm (M.portEdge p) with
      | nonemptyEnd status => exact ⟨status, rfl⟩
      | emptyEnd => exact False.elim (M.edgeForm_ne_emptyEnd_of_edgeAtAtomOnSide
          path.emptyEndArity ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, owner, side, rfl⟩) form)
      | bond =>
          let edge : M.BondEdge := ⟨M.portEdge p, form⟩
          have ends := path.bondOrientation.parentVia_endpoints edge
          have member : path.bondOrientation.parentAtom edge ∈ A := by
            obtain ⟨q, qOwner, _, qEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp ends.2.1
            apply inside
            exact (M.mem_segmentAtoms _ _).mpr
              ⟨q, qOwner, qEdge ▸ M.sameMaximalOvSegment_refl _⟩
          exact False.elim (notSeen _ member
            (Or.inr ⟨side, M.portEdge p, ends.2.1, Relation.ReflTransGen.refl⟩))
    · exact ⟨.free, M.piecePortForm_eq_free intact inside (by
        rintro ⟨b, member, _, sees⟩
        exact notSeen b member sees)⟩
  · exact ⟨.fixed, (M.piecePortForm_of_broken intact).trans
      (M.portForm_of_broken_cAtom intact (owner ▸ kind))⟩

private theorem uniform_piece_b_good (N : LabeledMolecule)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (ctx : GoodnessContext d N.data.incidence)
    (S A : Finset N.data.incidence.Atom)
    (shape : ((CutComponent.remainderOf N.data.incidence S).piece A).IsThirtyThreeB)
    (readback : ∀ point ∈ ctx.restriction,
      ∃ L : Finset N.data.incidence.Atom, A ⊆ L ∧
        ∃ pointD : N.data.incidence.SplittingData d,
          pointD.eps = ctx.epsilon ∧
          (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
          N.data.incidence.definition1216WeakDegeneracyCount pointD L = 0) :
    ctx.IsGoodThirtyThreeB ((CutComponent.remainderOf N.data.incidence S).piece A) := by
  let M := N.data.incidence
  have raw := (CutComponent.piece_remainderOf_isThirtyThreeB_iff M
    N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular S A).mp shape
  have kinds := p1218_thirtyThreeB_atoms_C N.wellFormed.linePathWellFormed
    N.wellFormed.parentAcyclic regular noTwo raw
  obtain ⟨m, n, different, carrier, bond, _dm, _dn⟩ := raw.1
  have hm : m ∈ A := by rw [carrier]; simp
  have hn : n ∈ A := by rw [carrier]; simp
  have adjacent : M.OvAdjacent m n := by
    obtain ⟨p, _, owner, _, _, _, sees, _⟩ := bond
    cases side : M.portSide p with
    | bottom => exact Or.inl (by
        simpa only [owner] using M.ovParent_of_seesAtom_bottom side sees)
    | top => exact Or.inr (by
        simpa only [owner] using M.ovParent_of_seesAtom_top side sees)
  obtain ⟨a, highest⟩ := M.exists_isHighestIn N.wellFormed.parentAcyclic ⟨m, hm⟩
  obtain ⟨p, q, differentPorts, ports⟩ :=
    Finset.card_eq_two.mp (M.card_topPortsAt N.wellFormed.atomsHaveTwoTopPorts a)
  have hp := (M.mem_topPortsAt a p).mp (by rw [ports]; simp)
  have hq := (M.mem_topPortsAt a q).mp (by rw [ports]; simp)
  have differentEdges : M.portEdge p ≠ M.portEdge q := fun equal =>
    differentPorts (M.eq_of_portEdge_eq_of_portSide_eq N.wellFormed.linePathWellFormed
      equal (hp.2.trans hq.2.symm))
  have separation : ∀ point ∈ ctx.restriction,
      initialLinkFarFactor d ctx.epsilon ≤
        dist (point.1 (M.portEdge p)).2 (point.1 (M.portEdge q)).2 ∧
      initialLinkFarFactor d ctx.epsilon ≤ |point.2 m - point.2 n| := by
    intro point member
    obtain ⟨L, inside, pointD, epsilon, velocity, clock, zero⟩ := readback point member
    have noAtom : ¬ M.definition1216WeaklyDegenerateAtom pointD a := by
      intro weak
      have present := definition1216_mem_weaklyDegenerateAtoms.mpr ⟨inside highest.1, weak⟩
      have positive := Finset.card_pos.mpr ⟨a, present⟩
      unfold definition1216WeakDegeneracyCount at zero
      omega
    have noPair : ¬ M.definition1216WeaklyDegeneratePair pointD m n := by
      intro weak
      have present : ({m, n} : Finset M.Atom) ∈ M.definition1216WeaklyDegeneratePairs pointD L :=
        definition1216_mem_weaklyDegeneratePairs.mpr
          ⟨⟨by
              intro b memberB
              rcases Finset.mem_insert.mp memberB with rfl | memberB
              · exact inside hm
              · exact Finset.mem_singleton.mp memberB ▸ inside hn,
            by simp [different]⟩,
            m, by simp, n, by simp, weak⟩
      have positive := Finset.card_pos.mpr ⟨{m, n}, present⟩
      have counts : (M.definition1216WeaklyDegenerateAtoms pointD L).card +
          (M.definition1216WeaklyDegeneratePairs pointD L).card = 0 := zero
      omega
    have velocityGap : pointD.epsUpsilon < dist
        (pointD.v (M.portEdge p)) (pointD.v (M.portEdge q)) := by
      apply lt_of_not_ge
      intro near
      exact noAtom ⟨M.portEdge p, M.portEdge q, kinds a highest.1,
        (M.mem_edgesAtAtom _ _).mpr ⟨p, hp.1, rfl⟩,
        (M.mem_edgesAtAtom _ _).mpr ⟨q, hq.1, rfl⟩, differentEdges, near⟩
    have timeGap : pointD.epsUpsilon < |pointD.t m - pointD.t n| := by
      apply lt_of_not_ge
      intro near
      exact noPair ⟨different, adjacent, kinds m hm, kinds n hn, near⟩
    constructor
    · simpa only [SplittingData.epsUpsilon, epsilon, velocity,
        initialLinkFarFactor, initialLinkUpsilon, upsilon, Real.rpow_eq_pow] using velocityGap.le
    · simpa only [SplittingData.epsUpsilon, epsilon, clock,
        initialLinkFarFactor, initialLinkUpsilon, upsilon, Real.rpow_eq_pow] using timeGap.le
  have toy : M.ToyGoodThirtyThreeB d ctx.epsilon ctx.restriction S A :=
    ⟨raw, m, n, different, carrier, kinds m hm, kinds n hn, a, highest.1, p, q,
      hp.1, hq.1, differentEdges,
      highest_c_end N.wellFormed.linePathWellFormed highest (kinds a highest.1) hp.1 hp.2,
      highest_c_end N.wellFormed.linePathWellFormed highest (kinds a highest.1) hq.1 hq.2,
      fun point member => (separation point member).1,
      fun point member => (separation point member).2⟩
  have good := toyGoodThirtyThreeB_isGoodThirtyThreeB M
    N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic regular ctx.layers d
    ctx.epsilon ctx.restriction ctx.links toy
  cases ctx
  exact good

private theorem corrected_class_of_allowed (N : LabeledMolecule) {d : ℕ}
    (gain : InitialGainSet N.data) (ctx : GoodnessContext d N.data.incidence)
    (earlier : N.data.incidence.CutMolecule) (X : N.data.incidence.CutComponent)
    (allowed : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThree)
    (bGood : X.IsThirtyThreeB → ctx.IsGoodThirtyThreeB X) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X := by
  have old : ctx.IsGood earlier X ∨ ctx.IsNormal earlier X ∨ GoodnessContext.IsBad X := by
    rcases allowed with two | three | four | pair
    · exact Or.inr (Or.inl (Or.inl two))
    · by_cases good : ctx.IsGoodThree earlier X
      · exact Or.inl (Or.inl good)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨three, good⟩)))
    · exact Or.inr (Or.inr four)
    · by_cases pairA : X.IsThirtyThreeA
      · by_cases good : ctx.IsGoodThirtyThreeA X
        · exact Or.inl (Or.inr (Or.inl good))
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨pairA, good⟩)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (bGood ⟨pair, pairA⟩))))
  rcases old with good | normal | bad
  · exact Or.inl (InitialGainGoodness.Component.good_of_old gain ctx good)
  · rcases InitialGainGoodness.Component.old_normal_good_or_normal gain ctx normal with good | normal
    · exact Or.inl good
    · exact Or.inr (Or.inl normal)
  · exact Or.inr (Or.inr bad)

private def castBranch {M : RawIncidence} {V : Type}
    {first second : OperationTree M V} (same : first = second) (branch : first.Branch) :
    second.Branch := same ▸ branch

private theorem castBranch_run {M : RawIncidence} {V : Type}
    {first second : OperationTree M V} (same : first = second) (branch : first.Branch)
    (state : OperationTree.State M V) : (castBranch same branch).run state = branch.run state := by
  cases same
  rfl

private theorem castBranch_cells {M : RawIncidence} {V : Type}
    {first second : OperationTree M V} (same : first = second) (branch : first.Branch) :
    Branch.cells (castBranch same branch) = Branch.cells branch := by
  cases same
  rfl

private theorem assembled_active_readback {M N : LabeledMolecule}
    (gain : InitialGainSet M.data) {d : ℕ} {epsilon : ℝ}
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d epsilon)
    (trace : ODeletionPrefix M.data N.data)
    (splitting : Splitting (Definition73AllEdgeRealAssociatedVariables d M.data.incidence))
    (partMeasurable : ∀ code, MeasurableSet {state | splitting.Part code state})
    (phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin splitting.numCases)
    (cellMeasurable : MeasurableSet ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      input.full) ⁻¹' {state | splitting.Part code state}))
    (branch : (CutStaged.normalize (phases code)).Branch) :
    let assembled := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting partMeasurable
      phases code branch
    let binary := actualNonweakProfileCellWord gain d trace
      ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
        {state | splitting.Part code state}) cellMeasurable (phases code)
    ∃ active : Leaf binary,
      outputMolecule assembled leaf = outputMolecule binary active ∧
        goodnessContext input assembled leaf = goodnessContext input binary active := by
  intro assembled leaf binary
  let first : binary.preSplit.Branch := .split 0 .leaf
  have treeSame : binary.tree first = CutStaged.normalize (phases code) := by
    simp only [binary, first, actualNonweakProfileCellWord, ite_true]
  let active : Leaf binary := ⟨first, castBranch treeSame.symm branch⟩
  refine ⟨active, ?_, ?_⟩
  · change (branch.run (initialState (d := d) N.data)).molecule =
      ((castBranch treeSame.symm branch).run (initialState (d := d) N.data)).molecule
    rw [castBranch_run]
  · have cells : originalCell input assembled leaf = originalCell input binary active := by
      change (((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
        {state | splitting.Part code state}) ∩ Set.univ) ∩
          stageMap trace input.full ⁻¹' Branch.cells branch =
        ((if (0 : Fin 2) = 0 then
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
            {state | splitting.Part code state} else
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹'
            {state | splitting.Part code state})ᶜ) ∩ Set.univ) ∩
          stageMap trace input.full ⁻¹' Branch.cells (castBranch treeSame.symm branch)
      rw [ite_eq_left rfl, castBranch_cells]
    exact congrArg (fun cell : Set (Definition73RealAssociatedVariables d M.data.incidence) =>
      (⟨epsilon, definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
          (trace.target_isFull input.full) ''
        (stageMap trace input.full '' (input.support ∩ cell)),
        N.data.links, N.data.layers⟩ : GoodnessContext d N.data.incidence)) cells

private theorem leaf_phase_output (N : LabeledMolecule) {d : ℕ}
    (phase : CutStaged d (.leaf N.data N.wellFormed)) (same : phase = .leaf)
    (branch : (CutStaged.normalize phase).Branch) :
    (branch.run (initialState (d := d) N.data)).molecule =
      CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ) := by
  subst phase
  cases branch
  rfl

private theorem produced_code_classified
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data) (trace : ODeletionPrefix M.data N.data)
    (R : N.data.layers.Refinement) {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel) (full : N.data.IsFull)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (lowerLayer : ThinLayer N.data.layers.bounds) {d : ℕ}
    (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (partMeasurable : ∀ code : Fin
      (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD).numCases,
      MeasurableSet {state | (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
        (R.atomsThinIcc lowerLayer sel.zetaU) originalD).Part code state})
    (phases : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) originalD).numCases →
        CutStaged d (.leaf N.data N.wellFormed))
    (code : Fin (q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) originalD).numCases)
    (produced : q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full
      lowerLayer originalD input cTwo cThree cFour code (phases code)) :
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace
      (R.atomsThinIcc lowerLayer sel.zetaU) originalD
    let word := actualNonweakProfileAssembledWord gain input.full trace splitting partMeasurable phases
    ∀ branch : (CutStaged.normalize (phases code)).Branch,
      Classified input word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
        partMeasurable phases code branch) := by
  intro splitting word
  let A := R.atomsThinIcc lowerLayer sel.zetaU
  let D := q1218_actual_prefix_splittingData trace originalD
  dsimp only [q97ActualNonweakProfileProducedAtPhase] at produced
  obtain ⟨_reference, _qualifiedReference, _referencePart, _prefixRun, _tail, complete,
    _prefixStart, _tailStart, _completeStart, _steps, _four, _prefixFour, _prefixShapes, no44,
    originalPacket⟩ := produced
  rcases originalPacket with ⟨_originalCertificate, phasePacket⟩
  obtain ⟨cellMeasurable, _bound, execution, wordPacket⟩ := phasePacket
  obtain ⟨packet⟩ := execution
  rcases wordPacket with ⟨_legal, lowerRead⟩
  have inventory := phase_inventory N regular full R sel.zetaU A D input.tau code
    (q1217ActualOutputGain N.data N.wellFormed A (q1218ActualInitialGain trace gain) true)
    complete no44 (phases code) parameters.L packet
  intro branch
  let leaf := actualNonweakProfileAssembledLeaf gain input.full trace splitting
    partMeasurable phases code branch
  obtain ⟨active, outputSame, contextSame⟩ := assembled_active_readback gain input trace
    splitting partMeasurable phases code cellMeasurable branch
  have lowerAssembled : ∀ X ∈ outputMolecule word leaf,
      X.IsThirtyThreeB → ∀ point ∈ (goodnessContext input word leaf).restriction,
        ∃ L : Finset N.data.incidence.Atom, X.atoms ⊆ L ∧
          ∃ pointD : N.data.incidence.SplittingData d,
            pointD.eps = originalD.eps ∧
            (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
              N.data.incidence.definition1216WeakDegeneracyCount pointD L = 0 := by
    intro X member shape point inRestriction
    rw [outputSame] at member
    rw [contextSame] at inRestriction
    exact lowerRead active X member shape point inRestriction
  intro i X atIndex
  have member := List.mem_of_getElem? atIndex
  change X ∈ (branch.run (initialState (d := d) N.data)).molecule at member
  obtain ⟨⟨S, B, equal⟩, allowed⟩ := inventory branch X member
  apply corrected_class_of_allowed N (inheritedGain word leaf)
    (goodnessContext input word leaf) ((outputMolecule word leaf).take i) X allowed
  intro shape
  rw [equal] at shape ⊢
  apply uniform_piece_b_good N regular noTwo (goodnessContext input word leaf) S B shape
  intro point inRestriction
  have memberOutput : X ∈ outputMolecule word leaf := List.mem_of_getElem? atIndex
  have originalShape : X.IsThirtyThreeB := by rw [equal]; exact shape
  have read := lowerAssembled X memberOutput originalShape point inRestriction
  obtain ⟨L, inside, pointD, epsilonRead, velocityRead, clockRead, zero⟩ := read
  have atomsRead : (X : N.data.incidence.CutComponent).atoms = B :=
    (congrArg CutComponent.atoms equal).trans
      (CutComponent.piece_atoms (CutComponent.remainderOf N.data.incidence S) B)
  have subsetRead := congrArg (fun atoms : Finset N.data.incidence.Atom => atoms ⊆ L) atomsRead
  exact ⟨L, Eq.mp subsetRead inside, pointD, epsilonRead, velocityRead, clockRead, zero⟩

/-- Consume the same all-code word once. Its produced leaves are actually
classified; its fallback leaves read the genuine original weak guard on
source support, without claiming that their support is empty. -/
theorem q97_actual_thirtyThreeB_profile_terminal_dispatch
    {parameters : MoleculeData.Definition320Parameters} (M N : LabeledMolecule)
    (gain : InitialGainSet M.data)
    (member : (⟨M, gain⟩ : InitialGainMolecule).ExactIsFErrorRepresentativeBounded parameters)
    (one : AtomLayer M.data.layers.bounds) (trace : ODeletionPrefix M.data N.data)
    (budget : (trace.stepCount : ℤ) ≤ ∑ layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)),
      M.data.incidence.recollisionNumber M.wellFormed.bondOrientation (M.data.layers.atomsAt layer))
    (R : N.data.layers.Refinement) (empty : R.deleted = ∅)
    (cap : ∀ atom : N.data.incidence.Atom, R.index atom ≤ parameters.recollisionCap + 1)
    (ordered : ∀ first second : N.data.incidence.Atom, N.data.incidence.Parent first second →
      (R.thinLayer second).Le (R.thinLayer first))
    (forests : ∀ layer : AtomLayer M.data.layers.bounds, layer ∈ (Finset.univ.filter
        (fun layer : AtomLayer M.data.layers.bounds => layer.val ≤ one.val)) → ∀ k : ℕ,
      N.data.incidence.IsForestIn N.wellFormed.bondOrientation
        (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, k⟩))
    (zero : ∀ layer : AtomLayer M.data.layers.bounds,
      N.data.incidence.tr129BondClosedIn (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer))
          (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ∧
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨AtomLayer.cast trace.bounds_eq layer, 0⟩) ≤
        N.data.incidence.bondComponentNumber (N.data.layers.atomsAt (AtomLayer.cast trace.bounds_eq layer)))
    (positive : ∀ layer : AtomLayer N.data.layers.bounds, ∀ k : ℕ, 1 ≤ k →
      N.data.incidence.bondComponentNumber (R.atomsAtThin ⟨layer, k⟩) ≤
        layerSelectionLayerRecollisions N.data.layers N.wellFormed.bondOrientation layer)
    {K : LayerSelectionConstants}
    (sel : q1213OriginalHalfUpper N R parameters.recollisionCap K)
    (lower : q1213OriginalHalfLower sel)
    (sameCutoff : sel.layerOne = AtomLayer.cast trace.bounds_eq one)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    (full : N.data.IsFull) (reduction : q1213OriginalReduction M K)
    (seven : 2 ≤ K.cSeven)
    (numericConstants : b1213ConstantRelations K (q1213BoundaryIndex sel.boundary + 1)
      sel.thinIndex lower.exponent parameters.recollisionCap)
    (thinConstants : C1215Constants N.data.layers.bounds parameters.recollisionCap K)
    (lowerLayer : ThinLayer N.data.layers.bounds) (selected : lower.zetaD = some lowerLayer)
    (d : ℕ) (originalD : M.data.incidence.SplittingData d)
    (input : QualifiedSourceInput (⟨M, gain⟩ : InitialGainMolecule) .error d originalD.eps)
    (cTwo cThree cFour : ℝ)
    (threePower : cThree = cTwo ^ (100 : ℕ))
    (fourPower : cFour = cThree ^ (100 : ℕ))
    (fivePower : K.cFive = cFour ^ (100 : ℕ))
    (large : max (max 2 ((2 + 11 * (d : ℝ)) / (upsilon d ^ (3 : ℕ) / 512)))
      (max (2 * max 840 ((1 + 23 * (d : ℝ)) /
        (upsilon d / 2 * (upsilon d ^ (2 : ℕ) / 10000000))))
        (30 * proposition1218SelectLossCoefficient d)) ≤ cTwo) :
    let presentations := input.presentations
    let Y := proposition1213Y R N.wellFormed.bondOrientation (q1213BoundaryLines N sel.boundary)
      sel.lineSet (some lowerLayer) sel.zetaU
    let originalV := N.data.incidence.definition1214LayerV N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let G := N.data.incidence.definition1214LayerG N.wellFormed.bondOrientation
      R lowerLayer sel.zetaU Y
    let A := R.atomsThinIcc lowerLayer sel.zetaU
    let band := generalCutOutputData N.data N.wellFormed A true
    let bandWf := generalCutOutputData_wellFormed N.data N.wellFormed A true
    let bandReader : Definition73AllEdgeRealAssociatedVariables d M.data.incidence →
        Definition73AllEdgeRealAssociatedVariables d band.incidence :=
      fun state => q1217ActualOutputState N.data N.wellFormed A true d (trace.stateTransport state)
    let splitting := q1217InitialGainBoundedErrorNonweakProfileSplitting M N trace A originalD
    let qualified : Set (Definition73AllEdgeRealAssociatedVariables d M.data.incidence) :=
      {state | (∀ atom : M.data.incidence.Atom,
          state ∈ (presentations atom).definition73RegularContactStateSet originalD.eps) ∧
        ¬ ((G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
          cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
            (N.data.incidence.definition1216WeakDegeneracyCount
              (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD state))
              originalV : ℝ))}
    Measurable splitting.subCase ∧
      splitting.numCases = (32 : ℕ) ^ band.incidence.atomCount ∧
      splitting.numCases ≤ (32 : ℕ) ^ M.data.incidence.atomCount ∧
      (∀ code : Fin splitting.numCases,
        MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
          splitting.Part code state}) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∃! code : Fin splitting.numCases,
          state ∈ qualified ∧ splitting.Part code state) ∧
      (∀ state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence,
        state ∈ qualified → ∀ atom : band.incidence.Atom,
          bandReader state ∈
            (bandWf.definition73AtomBranchPresentationFamily atom).definition73RegularContactStateSet
              originalD.eps) ∧
      ∃ partMeasurable : ∀ code : Fin splitting.numCases,
          MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d M.data.incidence |
            splitting.Part code state},
      ∃ phases : Fin splitting.numCases → CutStaged d (.leaf N.data N.wellFormed),
        (∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf) ∨
          q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code)) ∧
        let word := actualNonweakProfileAssembledWord gain input.full trace splitting
          partMeasurable phases
        Fintype.card (Leaf word) ≤ 256 ^ M.data.incidence.atomCount ∧
        (∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))) ∧
        (∀ leaf : Leaf word, GainPaidOnce (epsilon := originalD.eps) word leaf) ∧
        (∀ code : Fin splitting.numCases,
          qualified ∩ {state | splitting.Part code state} = ∅ →
          ∀ branch : (CutStaged.normalize (phases code)).Branch,
            (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full) ⁻¹' qualified ∩
              originalCell input word
                (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                  partMeasurable phases code branch) = ∅) ∧
        ∀ code : Fin splitting.numCases,
          (qualified ∩ {state | splitting.Part code state} = ∅ ∧ phases code = .leaf ∧
            ∀ branch : (CutStaged.normalize (phases code)).Branch,
              outputMolecule word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                partMeasurable phases code branch) =
                CutMolecule.optional (CutComponent.remainderOf N.data.incidence Finset.univ) ∧
              ∀ state ∈ input.support ∩ originalCell input word
                  (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                    partMeasurable phases code branch),
                q97ActualProfileWeakDominance (parameters := parameters) trace R sel lower lowerLayer
                  originalD cTwo cThree
                  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)) ∨
          (q97ActualNonweakProfileProducedAtPhase M N gain trace R sel lower full lowerLayer
            originalD input cTwo cThree cFour code (phases code) ∧
            ∀ branch : (CutStaged.normalize (phases code)).Branch,
              Classified input word (actualNonweakProfileAssembledLeaf gain input.full trace splitting
                partMeasurable phases code branch)) := by
  intro _presentations _Y originalV G _A _band _bandWf _bandReader splitting qualified
  obtain ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, caseBound, legal, paid, emptyRead⟩ :=
    q97_actual_thirtyThreeB_profile_assembled_word M N gain member one trace budget R empty cap
      ordered forests zero positive sel lower sameCutoff regular noTwo full reduction seven
      numericConstants thinConstants lowerLayer selected d originalD input cTwo cThree cFour
      threePower fourPower fivePower large
  refine ⟨splittingMeasurable, splittingCost, totalCost, originalParts, coverage, bandContact,
    partMeasurable, phases, chosen, ?_⟩
  intro word
  refine ⟨caseBound, legal, paid, emptyRead, ?_⟩
  intro code
  rcases chosen code with fallback | produced
  · obtain ⟨emptyCell, phaseLeaf⟩ := fallback
    refine Or.inl ⟨emptyCell, phaseLeaf, ?_⟩
    intro branch
    refine ⟨leaf_phase_output N (phases code) phaseLeaf branch, ?_⟩
    intro state inSupport
    have contacts := inSupport.1.2
    have inPart : splitting.Part code
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state) :=
      inSupport.2.1.1
    have outside : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∉
        qualified := by
      intro inside
      have impossible : definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state ∈
          qualified ∩ {state | splitting.Part code state} := ⟨inside, inPart⟩
      rw [emptyCell] at impossible
      exact impossible
    have weak : (G : ℝ) ≤ cThree⁻¹ * (lower.rhoThird : ℝ) ∧
        cTwo⁻¹ * (lower.rhoThird : ℝ) ≤
          (N.data.incidence.definition1216WeakDegeneracyCount
            (q1218_actual_prefix_splittingData trace (q1217PhysicalStateData originalD
              (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full state)))
            originalV : ℝ) := by
      by_contra notWeak
      exact outside ⟨contacts, notWeak⟩
    exact weak
  · exact Or.inr ⟨produced, produced_code_classified (parameters := parameters) M N gain trace R sel lower full regular
      noTwo lowerLayer originalD input cTwo cThree cFour partMeasurable phases code produced⟩

/-- The actual native/parent shape reader, independent of which supplied
sparse-before-owner program produced the same history entry. -/
theorem q97_actual_profile_parent_allowed_shapes (N : LabeledMolecule)
    (regular : N.data.incidence.IsRegular) (A : Finset N.data.incidence.Atom)
    (V B : Finset (q97ActualNonweakProfileNative N A).incidence.Atom) (inside : B ⊆ V)
    (allowed :
      ((CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence V).piece B).IsTwo ∨
      ((CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence V).piece B).IsThree ∨
      ((CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence V).piece B).IsFour ∨
      ((CutComponent.remainderOf (q97ActualNonweakProfileNative N A).incidence V).piece B).IsThirtyThree) :
    let S := Finset.univ \ (A \ V.map (outputAtomEmbedding N.data N.wellFormed A true))
    let C := B.map (outputAtomEmbedding N.data N.wellFormed A true)
    ((CutComponent.remainderOf N.data.incidence S).piece C).IsTwo ∨
      ((CutComponent.remainderOf N.data.incidence S).piece C).IsThree ∨
      ((CutComponent.remainderOf N.data.incidence S).piece C).IsFour ∨
      ((CutComponent.remainderOf N.data.incidence S).piece C).IsThirtyThree :=
  parent_allowed N regular A V B inside allowed

/-- Fixed B witnesses are chosen from the same actual component before
all support points. The datum is read back at each point, without selecting
any execution or requiring a nonempty support. -/
theorem q97_actual_profile_uniform_thirtyThreeB_good (N : LabeledMolecule)
    (regular : N.data.incidence.IsRegular) (noTwo : N.data.incidence.NoTwoOvSegments)
    {d : ℕ} (ctx : GoodnessContext d N.data.incidence)
    (S A : Finset N.data.incidence.Atom)
    (shape : ((CutComponent.remainderOf N.data.incidence S).piece A).IsThirtyThreeB)
    (readback : ∀ point ∈ ctx.restriction,
      ∃ L : Finset N.data.incidence.Atom, A ⊆ L ∧
        ∃ pointD : N.data.incidence.SplittingData d,
          pointD.eps = ctx.epsilon ∧
          (∀ edge, pointD.v edge = (point.1 edge).2) ∧ pointD.t = point.2 ∧
          N.data.incidence.definition1216WeakDegeneracyCount pointD L = 0) :
    ctx.IsGoodThirtyThreeB ((CutComponent.remainderOf N.data.incidence S).piece A) :=
  uniform_piece_b_good N regular noTwo ctx S A shape readback

/-- Corrected classification on this actual list prefix, using the same
component inventory and its actual B geometry reader. -/
theorem q97_actual_profile_corrected_class_of_allowed (N : LabeledMolecule) {d : ℕ}
    (gain : InitialGainSet N.data) (ctx : GoodnessContext d N.data.incidence)
    (earlier : N.data.incidence.CutMolecule) (X : N.data.incidence.CutComponent)
    (allowed : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThree)
    (bGood : X.IsThirtyThreeB → ctx.IsGoodThirtyThreeB X) :
    InitialGainGoodness.Component.IsGood gain ctx earlier X ∨
      InitialGainGoodness.Component.IsNormal gain ctx earlier X ∨ GoodnessContext.IsBad X :=
  corrected_class_of_allowed N gain ctx earlier X allowed bGood

end
end Boltzmann.HardSphere
