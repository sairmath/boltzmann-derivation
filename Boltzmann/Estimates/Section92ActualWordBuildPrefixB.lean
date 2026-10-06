module

public import Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocksOutput
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBWord
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Actual free-build frames on the extended co-spine

The build prefix of `Section92ActualWordCanonicalThreeFrameReadback`, for
words whose leaves may carry `{33B}` components: every frame is read from
the actual reversed build `buildB` of the leaf's own refined plan
`refinePlanB`, and each advance uses its literal `peelNodeB` and free output.
A `{33B}` block is ONE node, `CoSpineB.thirtyThreeB`, whose fixed leaf is the
actual two-sided `{33B}` leaf; it has no selected variable.

At index zero the prefix spine is the extended word spine `outputCoSpineBCore`
itself, with the identity reader; a nonterminal prefix exposes its literal
peel node, which is kept, `{33B}`, selected O or selected C
(`ActualPrefixNodeCasesB`), together with its continuation and the complete
free reader. The readers keep regular contact, every original port phase,
every edge phase (empty edges included) and the signed clocks; the original
all-edge position box descends through the walk.

Nonclaims: no estimate, no measure statement and no new kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordBuildPrefixB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf)
open MoleculeData.GeneralCutComponents ActualProfileCutTree
open MoleculeData.GeneralCutOutputCarriers GeneralCutOutputRegular ActualNormalCNativeState
open MoleculeData.GeneralCutData ActualProfileCutTree.P818
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open ActualGeneralFreeFullness
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport

noncomputable section

private structure BuildFrameB (target : MoleculeData) where
  remainder : FreeRemainder target
  reversed : List (BlockB target.incidence)
  valid : RevValidB ∅ reversed
  image : ∀ x, x ∈ atomsOfB reversed ↔ x ∈ Set.range remainder.atom
  complete : PortsComplete remainder

section Frames

variable {target : MoleculeData} (wf : target.WellFormed) (treg : target.incidence.IsRegular)
  (noTwo : target.incidence.NoTwoOvSegments)

private def BuildFrameB.advance : BuildFrameB target → BuildFrameB target
  | ⟨R, B :: B' :: rest, valid, image, complete⟩ =>
      let node := peelNodeB wf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest))
        valid.1 valid.2.1 (image_headB image)
      ⟨R.peel node.selection, B' :: rest, valid.2.2,
        image_nextB wf treg noTwo R B (B' :: rest) valid.1 valid.2.1 image,
        complete.peel node.selection⟩
  | frame => frame

private def BuildFrameB.walk : ℕ → BuildFrameB target → BuildFrameB target
  | 0, frame => frame
  | n + 1, frame => BuildFrameB.walk n (frame.advance wf treg noTwo)

private theorem BuildFrameB.walk_drop :
    ∀ (n : ℕ) (frame : BuildFrameB target), n < frame.reversed.length →
      (frame.walk wf treg noTwo n).reversed = frame.reversed.drop n
  | 0, _, _ => rfl
  | n + 1, ⟨_, [], _, _, _⟩, bound => by simp only [List.length_nil] at bound; omega
  | n + 1, ⟨_, [B], _, _, _⟩, bound => by
      simp only [List.length_cons, List.length_nil] at bound; omega
  | n + 1, ⟨R, B :: B' :: rest, valid, image, complete⟩, bound => by
      let frame : BuildFrameB target := ⟨R, B :: B' :: rest, valid, image, complete⟩
      change ((frame.advance wf treg noTwo).walk wf treg noTwo n).reversed = (B' :: rest).drop n
      exact BuildFrameB.walk_drop n (frame.advance wf treg noTwo) (by
        change n < (B' :: rest).length
        simp only [List.length_cons] at bound ⊢
        omega)

private def BuildFrameB.spine (frame : BuildFrameB target) :
    CoSpineBOn frame.remainder.data frame.remainder.wf :=
  buildB wf treg noTwo frame.remainder frame.reversed frame.valid frame.image

private theorem BuildFrameB.walk_terminal :
    ∀ (n : ℕ) (frame : BuildFrameB target), frame.reversed.length ≤ n + 1 →
      (frame.walk wf treg noTwo n).spine wf treg noTwo =
        ⟨.leaf (frame.walk wf treg noTwo n).remainder.data
            (frame.walk wf treg noTwo n).remainder.wf,
          .leaf (frame.walk wf treg noTwo n).remainder.data
            (frame.walk wf treg noTwo n).remainder.wf⟩ := by
  intro n
  induction n with
  | zero =>
      intro frame bound
      rcases frame with ⟨R, reversed, valid, image, complete⟩
      cases reversed with
      | nil => exact buildB_nil wf treg noTwo R valid image
      | cons B rest =>
          cases rest with
          | nil => exact buildB_singleton wf treg noTwo R B valid image
          | cons B' rest =>
              simp only [List.length_cons] at bound
              omega
  | succ n previous =>
      intro frame bound
      change ((frame.advance wf treg noTwo).walk wf treg noTwo n).spine wf treg noTwo = _
      apply previous
      rcases frame with ⟨R, reversed, valid, image, complete⟩
      cases reversed with
      | nil => simp only [BuildFrameB.advance, List.length_nil]; omega
      | cons B rest =>
          cases rest with
          | nil => simp only [BuildFrameB.advance, List.length_cons, List.length_nil]; omega
          | cons B' rest =>
              change (B' :: rest).length ≤ n + 1
              simp only [List.length_cons] at bound ⊢
              omega

private def BuildFrameB.advanceState :
    (frame : BuildFrameB target) → (dimension : ℕ) →
    Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence →
    Definition73AllEdgeRealAssociatedVariables dimension
      (frame.advance wf treg noTwo).remainder.data.incidence
  | ⟨_, [], _, _, _⟩, _, state => state
  | ⟨_, [_], _, _, _⟩, _, state => state
  | ⟨R, B :: B' :: rest, valid, image, _⟩, dimension, state =>
      ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (peelNodeB wf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
          (image_headB image)).selection dimension state

private def BuildFrameB.walkState (dimension : ℕ) : (n : ℕ) → (frame : BuildFrameB target) →
    Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence →
    Definition73AllEdgeRealAssociatedVariables dimension
      (frame.walk wf treg noTwo n).remainder.data.incidence
  | 0, _, state => state
  | n + 1, frame, state => BuildFrameB.walkState dimension n (frame.advance wf treg noTwo)
      (frame.advanceState wf treg noTwo dimension state)

-- The literal full-free STAR readers of the same walk, empty edges included.
private def BuildFrameB.advanceEdge :
    (frame : BuildFrameB target) →
      (frame.advance wf treg noTwo).remainder.data.incidence.Edge →
        frame.remainder.data.incidence.Edge
  | ⟨_, [], _, _, _⟩ => id
  | ⟨_, [_], _, _, _⟩ => id
  | ⟨R, B :: B' :: rest, valid, image, _⟩ =>
      ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
        (peelNodeB wf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
          (image_headB image)).selection R.full

private def BuildFrameB.walkEdge :
    (n : ℕ) → (frame : BuildFrameB target) →
      (frame.walk wf treg noTwo n).remainder.data.incidence.Edge →
        frame.remainder.data.incidence.Edge
  | 0, _ => id
  | n + 1, frame => frame.advanceEdge wf treg noTwo ∘
      (frame.advance wf treg noTwo).walkEdge n

private theorem BuildFrameB.advanceState_all_edge_phase (dimension : ℕ)
    (frame : BuildFrameB target)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
    (edge : (frame.advance wf treg noTwo).remainder.data.incidence.Edge) :
    (frame.advanceState wf treg noTwo dimension state).1 edge =
      state.1 (frame.advanceEdge wf treg noTwo edge) := by
  rcases frame with ⟨R, reversed, valid, image, complete⟩
  cases reversed with
  | nil => rfl
  | cons B rest =>
      cases rest with
      | nil => rfl
      | cons B' rest =>
          let cut := (peelNodeB wf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest))
            valid.1 valid.2.1 (image_headB image)).selection
          let star : Definition73StarEdge (generalCutOutputData R.data R.wf cut true).incidence :=
            (definition73FullStarEdgeEquiv
              (generalCutOutput_free_isFull R.data R.wf cut R.full)).symm edge
          have star_val : star.val = edge := rfl
          have read := generalCutPhaseReader_star R.wf.linePathWellFormed
            R.wf.parentAcyclic cut dimension state.1
            (generalCutOutputStarSumEquiv R.data R.wf cut (Sum.inl star))
          change (generalCutPhaseReader R.wf.linePathWellFormed R.wf.parentAcyclic
              cut dimension state.1) (generalCutOutputEdgeEquiv R.data R.wf cut true edge).val =
            state.1 (generalCutOutputOriginalStarSumEquiv R.data R.wf cut (Sum.inl star)).val
          rw [generalCutOutputStarSumEquiv_inl_val, star_val] at read
          exact read

private theorem BuildFrameB.walkState_all_edge_phase (dimension : ℕ) :
    ∀ (n : ℕ) (frame : BuildFrameB target)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
      (edge : (frame.walk wf treg noTwo n).remainder.data.incidence.Edge),
      (frame.walkState wf treg noTwo dimension n state).1 edge =
        state.1 (frame.walkEdge wf treg noTwo n edge)
  | 0, _, _, _ => rfl
  | n + 1, frame, state, edge => by
      have recursive := BuildFrameB.walkState_all_edge_phase dimension n
        (frame.advance wf treg noTwo) (frame.advanceState wf treg noTwo dimension state) edge
      exact recursive.trans (BuildFrameB.advanceState_all_edge_phase wf treg noTwo dimension
        frame state ((frame.advance wf treg noTwo).walkEdge wf treg noTwo n edge))

private theorem BuildFrameB.advanceState_position_box (dimension : ℕ)
    (frame : BuildFrameB target)
    (center : frame.remainder.data.incidence.Edge → Position dimension)
    (radius : frame.remainder.data.incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
    (inside : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      frame.remainder.data.incidence center radius) :
    frame.advanceState wf treg noTwo dimension state ∈
      ActualFreeSpatialBoxDescent.edgePositionBox
        (frame.advance wf treg noTwo).remainder.data.incidence
        (center ∘ frame.advanceEdge wf treg noTwo) (radius ∘ frame.advanceEdge wf treg noTwo) := by
  rcases frame with ⟨R, reversed, valid, image, complete⟩
  cases reversed with
  | nil => exact inside
  | cons B rest =>
      cases rest with
      | nil => exact inside
      | cons B' rest =>
          exact ActualFreeSpatialBoxDescent.freeReader_mem_pullback_positionBox
            R.data R.wf
            (peelNodeB wf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest)) valid.1 valid.2.1
              (image_headB image)).selection R.full center radius state inside

private theorem BuildFrameB.walkState_position_box (dimension : ℕ) :
    ∀ (n : ℕ) (frame : BuildFrameB target)
      (center : frame.remainder.data.incidence.Edge → Position dimension)
      (radius : frame.remainder.data.incidence.Edge → ℝ)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence),
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
        frame.remainder.data.incidence center radius →
      frame.walkState wf treg noTwo dimension n state ∈
        ActualFreeSpatialBoxDescent.edgePositionBox
          (frame.walk wf treg noTwo n).remainder.data.incidence
          (center ∘ frame.walkEdge wf treg noTwo n) (radius ∘ frame.walkEdge wf treg noTwo n)
  | 0, _, _, _, _, inside => inside
  | n + 1, frame, center, radius, state, inside => by
      exact BuildFrameB.walkState_position_box dimension n (frame.advance wf treg noTwo)
        (center ∘ frame.advanceEdge wf treg noTwo) (radius ∘ frame.advanceEdge wf treg noTwo)
        (frame.advanceState wf treg noTwo dimension state)
        (BuildFrameB.advanceState_position_box wf treg noTwo dimension frame center radius
          state inside)

/-- The dependent frame and its state move together along the literal build. -/
private def BuildFrameB.walkedState (dimension n : ℕ) (frame : BuildFrameB target)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence) :
    Σ next : BuildFrameB target,
      Definition73AllEdgeRealAssociatedVariables dimension next.remainder.data.incidence :=
  ⟨frame.walk wf treg noTwo n, frame.walkState wf treg noTwo dimension n state⟩

private theorem BuildFrameB.walkedState_succ_right (dimension : ℕ) :
    ∀ (n : ℕ) (frame : BuildFrameB target)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence),
      frame.walkedState wf treg noTwo dimension (n + 1) state =
        let current := frame.walk wf treg noTwo n
        ⟨current.advance wf treg noTwo,
          current.advanceState wf treg noTwo dimension
            (frame.walkState wf treg noTwo dimension n state)⟩
  | 0, _, _ => rfl
  | n + 1, frame, state => by
      exact BuildFrameB.walkedState_succ_right dimension n (frame.advance wf treg noTwo)
        (frame.advanceState wf treg noTwo dimension state)

private theorem BuildFrameB.walk_succ_right : ∀ (n : ℕ) (frame : BuildFrameB target),
    frame.walk wf treg noTwo (n + 1) = (frame.walk wf treg noTwo n).advance wf treg noTwo
  | 0, _ => rfl
  | n + 1, frame => BuildFrameB.walk_succ_right n (frame.advance wf treg noTwo)

end Frames

/-- **The node kinds of the extended co-spine.** The actual prefix node is a
kept node, a `{33B}` node, a selected O node or a selected C node; each keeps
its supplied continuation literally. -/
def ActualPrefixNodeCasesB (data : MoleculeData) (wf : data.WellFormed)
    (node : PeelNodeB data wf) : Prop :=
  (∃ (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection),
      node = PeelNodeB.ofKept selection step) ∨
    (∃ (selection : Finset data.incidence.Atom)
        (leaf : TwoSidedLeaf (generalCutOutputData data wf selection false)
          (generalCutOutputData_wellFormed data wf selection false)),
      node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩) ∨
    (∃ (target : MoleculeData) (deletion : ODeletion data target)
        (shape : (generalCutOutputData data wf (Finset.univ.erase deletion.site.atom)
          false).incidence.PieceIsThree Finset.univ Finset.univ),
      node = ⟨Finset.univ.erase deletion.site.atom,
        fun free next => .normalSelect deletion shape free next⟩) ∨
    (∃ (site : data.incidence.Atom) (kind : data.incidence.atomKind site = .C)
        (shape : (generalCutOutputData data wf (Finset.univ.erase site)
          false).incidence.PieceIsThree Finset.univ Finset.univ),
      node = ⟨Finset.univ.erase site,
        fun free next => .collisionSelect wf site kind shape free next⟩)

private theorem actual_peel_node_casesB {target : MoleculeData} (wf : target.WellFormed)
    (treg : target.incidence.IsRegular) (noTwo : target.incidence.NoTwoOvSegments)
    (R : FreeRemainder target) (B : BlockB target.incidence)
    (rest : Finset target.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    ActualPrefixNodeCasesB R.data R.wf (peelNodeB wf treg noTwo R B rest valid disjoint image) := by
  have key : ∀ (tag : TagB) (htag : B.tag = tag),
      ActualPrefixNodeCasesB R.data R.wf
        (peelNodeOfTagB wf treg noTwo R B rest tag htag valid disjoint image) := by
    intro tag htag
    cases tag with
    | two =>
        simp only [peelNodeOfTagB, twoNodeB]
        split_ifs
        · exact Or.inl ⟨_, _, rfl⟩
        · unfold twoONodeB
          dsimp only
          split_ifs <;> exact Or.inl ⟨_, _, rfl⟩
    | three =>
        simp only [peelNodeOfTagB, threeNodeB]
        split_ifs
        · unfold threeCNodeB
          split_ifs
          · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
          · exact Or.inl ⟨_, _, rfl⟩
        · unfold threeONodeB
          dsimp only
          split_ifs
          · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
          · exact Or.inl ⟨_, _, rfl⟩
    | isolated => exact Or.inl ⟨_, _, rfl⟩
    | thirtyThreeB => exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  exact key B.tag rfl

private theorem transported_spine_eqB {target : MoleculeData}
    {R₁ R₂ R₃ : FreeRemainder target} (h₁ : R₁ = R₃) (h₂ : R₂ = R₃)
    (s₁ : CoSpineBOn R₁.data R₁.wf) (s₂ : CoSpineBOn R₂.data R₂.wf)
    (same : HEq s₁ s₂) :
    Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) h₁) s₁ =
      Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) h₂) s₂ := by
  cases h₁
  cases h₂
  exact eq_of_heq same

private theorem BuildFrameB.head {target : MoleculeData} (wf : target.WellFormed)
    (treg : target.incidence.IsRegular) (noTwo : target.incidence.NoTwoOvSegments)
    (frame : BuildFrameB target) (more : 2 ≤ frame.reversed.length) :
    ∃ node : PeelNodeB frame.remainder.data frame.remainder.wf,
      ∃ remainderEq : (frame.advance wf treg noTwo).remainder =
          frame.remainder.peel node.selection,
        let next : CoSpineBOn (frame.remainder.peel node.selection).data
            (frame.remainder.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) remainderEq)
            ((frame.advance wf treg noTwo).spine wf treg noTwo)
        ActualPrefixNodeCasesB frame.remainder.data frame.remainder.wf node ∧
          frame.spine wf treg noTwo =
            ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ ∧
          ∀ dimension
            (state : Definition73AllEdgeRealAssociatedVariables dimension
              frame.remainder.data.incidence),
            HEq (frame.advanceState wf treg noTwo dimension state)
              (ActualNativeKeptFreeReadback.freeReader frame.remainder.data frame.remainder.wf
                node.selection dimension state) := by
  cases frame with
  | mk R reversed valid image complete =>
      cases reversed with
      | nil => simp only [List.length_nil] at more; omega
      | cons B tail =>
          cases tail with
          | nil => simp only [List.length_cons, List.length_nil] at more; omega
          | cons B' rest =>
              let node := peelNodeB wf treg noTwo R B (∅ ∪ atomsOfB (B' :: rest))
                valid.1 valid.2.1 (image_headB image)
              refine ⟨node, rfl, actual_peel_node_casesB wf treg noTwo R B _ valid.1 valid.2.1
                (image_headB image), ?_, fun _ _ => HEq.rfl⟩
              exact buildB_cons_cons wf treg noTwo R B B' rest valid image

private theorem cut_reader_port_phaseB (target : MoleculeData) (wf : target.WellFormed)
    (selection : Finset target.incidence.Atom) (side : Bool) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (threshold : ℝ)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily wf atom).definition73RegularContactStateSet threshold)
    (p : (generalCutOutputData target wf selection side).incidence.Port) :
    (generalCutOutputState target wf selection side
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).1
        ((generalCutOutputData target wf selection side).incidence.portEdge p) =
      state.1 (target.incidence.portEdge
        (generalCutOutputPortEquiv target wf selection side p).val) := by
  let restriction := generalCutOutputRealization target wf selection side
  have mapped := restriction.portEdge_map (restriction.portEquiv.symm p)
  have edgeRead := congrArg (fun edge => (restriction.edgeEquiv.symm edge).val) mapped
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at edgeRead
  change (generalCutOutputEdgeEquiv target wf selection side
    ((generalCutOutputData target wf selection side).incidence.portEdge p)).val =
      (generalCutData target wf selection).incidence.portEdge
        (generalCutOutputPortEquiv target wf selection side p).val at edgeRead
  rw [generalCutOutputState_phase, edgeRead]
  exact generalCutPhaseReader_port wf.linePathWellFormed wf.parentAcyclic selection dimension
    state.1 (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection
      dimension (ActualNativeFreeSpine.canonicalFamily wf) threshold state regular) _

private theorem BuildFrameB.advanceState_facts {target : MoleculeData}
    (wf : target.WellFormed) (treg : target.incidence.IsRegular)
    (noTwo : target.incidence.NoTwoOvSegments)
    (frame : BuildFrameB target) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
    (original : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (threshold : ℝ)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily frame.remainder.wf atom).definition73RegularContactStateSet
        threshold)
    (portReads : ∀ p, state.1 (frame.remainder.data.incidence.portEdge p) =
      original.1 (target.incidence.portEdge (frame.remainder.port p)))
    (timeReads : ∀ a, state.2 a = original.2 (frame.remainder.atom a)) :
    (∀ atom, frame.advanceState wf treg noTwo dimension state ∈
      (ActualNativeFreeSpine.canonicalFamily (frame.advance wf treg noTwo).remainder.wf
        atom).definition73RegularContactStateSet threshold) ∧
      (∀ p, (frame.advanceState wf treg noTwo dimension state).1
          ((frame.advance wf treg noTwo).remainder.data.incidence.portEdge p) =
        original.1 (target.incidence.portEdge ((frame.advance wf treg noTwo).remainder.port p))) ∧
      ∀ a, (frame.advanceState wf treg noTwo dimension state).2 a =
        original.2 ((frame.advance wf treg noTwo).remainder.atom a) := by
  cases frame with
  | mk R rev valid image complete =>
      cases rev with
      | nil => exact ⟨regular, portReads, timeReads⟩
      | cons B tail =>
          cases tail with
          | nil => exact ⟨regular, portReads, timeReads⟩
          | cons B' rest =>
              simp only [BuildFrameB.advanceState, BuildFrameB.advance]
              refine ⟨ActualRawTerminalFreeDescent.freeReader_regularContact _ _ _ dimension
                threshold state (ActualNativeFreeSpine.canonicalFamily R.wf) _ regular, ?_, ?_⟩
              · intro p
                exact (cut_reader_port_phaseB _ _ _ true _ state threshold regular p).trans
                  (portReads _)
              · intro a
                exact timeReads (outputAtomEmbedding R.data R.wf _ true a)

private theorem BuildFrameB.walkState_facts {target : MoleculeData} (wf : target.WellFormed)
    (treg : target.incidence.IsRegular) (noTwo : target.incidence.NoTwoOvSegments)
    (dimension : ℕ)
    (original : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (threshold : ℝ) : ∀ (n : ℕ) (frame : BuildFrameB target)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence),
    (∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily frame.remainder.wf atom).definition73RegularContactStateSet
        threshold) →
    (∀ p, state.1 (frame.remainder.data.incidence.portEdge p) =
      original.1 (target.incidence.portEdge (frame.remainder.port p))) →
    (∀ a, state.2 a = original.2 (frame.remainder.atom a)) →
    (∀ atom, frame.walkState wf treg noTwo dimension n state ∈
      (ActualNativeFreeSpine.canonicalFamily (frame.walk wf treg noTwo n).remainder.wf
        atom).definition73RegularContactStateSet threshold) ∧
      (∀ p, (frame.walkState wf treg noTwo dimension n state).1
          ((frame.walk wf treg noTwo n).remainder.data.incidence.portEdge p) =
        original.1 (target.incidence.portEdge ((frame.walk wf treg noTwo n).remainder.port p))) ∧
      ∀ a, (frame.walkState wf treg noTwo dimension n state).2 a =
        original.2 ((frame.walk wf treg noTwo n).remainder.atom a)
  | 0, _, _, regular, portReads, timeReads => ⟨regular, portReads, timeReads⟩
  | n + 1, frame, state, regular, portReads, timeReads => by
      obtain ⟨advancedRegular, advancedPorts, advancedTimes⟩ :=
        frame.advanceState_facts wf treg noTwo dimension state original threshold regular
          portReads timeReads
      exact BuildFrameB.walkState_facts wf treg noTwo dimension original threshold n
        (frame.advance wf treg noTwo) (frame.advanceState wf treg noTwo dimension state)
        advancedRegular advancedPorts advancedTimes

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The regularity of the leaf's target. -/
private theorem targetRegular (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    (output.word.target leaf.1).incidence.IsRegular :=
  (output.word.target leaf.1).incidence.isRegular_of_isFull (targetFullCore output leaf)

private def initialFrameB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : BuildFrameB (output.word.target leaf.1) :=
  let target := output.word.target leaf.1
  let wf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFullCore output leaf
  let chronology := chronoValidB_refinePlan_run wf.linePathWellFormed wf.parentAcyclic
    (target.incidence.isRegular_of_isFull full) select leaf.2 Set.univ (output.legal leaf)
    (output_shapesBCore output leaf)
  ⟨FreeRemainder.root target wf full,
    (refinePlanB select (outputMolecule output.word leaf)).reverse,
    revValidB_reverse_of_chronoValidB ∅ _ chronology.1,
    image_rootB wf full chronology.2, portsComplete_root wf full⟩

/-- The remainder after exactly `n` steps of this actual extended reversed
build. No remainder or build is chosen by the caller. -/
def actualBuildPrefixFreeRemainderB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ) :
    FreeRemainder (output.word.target leaf.1) :=
  ((initialFrameB output leaf select).walk (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) n).remainder

/-- The literal continuation of the same extended build at this prefix. -/
def actualBuildPrefixSpineB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ) :
    CoSpineBOn (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf :=
  ((initialFrameB output leaf select).walk (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) n).spine
      (output.word.trace leaf.1).target_wellFormed (targetRegular output leaf)
      (output_target_noTwoCore output leaf noTwo)

/-- Read through these same literal prefix cuts, keeping the complete
correlated state and the original signed clocks. -/
def actualBuildPrefixStateB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (n dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence) :
    Definition73AllEdgeRealAssociatedVariables dimension
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence :=
  (initialFrameB output leaf select).walkState (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) dimension n state

/-- Every edge of this literal prefix has its full-free original STAR reader
in the same target molecule, empty edges included. -/
def actualBuildPrefixOriginalEdgeB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ) :
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge →
      (output.word.target leaf.1).incidence.Edge :=
  (initialFrameB output leaf select).walkEdge (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) n

/-- Every literal prefix edge keeps its original full phase. -/
theorem actual_build_prefix_all_edge_phase_readbackB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (n dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (edge : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge) :
    (actualBuildPrefixStateB output leaf select noTwo n dimension state).1 edge =
      state.1 (actualBuildPrefixOriginalEdgeB output leaf select noTwo n edge) :=
  BuildFrameB.walkState_all_edge_phase (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) dimension n
    (initialFrameB output leaf select) state edge

/-- The original all-edge position box descends through this actual walk. -/
theorem actual_build_prefix_position_boxB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (n dimension : ℕ)
    (center : (output.word.target leaf.1).incidence.Edge → Position dimension)
    (radius : (output.word.target leaf.1).incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (inside : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      (output.word.target leaf.1).incidence center radius) :
    actualBuildPrefixStateB output leaf select noTwo n dimension state ∈
      ActualFreeSpatialBoxDescent.edgePositionBox
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence
        (center ∘ actualBuildPrefixOriginalEdgeB output leaf select noTwo n)
        (radius ∘ actualBuildPrefixOriginalEdgeB output leaf select noTwo n) :=
  BuildFrameB.walkState_position_box (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) dimension
    n (initialFrameB output leaf select) center radius state inside

/-- The SAME literal prefix walk keeps regular contact, original port phases
and signed clocks; the caller supplies only original contact. -/
theorem actual_build_prefix_frame_source_readbackB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (n dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet epsilon) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let read := actualBuildPrefixStateB output leaf select noTwo n dimension state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
        epsilon) ∧
      (∀ port, read.1 (R.data.incidence.portEdge port) =
        state.1 ((output.word.target leaf.1).incidence.portEdge (R.port port))) ∧
      ∀ atom, read.2 atom = state.2 (R.atom atom) := by
  exact BuildFrameB.walkState_facts (output.word.trace leaf.1).target_wellFormed
    (targetRegular output leaf) (output_target_noTwoCore output leaf noTwo) dimension
    state epsilon n (initialFrameB output leaf select) state regular
      (fun _ => rfl) (fun _ => rfl)

/-- The actual final prefix is its literal base leaf, including an empty plan. -/
theorem actual_build_prefix_terminal_spineB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    actualBuildPrefixSpineB output leaf select noTwo n = ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩ := by
  intro n R
  apply BuildFrameB.walk_terminal
  change (refinePlanB select (outputMolecule output.word leaf)).reverse.length ≤ n + 1
  rw [List.length_reverse]
  dsimp only [n]
  omega

/-- The zero prefix is exactly the extended word spine with the identity reader. -/
theorem actual_build_prefix_zeroB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    actualBuildPrefixSpineB output leaf select noTwo 0 = outputCoSpineBCore output leaf select noTwo ∧
      ∀ dimension (state : Definition73AllEdgeRealAssociatedVariables dimension
        (output.word.target leaf.1).incidence),
        actualBuildPrefixStateB output leaf select noTwo 0 dimension state = state :=
  ⟨rfl, fun _ _ => rfl⟩

/-- **A real nonterminal prefix exposes its literal peel node**, kept, `{33B}`,
selected O or selected C, its continuation and the complete free reader. -/
theorem actual_build_prefix_headB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    ∃ node : PeelNodeB R.data R.wf,
      ∃ remainderEq : actualBuildPrefixFreeRemainderB output leaf select noTwo (n + 1) =
          R.peel node.selection,
        let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
              CoSpineBOn R.data R.wf) remainderEq)
            (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
        ActualPrefixNodeCasesB R.data R.wf node ∧
          actualBuildPrefixSpineB output leaf select noTwo n =
            ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ ∧
          ∀ dimension
            (state : Definition73AllEdgeRealAssociatedVariables dimension
              (output.word.target leaf.1).incidence),
            HEq (actualBuildPrefixStateB output leaf select noTwo (n + 1) dimension state)
              (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection dimension
                (actualBuildPrefixStateB output leaf select noTwo n dimension state)) := by
  let root := initialFrameB output leaf select
  let wf := (output.word.trace leaf.1).target_wellFormed
  let treg := targetRegular output leaf
  let noTwoT := output_target_noTwoCore output leaf noTwo
  let frame := root.walk wf treg noTwoT n
  have rootLength : root.reversed.length =
      (refinePlanB select (outputMolecule output.word leaf)).length :=
    List.length_reverse
  have bound : n < root.reversed.length := by rw [rootLength]; omega
  have drop := root.walk_drop wf treg noTwoT n bound
  have frameLength : 2 ≤ frame.reversed.length := by
    change 2 ≤ (root.walk wf treg noTwoT n).reversed.length
    rw [drop, List.length_drop, rootLength]
    omega
  obtain ⟨node, remainderEq, nodeCases, spineEq, readEq⟩ := frame.head wf treg noTwoT frameLength
  have nextR : actualBuildPrefixFreeRemainderB output leaf select noTwo (n + 1) =
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).peel node.selection :=
    (congrArg BuildFrameB.remainder (root.walk_succ_right wf treg noTwoT n)).trans remainderEq
  refine ⟨node, nextR, nodeCases, ?_, ?_⟩
  · have pairEq := congrArg (fun next : BuildFrameB (output.word.target leaf.1) =>
        (⟨next.remainder, next.spine wf treg noTwoT⟩ :
          Σ R : FreeRemainder (output.word.target leaf.1), CoSpineBOn R.data R.wf))
      (root.walk_succ_right wf treg noTwoT n)
    have sameNext := (Sigma.mk.inj_iff.mp pairEq).2
    have transported := transported_spine_eqB nextR remainderEq
      (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
      ((frame.advance wf treg noTwoT).spine wf treg noTwoT) sameNext
    rw [transported]
    exact spineEq
  · intro dimension state
    have stateEq := (Sigma.mk.inj_iff.mp
      (root.walkedState_succ_right wf treg noTwoT dimension n state)).2
    exact stateEq.trans (readEq dimension (root.walkState wf treg noTwoT dimension n state))

end

end Boltzmann.Estimates.Section92ActualWordBuildPrefixB
