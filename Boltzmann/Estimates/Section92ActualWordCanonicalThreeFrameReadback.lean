module

public import Boltzmann.Estimates.Section92ActualWordCanonicalGoodThreeDispatch
public import Boltzmann.Estimates.MixedFixedRootCompositionReorderWordShapes
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Estimates.ActualFreeSpatialBoxDescent

/-!
# Actual free-build frames for original C-three readback

Every frame below is obtained by reading the actual reversed build from
its own Output and leaf. Advance uses its literal peelNode and free output;
it does not choose another native kernel. The original component index,
chronological earlier atoms and original ports remain attached to that run.
The required canonical fixed-port and same-tree phase consumers are built
on these literal frames; other component types keep their own dispatch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open MoleculeData.GeneralCutComponents ActualProfileCutTree
open MoleculeData.GeneralCutOutputCarriers GeneralCutOutputRegular ActualNormalCNativeState
open MoleculeData.GeneralCutData ActualProfileCutTree.P818
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open ActualGeneralFreeFullness
open RawIncidence.OvSegment.GeneralCutPhaseReader
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport

noncomputable section

private structure BuildFrame (target : MoleculeData) where
  remainder : FreeRemainder target
  reversed : List (Block target.incidence)
  valid : RevValid ∅ reversed
  image : ∀ x, x ∈ atomsOf reversed ↔ x ∈ Set.range remainder.atom
  complete : PortsComplete remainder

private def BuildFrame.advance {target : MoleculeData} (wf : target.WellFormed) :
    BuildFrame target → BuildFrame target
  | ⟨R, B :: B' :: rest, valid, image, complete⟩ =>
      let node := peelNode wf R B (∅ ∪ atomsOf (B' :: rest))
        valid.1 valid.2.1 (image_head image)
      ⟨R.peel node.selection, B' :: rest, valid.2.2,
        image_next wf R B (B' :: rest) valid.1 valid.2.1 image,
        complete.peel node.selection⟩
  | frame => frame

private def BuildFrame.walk {target : MoleculeData} (wf : target.WellFormed) :
    ℕ → BuildFrame target → BuildFrame target
  | 0, frame => frame
  | n + 1, frame => walk wf n (frame.advance wf)

private theorem BuildFrame.walk_drop {target : MoleculeData} (wf : target.WellFormed) :
    ∀ (n : ℕ) (frame : BuildFrame target), n < frame.reversed.length →
      (frame.walk wf n).reversed = frame.reversed.drop n
  | 0, _, _ => rfl
  | n + 1, ⟨_, [], _, _, _⟩, bound => by simp only [List.length_nil] at bound; omega
  | n + 1, ⟨_, [B], _, _, _⟩, bound => by
      simp only [List.length_cons, List.length_nil] at bound; omega
  | n + 1, ⟨R, B :: B' :: rest, valid, image, complete⟩, bound => by
      let frame : BuildFrame target := ⟨R, B :: B' :: rest, valid, image, complete⟩
      change ((frame.advance wf).walk wf n).reversed = (B' :: rest).drop n
      exact BuildFrame.walk_drop wf n (frame.advance wf) (by
        change n < (B' :: rest).length
        simp only [List.length_cons] at bound ⊢
        omega)

private theorem BuildFrame.walk_faithful {target : MoleculeData} (wf : target.WellFormed) :
    ∀ (n : ℕ) (frame : BuildFrame target), SeesFaithful frame.remainder →
      SeesFaithful (frame.walk wf n).remainder
  | 0, _, faithful => faithful
  | n + 1, ⟨R, [], valid, image, complete⟩, faithful =>
      BuildFrame.walk_faithful wf n ⟨R, [], valid, image, complete⟩ faithful
  | n + 1, ⟨R, [B], valid, image, complete⟩, faithful =>
      BuildFrame.walk_faithful wf n ⟨R, [B], valid, image, complete⟩ faithful
  | n + 1, ⟨R, B :: B' :: rest, valid, image, complete⟩, faithful => by
      let frame : BuildFrame target := ⟨R, B :: B' :: rest, valid, image, complete⟩
      exact BuildFrame.walk_faithful wf n (frame.advance wf) (faithful.peel _)

private theorem BuildFrame.walk_member {target : MoleculeData} (wf : target.WellFormed) :
    ∀ (n : ℕ) (frame : BuildFrame target) (B : Block target.incidence),
      B ∈ (frame.walk wf n).reversed → B ∈ frame.reversed
  | 0, _, _, member => member
  | n + 1, ⟨R, [], valid, image, complete⟩, B, member =>
      BuildFrame.walk_member wf n ⟨R, [], valid, image, complete⟩ B member
  | n + 1, ⟨R, [first], valid, image, complete⟩, B, member =>
      BuildFrame.walk_member wf n ⟨R, [first], valid, image, complete⟩ B member
  | n + 1, ⟨R, first :: second :: rest, valid, image, complete⟩, B, member => by
      let frame : BuildFrame target := ⟨R, first :: second :: rest, valid, image, complete⟩
      exact List.mem_cons_of_mem first
        (BuildFrame.walk_member wf n (frame.advance wf) B member)

private def initialFrame {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) : BuildFrame (output.word.target leaf.1) :=
  let target := output.word.target leaf.1
  let wf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFull output leaf
  let chronology := chronoValid_refinePlan_run wf.linePathWellFormed wf.parentAcyclic
    (target.incidence.isRegular_of_isFull full) (normalThreeSelect output leaf)
    leaf.2 Set.univ (output.legal leaf) (output_shapes output leaf (no33B leaf))
  ⟨FreeRemainder.root target wf full,
    (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse,
    revValid_reverse_of_chronoValid ∅ _ chronology.1,
    image_root wf full chronology.2, portsComplete_root wf full⟩

private def BuildFrame.spine {target : MoleculeData} (wf : target.WellFormed)
    (frame : BuildFrame target) : CoSpineOn frame.remainder.data frame.remainder.wf :=
  build wf frame.remainder frame.reversed frame.valid frame.image

private theorem BuildFrame.walk_terminal {target : MoleculeData} (wf : target.WellFormed) :
    ∀ (n : ℕ) (frame : BuildFrame target), frame.reversed.length ≤ n + 1 →
      (frame.walk wf n).spine wf =
        ⟨.leaf (frame.walk wf n).remainder.data (frame.walk wf n).remainder.wf,
          .leaf (frame.walk wf n).remainder.data (frame.walk wf n).remainder.wf⟩ := by
  intro n
  induction n with
  | zero =>
      intro frame bound
      rcases frame with ⟨R, reversed, valid, image, complete⟩
      cases reversed with
      | nil => exact build_nil wf R valid image
      | cons B rest =>
          cases rest with
          | nil => exact build_singleton wf R B valid image
          | cons B' rest =>
              simp only [List.length_cons] at bound
              omega
  | succ n previous =>
      intro frame bound
      change ((frame.advance wf).walk wf n).spine wf = _
      apply previous
      rcases frame with ⟨R, reversed, valid, image, complete⟩
      cases reversed with
      | nil => simp only [BuildFrame.advance, List.length_nil]; omega
      | cons B rest =>
          cases rest with
          | nil => simp only [BuildFrame.advance, List.length_cons, List.length_nil]; omega
          | cons B' rest =>
              change (B' :: rest).length ≤ n + 1
              simp only [List.length_cons] at bound ⊢
              omega

private theorem initialFrame_spine {source : InitialGainMolecule} {family : Family} {d : ℕ}
    {epsilon : ℝ} {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    (initialFrame output leaf no33B).spine (output.word.trace leaf.1).target_wellFormed =
      wordSpine output leaf no33B := rfl

private def BuildFrame.advanceState {target : MoleculeData} (wf : target.WellFormed) :
    (frame : BuildFrame target) → (dimension : ℕ) →
    Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence →
    Definition73AllEdgeRealAssociatedVariables dimension (frame.advance wf).remainder.data.incidence
  | ⟨_, [], _, _, _⟩, _, state => state
  | ⟨_, [_], _, _, _⟩, _, state => state
  | ⟨R, B :: B' :: rest, valid, image, _⟩, dimension, state =>
      ActualNativeKeptFreeReadback.freeReader R.data R.wf
        (peelNode wf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
          (image_head image)).selection dimension state

private def BuildFrame.walkState {target : MoleculeData} (wf : target.WellFormed)
    (dimension : ℕ) : (n : ℕ) → (frame : BuildFrame target) →
    Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence →
    Definition73AllEdgeRealAssociatedVariables dimension (frame.walk wf n).remainder.data.incidence
  | 0, _, state => state
  | n + 1, frame, state => walkState wf dimension n (frame.advance wf)
      (frame.advanceState wf dimension state)

-- These are the literal full-free STAR readers of this same walk, including
-- edges with no incident atom. They are not chosen from a port preimage.
private def BuildFrame.advanceEdge {target : MoleculeData} (wf : target.WellFormed) :
    (frame : BuildFrame target) →
      (frame.advance wf).remainder.data.incidence.Edge → frame.remainder.data.incidence.Edge
  | ⟨_, [], _, _, _⟩ => id
  | ⟨_, [_], _, _, _⟩ => id
  | ⟨R, B :: B' :: rest, valid, image, _⟩ =>
      ActualFreeOriginalPositionTube.originalFreeEdge R.data R.wf
        (peelNode wf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
          (image_head image)).selection R.full

private def BuildFrame.walkEdge {target : MoleculeData} (wf : target.WellFormed) :
    (n : ℕ) → (frame : BuildFrame target) →
      (frame.walk wf n).remainder.data.incidence.Edge → frame.remainder.data.incidence.Edge
  | 0, _ => id
  | n + 1, frame => frame.advanceEdge wf ∘ (frame.advance wf).walkEdge wf n

-- Intended narrow actualFrame consumer of the existing ALLedge STAR law.
private theorem BuildFrame.advanceState_all_edge_phase {target : MoleculeData}
    (wf : target.WellFormed) (dimension : ℕ) (frame : BuildFrame target)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
    (edge : (frame.advance wf).remainder.data.incidence.Edge) :
    (frame.advanceState wf dimension state).1 edge = state.1 (frame.advanceEdge wf edge) := by
  rcases frame with ⟨R, reversed, valid, image, complete⟩
  cases reversed with
  | nil => rfl
  | cons B rest =>
      cases rest with
      | nil => rfl
      | cons B' rest =>
          let cut := (peelNode wf R B (∅ ∪ atomsOf (B' :: rest))
            valid.1 valid.2.1 (image_head image)).selection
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

private theorem BuildFrame.walkState_all_edge_phase {target : MoleculeData}
    (wf : target.WellFormed) (dimension : ℕ) :
    ∀ (n : ℕ) (frame : BuildFrame target)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
      (edge : (frame.walk wf n).remainder.data.incidence.Edge),
      (frame.walkState wf dimension n state).1 edge = state.1 (frame.walkEdge wf n edge)
  | 0, _, _, _ => rfl
  | n + 1, frame, state, edge => by
      have recursive := BuildFrame.walkState_all_edge_phase wf dimension n (frame.advance wf)
        (frame.advanceState wf dimension state) edge
      exact recursive.trans (BuildFrame.advanceState_all_edge_phase wf dimension frame state
        ((frame.advance wf).walkEdge wf n edge))


private theorem BuildFrame.advanceState_position_box {target : MoleculeData}
    (wf : target.WellFormed) (dimension : ℕ) (frame : BuildFrame target)
    (center : frame.remainder.data.incidence.Edge → Position dimension)
    (radius : frame.remainder.data.incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
    (inside : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      frame.remainder.data.incidence center radius) :
    frame.advanceState wf dimension state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      (frame.advance wf).remainder.data.incidence
      (center ∘ frame.advanceEdge wf) (radius ∘ frame.advanceEdge wf) := by
  rcases frame with ⟨R, reversed, valid, image, complete⟩
  cases reversed with
  | nil => exact inside
  | cons B rest =>
      cases rest with
      | nil => exact inside
      | cons B' rest =>
          exact ActualFreeSpatialBoxDescent.freeReader_mem_pullback_positionBox
            R.data R.wf
            (peelNode wf R B (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1
              (image_head image)).selection R.full center radius state inside

private theorem BuildFrame.walkState_position_box {target : MoleculeData}
    (wf : target.WellFormed) (dimension : ℕ) :
    ∀ (n : ℕ) (frame : BuildFrame target)
      (center : frame.remainder.data.incidence.Edge → Position dimension)
      (radius : frame.remainder.data.incidence.Edge → ℝ)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence),
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
        frame.remainder.data.incidence center radius →
      frame.walkState wf dimension n state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
        (frame.walk wf n).remainder.data.incidence
        (center ∘ frame.walkEdge wf n) (radius ∘ frame.walkEdge wf n)
  | 0, _, _, _, _, inside => inside
  | n + 1, frame, center, radius, state, inside => by
      exact BuildFrame.walkState_position_box wf dimension n (frame.advance wf)
        (center ∘ frame.advanceEdge wf) (radius ∘ frame.advanceEdge wf)
        (frame.advanceState wf dimension state)
        (BuildFrame.advanceState_position_box wf dimension frame center radius state inside)

/-- The dependent frame and its state move together along the literal
build. This private pair avoids assuming an alignment at a later frame. -/
private def BuildFrame.walkedState {target : MoleculeData} (wf : target.WellFormed)
    (dimension n : ℕ) (frame : BuildFrame target)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence) :
    Σ next : BuildFrame target,
      Definition73AllEdgeRealAssociatedVariables dimension next.remainder.data.incidence :=
  ⟨frame.walk wf n, frame.walkState wf dimension n state⟩

private theorem BuildFrame.walkedState_succ_right {target : MoleculeData}
    (wf : target.WellFormed) (dimension : ℕ) :
    ∀ (n : ℕ) (frame : BuildFrame target)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence),
      frame.walkedState wf dimension (n + 1) state =
        let current := frame.walk wf n
        ⟨current.advance wf,
          current.advanceState wf dimension (frame.walkState wf dimension n state)⟩
  | 0, _, _ => rfl
  | n + 1, frame, state => by
      exact BuildFrame.walkedState_succ_right wf dimension n (frame.advance wf)
        (frame.advanceState wf dimension state)

private theorem BuildFrame.walk_succ_right {target : MoleculeData}
    (wf : target.WellFormed) : ∀ (n : ℕ) (frame : BuildFrame target),
      frame.walk wf (n + 1) = (frame.walk wf n).advance wf
  | 0, _ => rfl
  | n + 1, frame => BuildFrame.walk_succ_right wf n (frame.advance wf)

/-- The actual prefix node keeps its supplied continuation literally.
These are constructors of the existing co-spine, not new kernels. -/
def ActualPrefixNodeCases (data : MoleculeData) (wf : data.WellFormed)
    (node : PeelNode data wf) : Prop :=
  (∃ (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection),
      node = PeelNode.ofKept selection step) ∨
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

private theorem actual_peel_node_cases {target : MoleculeData} (wf : target.WellFormed)
    (R : FreeRemainder target) (B : Block target.incidence) (rest : Finset target.incidence.Atom)
    (valid : B.Valid (Finset.univ \ rest)) (disjoint : Disjoint B.atoms rest)
    (image : ∀ y, y ∈ B.atoms ∪ rest ↔ y ∈ Set.range R.atom) :
    ActualPrefixNodeCases R.data R.wf (peelNode wf R B rest valid disjoint image) := by
  have key : ∀ (tag : Tag) (htag : B.tag = tag),
      ActualPrefixNodeCases R.data R.wf
        (peelNodeOfTag wf R B rest tag htag valid disjoint image) := by
    intro tag htag
    cases tag with
    | two =>
        simp only [peelNodeOfTag, twoNode]
        split_ifs
        · exact Or.inl ⟨_, _, rfl⟩
        · unfold twoONode
          dsimp only
          split_ifs <;> exact Or.inl ⟨_, _, rfl⟩
    | three =>
        simp only [peelNodeOfTag, threeNode]
        split_ifs
        · unfold threeCNode
          split_ifs
          · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
          · exact Or.inl ⟨_, _, rfl⟩
        · unfold threeONode
          dsimp only
          split_ifs
          · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
          · exact Or.inl ⟨_, _, rfl⟩
    | isolated => exact Or.inl ⟨_, _, rfl⟩
  exact key B.tag rfl

private theorem transported_spine_eq {target : MoleculeData}
    {R₁ R₂ R₃ : FreeRemainder target} (h₁ : R₁ = R₃) (h₂ : R₂ = R₃)
    (s₁ : CoSpineOn R₁.data R₁.wf) (s₂ : CoSpineOn R₂.data R₂.wf)
    (same : HEq s₁ s₂) :
    Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) h₁) s₁ =
      Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) h₂) s₂ := by
  cases h₁
  cases h₂
  exact eq_of_heq same

private theorem BuildFrame.head {target : MoleculeData} (wf : target.WellFormed)
    (frame : BuildFrame target) (more : 2 ≤ frame.reversed.length) :
    ∃ node : PeelNode frame.remainder.data frame.remainder.wf,
      ∃ remainderEq : (frame.advance wf).remainder = frame.remainder.peel node.selection,
        let next : CoSpineOn (frame.remainder.peel node.selection).data
            (frame.remainder.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) remainderEq)
            ((frame.advance wf).spine wf)
        ActualPrefixNodeCases frame.remainder.data frame.remainder.wf node ∧
          frame.spine wf =
            ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ ∧
          ∀ dimension
            (state : Definition73AllEdgeRealAssociatedVariables dimension
              frame.remainder.data.incidence),
            HEq (frame.advanceState wf dimension state)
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
              let node := peelNode wf R B (∅ ∪ atomsOf (B' :: rest))
                valid.1 valid.2.1 (image_head image)
              refine ⟨node, rfl, actual_peel_node_cases wf R B _ valid.1 valid.2.1
                (image_head image), ?_, fun _ _ => HEq.rfl⟩
              exact build_cons_cons wf R B B' rest valid image

private theorem cut_reader_port_phase (target : MoleculeData) (wf : target.WellFormed)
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
    state.1 (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection dimension
      (ActualNativeFreeSpine.canonicalFamily wf) threshold state regular) _

private theorem BuildFrame.advanceState_facts {target : MoleculeData} (wf : target.WellFormed)
    (frame : BuildFrame target) (dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence)
    (original : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (threshold : ℝ)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily frame.remainder.wf atom).definition73RegularContactStateSet
        threshold)
    (portReads : ∀ p, state.1 (frame.remainder.data.incidence.portEdge p) =
      original.1 (target.incidence.portEdge (frame.remainder.port p)))
    (timeReads : ∀ a, state.2 a = original.2 (frame.remainder.atom a)) :
    (∀ atom, frame.advanceState wf dimension state ∈
      (ActualNativeFreeSpine.canonicalFamily (frame.advance wf).remainder.wf atom).definition73RegularContactStateSet threshold) ∧
      (∀ p, (frame.advanceState wf dimension state).1
          ((frame.advance wf).remainder.data.incidence.portEdge p) =
        original.1 (target.incidence.portEdge ((frame.advance wf).remainder.port p))) ∧
      ∀ a, (frame.advanceState wf dimension state).2 a =
        original.2 ((frame.advance wf).remainder.atom a) := by
  cases frame with
  | mk R rev valid image complete =>
      cases rev with
      | nil => exact ⟨regular, portReads, timeReads⟩
      | cons B tail =>
          cases tail with
          | nil => exact ⟨regular, portReads, timeReads⟩
          | cons B' rest =>
              simp only [BuildFrame.advanceState, BuildFrame.advance]
              refine ⟨ActualRawTerminalFreeDescent.freeReader_regularContact _ _ _ dimension threshold
                state (ActualNativeFreeSpine.canonicalFamily R.wf) _ regular, ?_, ?_⟩
              · intro p
                exact (cut_reader_port_phase _ _ _ true _ state threshold regular p).trans (portReads _)
              · intro a
                exact timeReads (outputAtomEmbedding R.data R.wf _ true a)

private theorem BuildFrame.walkState_facts {target : MoleculeData} (wf : target.WellFormed)
    (dimension : ℕ) (original : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
    (threshold : ℝ) : ∀ (n : ℕ) (frame : BuildFrame target)
      (state : Definition73AllEdgeRealAssociatedVariables dimension frame.remainder.data.incidence),
    (∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily frame.remainder.wf atom).definition73RegularContactStateSet
        threshold) →
    (∀ p, state.1 (frame.remainder.data.incidence.portEdge p) =
      original.1 (target.incidence.portEdge (frame.remainder.port p))) →
    (∀ a, state.2 a = original.2 (frame.remainder.atom a)) →
    (∀ atom, frame.walkState wf dimension n state ∈
      (ActualNativeFreeSpine.canonicalFamily (frame.walk wf n).remainder.wf atom).definition73RegularContactStateSet threshold) ∧
      (∀ p, (frame.walkState wf dimension n state).1
          ((frame.walk wf n).remainder.data.incidence.portEdge p) =
        original.1 (target.incidence.portEdge ((frame.walk wf n).remainder.port p))) ∧
      ∀ a, (frame.walkState wf dimension n state).2 a =
        original.2 ((frame.walk wf n).remainder.atom a)
  | 0, _, _, regular, portReads, timeReads => ⟨regular, portReads, timeReads⟩
  | n + 1, frame, state, regular, portReads, timeReads => by
      obtain ⟨advancedRegular, advancedPorts, advancedTimes⟩ :=
        frame.advanceState_facts wf dimension state original threshold regular portReads timeReads
      exact BuildFrame.walkState_facts wf dimension original threshold n (frame.advance wf)
        (frame.advanceState wf dimension state) advancedRegular advancedPorts advancedTimes

private theorem refinePlanFrom_append {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (left right : M.CutMolecule),
      refinePlanFrom select i (left ++ right) = refinePlanFrom select i left ++
        refinePlanFrom select (i + left.length) right
  | _, [], _ => by simp only [List.nil_append, List.length_nil, Nat.add_zero,
      refinePlanFrom]
  | i, X :: left, right => by
      simp only [List.cons_append, refinePlanFrom]
      rw [refinePlanFrom_append select (i + 1) left right, List.append_assoc]
      have index : i + 1 + left.length = i + (X :: left).length := by
        simp only [List.length_cons]
        omega
      rw [index]

private theorem not_two_of_three {M : RawIncidence} {X : M.CutComponent}
    (three : X.IsThree) : ¬ X.IsTwo := by
  intro two
  obtain ⟨n, atomsN, degree⟩ := three
  obtain ⟨m, atomsM, twoAt⟩ := two
  have same : m = n := by
    have member : m ∈ X.atoms := by rw [atomsM]; simp
    rw [atomsN] at member
    exact Finset.mem_singleton.mp member
  subst same
  have := twoAt.1
  omega

private theorem three_reverse_split {M : RawIncidence} (select : ℕ → Bool)
    (mol : M.CutMolecule) (i : ℕ) (X : M.CutComponent) (site : M.Atom)
    (lookup : mol[i]? = some X) (atoms : X.atoms = {site}) (three : X.IsThree) :
    (refinePlan select mol).reverse =
      (refinePlanFrom select (i + 1) (mol.drop (i + 1))).reverse ++
        (⟨{site}, .three, select i, i⟩ : Block M) ::
          (refinePlanFrom select 0 (mol.take i)).reverse := by
  have takeLength : (mol.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left]
    exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp lookup).1
  have component : refineComponent (select i) i X =
      [⟨{site}, .three, select i, i⟩] := by
    unfold refineComponent
    rw [ite_eq_right (not_two_of_three three), ite_eq_left three, atoms]
  unfold refinePlan
  conv_lhs => rw [split_at lookup]
  rw [refinePlanFrom_append]
  simp only [Nat.zero_add, takeLength, refinePlanFrom, component,
    List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem atomsOf_map_fold {M : RawIncidence} : ∀ L : List (Block M),
    atomsOf L = (L.map Block.atoms).foldr (fun A B => A ∪ B) ∅
  | [] => rfl
  | B :: rest => by rw [atomsOf, List.map_cons, List.foldr_cons, atomsOf_map_fold rest]

private theorem atomsOf_refineComponent {M : RawIncidence} (select : Bool) (i : ℕ)
    (X : M.CutComponent) (elementary : X.IsElementary) (no33B : ¬ X.IsThirtyThreeB) :
    atomsOf (refineComponent select i X) = X.atoms := by
  obtain same | ⟨m, n, _, atoms, _, same⟩ := refineComponent_atoms select i X elementary no33B
  · rw [atomsOf_map_fold, same]
    exact Finset.union_empty _
  · rw [atomsOf_map_fold, same]
    simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty,
      Finset.singleton_union, atoms]

private theorem atomsOf_refinePlanFrom {M : RawIncidence} (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : M.CutMolecule),
      (∀ X ∈ mol, X.IsElementary ∧ ¬ X.IsThirtyThreeB) →
      atomsOf (refinePlanFrom select i mol) = CutMolecule.atomsUnion mol
  | _, [], _ => rfl
  | i, X :: rest, shapes => by
      rw [refinePlanFrom, atomsOf_append,
        atomsOf_refineComponent _ _ _ (shapes X List.mem_cons_self).1
          (shapes X List.mem_cons_self).2,
        atomsOf_refinePlanFrom select (i + 1) rest
          (fun Y member => shapes Y (List.mem_cons_of_mem X member)), atomsUnion_cons]

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

private def componentFrame (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ) : BuildFrame (output.word.target leaf.1) :=
  (initialFrame output leaf no33B).walk (output.word.trace leaf.1).target_wellFormed
    (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))).length

/-- The remainder after exactly n steps of this actual reversed build.
No remainder or build is chosen by the caller. -/
def actualBuildPrefixFreeRemainder (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ) : FreeRemainder (output.word.target leaf.1) :=
  ((initialFrame output leaf no33B).walk
    (output.word.trace leaf.1).target_wellFormed n).remainder

/-- The literal continuation of the same actual build at this prefix. -/
def actualBuildPrefixSpine (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ) :
    CoSpineOn (actualBuildPrefixFreeRemainder output leaf no33B n).data
      (actualBuildPrefixFreeRemainder output leaf no33B n).wf :=
  ((initialFrame output leaf no33B).walk
    (output.word.trace leaf.1).target_wellFormed n).spine
      (output.word.trace leaf.1).target_wellFormed

/-- Every literal leaf of THIS actual build prefix has its original whole
shape. The retained blocks, faithful port visibility and completeness all
come from the same initialFrame.walk; the caller supplies no leaf shape. -/
theorem actual_build_prefix_all_leaf_shapes (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (n : ℕ) :
    AllLeafShapes (actualBuildPrefixSpine output leaf no33B n).1 := by
  let wf := (output.word.trace leaf.1).target_wellFormed
  let root := initialFrame output leaf no33B
  let frame := root.walk wf n
  have faithful : SeesFaithful frame.remainder :=
    BuildFrame.walk_faithful wf n root (seesFaithful_root wf (targetFull output leaf))
  have witnesses : ∀ B ∈ frame.reversed, B.tag = .isolated → IsolatedWitness B := by
    intro B member isolated
    have rootMember := BuildFrame.walk_member wf n root B member
    change B ∈ (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).reverse at rootMember
    exact isolatedWitness_of_mem_refinePlan _ _ B (List.mem_reverse.mp rootMember) isolated
  exact build_allLeafShapes wf (targetFull output leaf) frame.remainder frame.reversed
    frame.valid frame.image faithful frame.complete witnesses

/-- Read through these same literal prefix cuts, keeping the complete
correlated state and original signed clocks. -/
def actualBuildPrefixState (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence) :
    Definition73AllEdgeRealAssociatedVariables dimension
      (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence :=
  (initialFrame output leaf no33B).walkState (output.word.trace leaf.1).target_wellFormed
    dimension n state

/-- Every edge of this literal prefix has its full-free original STAR
reader in the same target molecule, including empty edges. -/
def actualBuildPrefixOriginalEdge (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ) :
    (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence.Edge →
      (output.word.target leaf.1).incidence.Edge :=
  (initialFrame output leaf no33B).walkEdge (output.word.trace leaf.1).target_wellFormed n

/-- Every literal prefix edge retains its original full phase, including
empty edges, by this same free-build STAR reader. -/
theorem actual_build_prefix_all_edge_phase_readback
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (edge : (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence.Edge) :
    (actualBuildPrefixState output leaf no33B n dimension state).1 edge =
      state.1 (actualBuildPrefixOriginalEdge output leaf no33B n edge) :=
  BuildFrame.walkState_all_edge_phase (output.word.trace leaf.1).target_wellFormed
    dimension n (initialFrame output leaf no33B) state edge

/-- The original all-edge position box descends through this actual walk.
This is a pointwise free-reader law, before any source support or OWN-law
integration; no fixed-fiber or caller alignment is imposed. -/
theorem actual_build_prefix_position_box
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n dimension : ℕ)
    (center : (output.word.target leaf.1).incidence.Edge → Position dimension)
    (radius : (output.word.target leaf.1).incidence.Edge → ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (inside : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      (output.word.target leaf.1).incidence center radius) :
    actualBuildPrefixState output leaf no33B n dimension state ∈
      ActualFreeSpatialBoxDescent.edgePositionBox
        (actualBuildPrefixFreeRemainder output leaf no33B n).data.incidence
        (center ∘ actualBuildPrefixOriginalEdge output leaf no33B n)
        (radius ∘ actualBuildPrefixOriginalEdge output leaf no33B n) :=
  BuildFrame.walkState_position_box (output.word.trace leaf.1).target_wellFormed dimension
    n (initialFrame output leaf no33B) center radius state inside

/-- The SAME literal prefix walk retains regular contact, original port
phases and signed clocks. This exposes its existing joint state proof for
the actual numerical CPS fold; the caller supplies only original contact,
never a remainder alignment or a new reader. -/
theorem actual_build_prefix_frame_source_readback
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let read := actualBuildPrefixState output leaf no33B n dimension state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      (∀ port, read.1 (R.data.incidence.portEdge port) =
        state.1 ((output.word.target leaf.1).incidence.portEdge (R.port port))) ∧
      ∀ atom, read.2 atom = state.2 (R.atom atom) := by
  exact BuildFrame.walkState_facts (output.word.trace leaf.1).target_wellFormed dimension
    state epsilon n (initialFrame output leaf no33B) state regular
      (fun _ => rfl) (fun _ => rfl)

/-- The actual final prefix is its literal base leaf, including an empty
plan. The stage is computed from the original refinement plan; no caller
supplies a terminal alignment or a replacement tree. -/
theorem actual_build_prefix_terminal_spine
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    let n := (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length - 1
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    actualBuildPrefixSpine output leaf no33B n = ⟨.leaf R.data R.wf, .leaf R.data R.wf⟩ := by
  intro n R
  apply BuildFrame.walk_terminal
  change (refinePlan (normalThreeSelect output leaf)
    (outputMolecule output.word leaf)).reverse.length ≤ n + 1
  rw [List.length_reverse]
  dsimp only [n]
  omega

private theorem full_leaf_shape_zero_four_or_fortyFour
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (shape : LeafShape data) :
    data.incidence.atomCount = 0 ∨ data.incidence.PieceIsFour Finset.univ Finset.univ ∨
      data.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  have degree (atom : data.incidence.Atom) :
      data.incidence.pieceDegree Finset.univ Finset.univ atom = 4 := by
    rw [data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed
      (data.incidence.isRegular_of_isFull full) (Finset.mem_univ atom)]
    exact degreeIn_univ_of_isFull wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full atom
  rcases shape with empty | two | three | four | pairA | pair44
  · left
    have cardinal : Fintype.card data.incidence.Atom = 0 := by
      rw [← Finset.card_univ, empty, Finset.card_empty]
    simpa only [Identity.card] using cardinal
  · obtain ⟨atom, _one, twoAt⟩ := two
    have four := degree atom
    have twoDegree := twoAt.1
    omega
  · obtain ⟨atom, _one, threeDegree⟩ := three
    have four := degree atom
    omega
  · exact Or.inr (Or.inl four)
  · obtain ⟨⟨first, _last, _different, _pair, _bond, threeDegree, _otherDegree⟩, _⟩ := pairA
    have four := degree first
    omega
  · exact Or.inr (Or.inr pair44)

/-- The actual terminal source is atom-free, a whole Four, or a whole
FortyFour. This reads the same computed base leaf and its inherited Full
property, including an empty plan; it does not remove any empty edge. -/
theorem actual_build_prefix_terminal_whole_shape
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    let n := (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length - 1
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    R.data.incidence.atomCount = 0 ∨ R.data.incidence.PieceIsFour Finset.univ Finset.univ ∨
      R.data.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  intro n R
  have shape := actual_build_prefix_all_leaf_shapes output leaf no33B n
  rw [actual_build_prefix_terminal_spine output leaf no33B] at shape
  exact full_leaf_shape_zero_four_or_fortyFour R.data R.wf R.full shape

/-- The zero prefix is exactly the existing word spine and identity reader. -/
theorem actual_build_prefix_zero (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) :
    actualBuildPrefixSpine output leaf no33B 0 = wordSpine output leaf no33B ∧
      ∀ dimension (state : Definition73AllEdgeRealAssociatedVariables dimension
        (output.word.target leaf.1).incidence),
        actualBuildPrefixState output leaf no33B 0 dimension state = state :=
  ⟨rfl, fun _ _ => rfl⟩

/-- A real nonterminal prefix exposes its literal peel node, continuation
and complete free reader. The only index condition says this actual plan
still has a fixed block and a remaining base; no alignment is assumed. -/
theorem actual_build_prefix_head (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (n : ℕ)
    (more : n + 1 <
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length) :
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    ∃ node : PeelNode R.data R.wf,
      ∃ remainderEq : actualBuildPrefixFreeRemainder output leaf no33B (n + 1) =
          R.peel node.selection,
        let next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf :=
          Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
              CoSpineOn R.data R.wf) remainderEq)
            (actualBuildPrefixSpine output leaf no33B (n + 1))
        ActualPrefixNodeCases R.data R.wf node ∧
          actualBuildPrefixSpine output leaf no33B n =
            ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩ ∧
          ∀ dimension
            (state : Definition73AllEdgeRealAssociatedVariables dimension
              (output.word.target leaf.1).incidence),
            HEq (actualBuildPrefixState output leaf no33B (n + 1) dimension state)
              (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection dimension
                (actualBuildPrefixState output leaf no33B n dimension state)) := by
  let root := initialFrame output leaf no33B
  let wf := (output.word.trace leaf.1).target_wellFormed
  let frame := root.walk wf n
  have rootLength : root.reversed.length =
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).length :=
    List.length_reverse
  have bound : n < root.reversed.length := by rw [rootLength]; omega
  have drop := root.walk_drop wf n bound
  have frameLength : 2 ≤ frame.reversed.length := by
    change 2 ≤ (root.walk wf n).reversed.length
    rw [drop, List.length_drop, rootLength]
    omega
  obtain ⟨node, remainderEq, nodeCases, spineEq, readEq⟩ := frame.head wf frameLength
  have nextR : actualBuildPrefixFreeRemainder output leaf no33B (n + 1) =
      (actualBuildPrefixFreeRemainder output leaf no33B n).peel node.selection :=
    (congrArg BuildFrame.remainder (root.walk_succ_right wf n)).trans remainderEq
  refine ⟨node, nextR, nodeCases, ?_, ?_⟩
  · have pairEq := congrArg (fun next : BuildFrame (output.word.target leaf.1) =>
        (⟨next.remainder, next.spine wf⟩ :
          Σ R : FreeRemainder (output.word.target leaf.1), CoSpineOn R.data R.wf))
      (root.walk_succ_right wf n)
    have sameNext := (Sigma.mk.inj_iff.mp pairEq).2
    have transported := transported_spine_eq nextR remainderEq
      (actualBuildPrefixSpine output leaf no33B (n + 1))
      ((frame.advance wf).spine wf) sameNext
    rw [transported]
    exact spineEq
  · intro dimension state
    have stateEq := (Sigma.mk.inj_iff.mp
      (root.walkedState_succ_right wf dimension n state)).2
    exact stateEq.trans (readEq dimension (root.walkState wf dimension n state))

/-- The actual free remainder reached after the later refined blocks of
the same legal-word output have been peeled. The caller supplies no frame. -/
def actualComponentFreeRemainder (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ) : FreeRemainder (output.word.target leaf.1) :=
  (componentFrame output leaf no33B i).remainder

/-- The continuation uses the existing build on exactly that computed
remainder and the same remaining reversed blocks. -/
def actualComponentSpine (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i : ℕ) :
    CoSpineOn (actualComponentFreeRemainder output leaf no33B i).data
      (actualComponentFreeRemainder output leaf no33B i).wf :=
  (componentFrame output leaf no33B i).spine (output.word.trace leaf.1).target_wellFormed

/-- Read the complete original state through exactly the free outputs that
the same reversed build has already peeled. Fixed copies retain their
actual correlated values; signed clocks are never shifted. -/
def actualComponentState (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output) (i dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence) :
    Definition73AllEdgeRealAssociatedVariables dimension
      (actualComponentFreeRemainder output leaf no33B i).data.incidence :=
  (initialFrame output leaf no33B).walkState (output.word.trace leaf.1).target_wellFormed
    dimension (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))).length state

/-- The component remainder is the actual build prefix determined by the
later refined blocks of the same output. -/
theorem actual_component_remainder_eq_build_prefix (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ) :
    actualComponentFreeRemainder output leaf no33B i =
      actualBuildPrefixFreeRemainder output leaf no33B
        (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
          ((outputMolecule output.word leaf).drop (i + 1))).length := rfl

theorem actual_component_spine_eq_build_prefix (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ) :
    actualComponentSpine output leaf no33B i =
      actualBuildPrefixSpine output leaf no33B
        (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
          ((outputMolecule output.word leaf).drop (i + 1))).length := rfl

theorem actual_component_state_eq_build_prefix (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence) :
    actualComponentState output leaf no33B i dimension state =
      actualBuildPrefixState output leaf no33B
        (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
          ((outputMolecule output.word leaf).drop (i + 1))).length dimension state := rfl

/-- Pointwise regular-contact, all-port phase and signed-clock readback
for the computed actual frame. No ambient AE assertion is restricted to
a fixed fiber, and no phase alignment is assumed at a caller's remainder. -/
theorem actual_component_frame_source_readback (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon) :
    let R := actualComponentFreeRemainder output leaf no33B i
    let read := actualComponentState output leaf no33B i dimension state
    (∀ atom, read ∈ (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) ∧
      (∀ p, read.1 (R.data.incidence.portEdge p) =
        state.1 ((output.word.target leaf.1).incidence.portEdge (R.port p))) ∧
      ∀ a, read.2 a = state.2 (R.atom a) := by
  exact BuildFrame.walkState_facts (output.word.trace leaf.1).target_wellFormed dimension
    state epsilon _ (initialFrame output leaf no33B) state regular
      (fun _ => rfl) (fun _ => rfl)

private theorem componentFrame_three (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree) :
    (componentFrame output leaf no33B i).reversed =
      (⟨{site}, .three, normalThreeSelect output leaf i, i⟩ :
        Block (output.word.target leaf.1).incidence) ::
        (refinePlanFrom (normalThreeSelect output leaf) 0
          ((outputMolecule output.word leaf).take i)).reverse := by
  have split := three_reverse_split (normalThreeSelect output leaf)
    (outputMolecule output.word leaf) i X site lookup atoms three
  unfold componentFrame
  rw [BuildFrame.walk_drop _ _ _ (by
    change _ < (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).reverse.length
    rw [split, List.length_append, List.length_reverse, List.length_cons]
    omega)]
  change (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse.drop
    (refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))).length = _
  rw [split, ← List.length_reverse (as :=
    refinePlanFrom (normalThreeSelect output leaf) (i + 1)
      ((outputMolecule output.word leaf).drop (i + 1))), List.drop_left]

private theorem componentFrame_rest_atoms (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ) :
    atomsOf ((refinePlanFrom (normalThreeSelect output leaf) 0
      ((outputMolecule output.word leaf).take i)).reverse) =
        CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i) := by
  rw [atomsOf_reverse]
  exact atomsOf_refinePlanFrom _ _ _
    (fun X member => output_shapes output leaf (no33B leaf) X (List.mem_of_mem_take member))

/-- The actual Three frame contains precisely its original site and the
original earlier components' atoms. This is the computed build's image. -/
theorem actual_component_three_frame_atom_range (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree) :
    ∀ x, x ∈ Set.range (actualComponentFreeRemainder output leaf no33B i).atom ↔
      x ∈ {site} ∪ CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i) := by
  intro x
  have image := (componentFrame output leaf no33B i).image x
  rw [componentFrame_three output leaf no33B i X site lookup atoms three] at image
  change (x ∈ {site} ∪ atomsOf _) ↔ _ at image
  rw [componentFrame_rest_atoms output leaf no33B i] at image
  exact image.symm

/-- Every original port at a surviving atom lifts through the literal
constructed free frame; completeness is inherited at every actual peel. -/
theorem actual_component_frame_ports_complete (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ) :
    PortsComplete (actualComponentFreeRemainder output leaf no33B i) :=
  (componentFrame output leaf no33B i).complete

private theorem original_fixed_port (output : Output constants input)
    (leaf : Leaf output.word) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site})
    (q : (output.word.target leaf.1).incidence.Port)
    (owner : (output.word.target leaf.1).incidence.portAtom q = site) :
    X.IsFixedPort q ↔ (output.word.target leaf.1).incidence.portForm
      (Finset.univ \ CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i)) q =
        .nonemptyEnd .fixed := by
  let target := output.word.target leaf.1
  let wf := (output.word.trace leaf.1).target_wellFormed
  let S := Finset.univ \ CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i)
  have chronological := equiv_chronologicalPiece
    (deadEarlier_run leaf.2 (initialState target) (output.legal leaf)
      (deadEarlier_initial target.incidence)) lookup
  change X.Equiv ((remainderOf target.incidence S).piece X.atoms) at chronological
  have inside : target.incidence.portAtom q ∈ X.atoms := by rw [atoms, owner]; simp
  have form : X.portForm q = target.incidence.piecePortForm S {site} q := by
    rw [chronological.portForm_eq inside,
      piece_remainderOf_portForm target.incidence wf.linePathWellFormed wf.parentAcyclic
        (target.incidence.isRegular_of_isFull (targetFull output leaf)) S X.atoms inside, atoms]
  have sets := target.incidence.fixedPiecePortsAt_eq wf.linePathWellFormed
    (target.incidence.isRegular_of_isFull (targetFull output leaf))
    (S := S) (Finset.mem_singleton_self site)
  have ownerT : target.incidence.portAtom q = site := owner
  have forms : target.incidence.piecePortForm S {site} q = .nonemptyEnd .fixed ↔
      target.incidence.portForm S q = .nonemptyEnd .fixed := by
    have same : q ∈ target.incidence.fixedPiecePortsAt S {site} site ↔
        q ∈ target.incidence.fixedPortsIn S site := by rw [sets]
    simpa only [target.incidence.mem_fixedPiecePortsAt, target.incidence.mem_fixedPortsIn,
      ownerT, true_and] using same
  change (target.incidence.portAtom q ∈ X.atoms ∧ X.portForm q = _) ↔ _
  rw [form]
  exact (and_iff_right inside).trans forms

private theorem original_three_peel {target : MoleculeData} (wf : target.WellFormed)
    (R : FreeRemainder target) (site : target.incidence.Atom)
    (kind : target.incidence.atomKind site = .C) (i : ℕ)
    (rest : Finset target.incidence.Atom)
    (valid : (⟨{site}, .three, false, i⟩ : Block target.incidence).Valid
      (Finset.univ \ rest)) (disjoint : Disjoint ({site} : Finset target.incidence.Atom) rest)
    (image : ∀ x, x ∈ {site} ∪ rest ↔ x ∈ Set.range R.atom) :
    ∃ s : R.data.incidence.Atom, R.atom s = site ∧
      ∃ kindR : R.data.incidence.atomKind s = .C,
        ∃ shape : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ Finset.univ,
          peelNode wf R ⟨{site}, .three, false, i⟩ rest valid disjoint image =
            threeCNode R.data R.wf R.full s kindR shape false := by
  change ThreeValid (⟨{site}, .three, false, i⟩ : Block target.incidence) rest at valid
  have chosen : Classical.choose valid = site :=
    Finset.singleton_injective (Classical.choose_spec valid).1.symm
  let s := blockAtom R (Classical.choose_spec valid).1 image
  have read : R.atom s = site := (blockAtom_spec R (Classical.choose_spec valid).1 image).trans chosen
  have kindR : R.data.incidence.atomKind s = .C := by rw [R.atomKind, read]; exact kind
  refine ⟨s, read, kindR, ?_⟩
  change ∃ shape, threeNode R ⟨{site}, .three, false, i⟩ rest valid disjoint image = _
  unfold threeNode
  dsimp only
  rw [dite_eq_left kindR]
  exact ⟨_, rfl⟩

private theorem normalC_continuation (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (s : data.incidence.Atom) (kind : data.incidence.atomKind s = .C)
    (shape : (generalCutOutputData data wf (Finset.univ.erase s) false).incidence.PieceIsThree
      Finset.univ Finset.univ) (node : PeelNode data wf)
    (same : node = threeCNode data wf full s kind shape false)
    (tail : CoSpineOn (generalCutOutputData data wf node.selection true)
      (generalCutOutputData_wellFormed data wf node.selection true)) :
    ∃ (free : ActualProfileCutTree.CutTree (generalCutOutputData data wf (Finset.univ.erase s) true)
        (generalCutOutputData_wellFormed data wf (Finset.univ.erase s) true))
      (next : CoSpine free),
      (⟨ActualProfileCutTree.CutTree.cut node.selection tail.1 (.leaf _ _),
        node.node tail.1 tail.2⟩ : CoSpineOn data wf) =
      ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
        CoSpine.kept (Finset.univ.erase s)
          (.normalC s kind shape (Classical.choice (exists_collisionGeometry data wf s full kind shape)))
          free next⟩ := by
  subst node
  exact ⟨tail.1, tail.2, rfl⟩

private theorem frame_three_head {target : MoleculeData} (wf : target.WellFormed)
    (full : target.IsFull) (R : FreeRemainder target) (site : target.incidence.Atom)
    (kind : target.incidence.atomKind site = .C) (i : ℕ)
    (rest : List (Block target.incidence))
    (valid : RevValid ∅ ((⟨{site}, .three, false, i⟩ : Block target.incidence) :: rest))
    (image : ∀ x, x ∈ atomsOf ((⟨{site}, .three, false, i⟩ : Block target.incidence) :: rest) ↔
      x ∈ Set.range R.atom) :
    ∃ s : R.data.incidence.Atom, R.atom s = site ∧
      ∃ kindR : R.data.incidence.atomKind s = .C,
        ∃ (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ Finset.univ)
          (free : ActualProfileCutTree.CutTree (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
            (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
          (next : CoSpine free),
          build wf R (⟨{site}, .three, false, i⟩ :: rest) valid image =
            ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
              CoSpine.kept (Finset.univ.erase s)
                (.normalC s kindR shape
                  (Classical.choice (exists_collisionGeometry R.data R.wf s R.full kindR shape)))
                free next⟩ := by
  cases rest with
  | nil =>
      have head := valid.1
      change ∃ x : target.incidence.Atom, ({site} : Finset target.incidence.Atom) = {x} ∧
        target.incidence.degreeIn (Finset.univ \ (∅ ∪ ∅)) x = 3 at head
      obtain ⟨x, _, degree⟩ := head
      rw [Finset.empty_union, Finset.sdiff_empty,
        degreeIn_univ_of_isFull wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full] at degree
      norm_num at degree
  | cons B' tail =>
      rw [build_cons_cons]
      obtain ⟨s, read, kindR, shape, nodeEq⟩ := original_three_peel wf R site kind i
        (∅ ∪ atomsOf (B' :: tail)) valid.1 valid.2.1 (image_head image)
      let node := peelNode wf R ⟨{site}, .three, false, i⟩ (∅ ∪ atomsOf (B' :: tail))
        valid.1 valid.2.1 (image_head image)
      let next := build wf (R.peel node.selection) (B' :: tail) valid.2.2
        (image_next wf R ⟨{site}, .three, false, i⟩ (B' :: tail) valid.1 valid.2.1 image)
      exact ⟨s, read, kindR, shape, normalC_continuation R.data R.wf R.full s kindR
        shape node nodeEq next⟩

/-- The computed nonroot Three frame really is the same existing build's
canonical kept C node at that original site, with its own actual free
continuation. A separately existing kernel is never substituted. -/
theorem actual_unselected_c_three_frame_head (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    let R := actualComponentFreeRemainder output leaf no33B i
    ∃ s : R.data.incidence.Atom, R.atom s = site ∧
      ∃ kindR : R.data.incidence.atomKind s = .C,
        ∃ (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.PieceIsThree Finset.univ Finset.univ)
          (free : ActualProfileCutTree.CutTree (generalCutOutputData R.data R.wf (Finset.univ.erase s) true)
            (generalCutOutputData_wellFormed R.data R.wf (Finset.univ.erase s) true))
          (next : CoSpine free),
          actualComponentSpine output leaf no33B i =
            ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase s) free (.leaf _ _),
              CoSpine.kept (Finset.univ.erase s)
                (.normalC s kindR shape
                  (Classical.choice (exists_collisionGeometry R.data R.wf s R.full kindR shape)))
                free next⟩ := by
  let frame := componentFrame output leaf no33B i
  have remaining := componentFrame_three output leaf no33B i X site lookup atoms three
  rw [unselected] at remaining
  have valid := frame.valid
  have image := frame.image
  change ∃ s, frame.remainder.atom s = site ∧ ∃ kindR shape free next,
    build (output.word.trace leaf.1).target_wellFormed frame.remainder frame.reversed valid image = _
  revert valid image
  generalize revEq : frame.reversed = rev
  intro valid image
  have same := revEq.symm.trans remaining
  clear revEq
  subst rev
  exact frame_three_head (output.word.trace leaf.1).target_wellFormed
    (targetFull output leaf) frame.remainder site kind i _ valid image

/-- Every original Three is read at its computed frame, not only at the
root head. Its original fixed ports are exactly the fixed ports of that
frame's canonical C child, and every original port at the site lifts to the
same child. All maps are the actual iterated free-output decoders. -/
theorem actual_original_c_three_frame_ports (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C) :
    let R := actualComponentFreeRemainder output leaf no33B i
    ∃ s : R.data.incidence.Atom, R.atom s = site ∧ R.data.incidence.atomKind s = .C ∧
      let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
      fixed.incidence.PieceIsThree Finset.univ Finset.univ ∧
        (∀ p : fixed.incidence.Port,
          X.IsFixedPort (R.port
            (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false p).val) ↔
              fixed.incidence.edgeForm (fixed.incidence.portEdge p) = .nonemptyEnd .fixed) ∧
        ∀ q : (output.word.target leaf.1).incidence.Port,
          (output.word.target leaf.1).incidence.portAtom q = site →
          ∃ p : fixed.incidence.Port,
            R.port (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false p).val = q := by
  let frame := componentFrame output leaf no33B i
  let R := actualComponentFreeRemainder output leaf no33B i
  let before := CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i)
  have remaining := componentFrame_three output leaf no33B i X site lookup atoms three
  have restAtoms := componentFrame_rest_atoms output leaf no33B i
  have image : ∀ x, x ∈ ({site} : Finset (output.word.target leaf.1).incidence.Atom) ∪ before ↔
      x ∈ Set.range R.atom := by
    intro x
    have same := frame.image x
    rw [remaining] at same
    change (x ∈ {site} ∪ atomsOf _) ↔ _ at same
    rw [restAtoms] at same
    exact same
  have valid := frame.valid
  rw [remaining] at valid
  have absent : site ∉ before := by
    intro member
    exact Finset.disjoint_left.mp valid.2.1 (Finset.mem_singleton_self site)
      (Finset.mem_union_right _ (restAtoms.symm ▸ member))
  obtain ⟨s, read⟩ := (image site).mp (Finset.mem_union_left _ (Finset.mem_singleton_self site))
  have hs : R.atom s ∉ before := by rw [read]; exact absent
  have imageS : ∀ x, x ∈ {R.atom s} ∪ before ↔ x ∈ Set.range R.atom := by
    rw [read]; exact image
  have degreeOriginal : (output.word.target leaf.1).incidence.degreeIn
      (Finset.univ \ before) site = 3 := by
    have shape := valid.1
    change ∃ n, ({site} : Finset (output.word.target leaf.1).incidence.Atom) = {n} ∧
      (output.word.target leaf.1).incidence.degreeIn
        (Finset.univ \ (∅ ∪ atomsOf _)) n = 3 at shape
    obtain ⟨n, singleton, degree⟩ := shape
    have same : site = n := Finset.singleton_injective singleton
    simpa only [← same, Finset.empty_union, restAtoms] using degree
  have degreeR : R.data.incidence.degreeIn {s} s = 3 := by
    rw [R.degree_singleton s before hs imageS, read]
    exact degreeOriginal
  have localShape : R.data.incidence.PieceIsThree {s} {s} := by
    refine ⟨s, rfl, ?_⟩
    rw [R.data.incidence.pieceDegree_eq_degreeIn R.wf.linePathWellFormed
      (R.data.incidence.isRegular_of_isFull R.full) (Finset.mem_singleton_self s)]
    exact degreeR
  have shape := (fixedLeaf_shapes R.data R.wf
    (R.data.incidence.isRegular_of_isFull R.full) s).2 localShape
  have kindR : R.data.incidence.atomKind s = .C := by rw [R.atomKind, read]; exact kind
  refine ⟨s, read, kindR, shape, ?_, ?_⟩
  · intro p
    let q := (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false p).val
    have ownerR : R.data.incidence.portAtom q = s := by
      have outside := of_decide_eq_false
        (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false p).property
      by_contra different
      exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
    have owner : (output.word.target leaf.1).incidence.portAtom (R.port q) = site := by
      rw [← R.portAtom, ownerR, read]
    have original := original_fixed_port output leaf i X site lookup atoms (R.port q) owner
    have singleton := R.fixed_singleton s before hs imageS q
    have bridge := p1218_actual_fixed_cPort_fixed_sdiff_iff R.data R.wf {s} ∅
    dsimp only at bridge
    rw [Finset.compl_singleton] at bridge
    have child : (generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.portForm
        Finset.univ p = .nonemptyEnd .fixed ↔
        R.data.incidence.portForm {s} q = .nonemptyEnd .fixed := by
      simpa only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty]
        using bridge p (Finset.notMem_empty _) (by rw [ownerR]; exact kindR)
    rw [(generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.portForm_of_intact
      ((generalCutOutputData R.data R.wf (Finset.univ.erase s) false).incidence.segmentIntact_univ _)]
      at child
    exact original.trans (singleton.symm.trans child.symm)
  · intro q owner
    have complete : PortsComplete R := frame.complete
    obtain ⟨r, decoded⟩ := complete q s (owner.trans read.symm)
    have ownerR : R.data.incidence.portAtom r = s := by
      apply R.atom.injective
      rw [R.portAtom, decoded]
      exact owner.trans read.symm
    have allocation : decide (R.data.incidence.portAtom r ∈ Finset.univ.erase s) = false := by
      rw [ownerR]; simp
    refine ⟨(generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false).symm
      ⟨r, allocation⟩, ?_⟩
    change R.port ((generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false)
      ((generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false).symm
        ⟨r, allocation⟩)).val = q
    rw [Equiv.apply_symm_apply]
    exact decoded

/-- An original unselected C-three supplies corrected goodness and its
unique original fixed end is the SAME computed child's native fixed slot
zero. The original component is not a separately classified 33A half. -/
theorem actual_unselected_c_three_frame_fixed_slot (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∧
      let R := actualComponentFreeRemainder output leaf no33B i
      ∃ s : R.data.incidence.Atom, R.atom s = site ∧
        ∃ kindR : R.data.incidence.atomKind s = .C,
          let fixed := generalCutOutputData R.data R.wf (Finset.univ.erase s) false
          ∃ shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ,
            ∃ port : fixed.incidence.Port,
              X.IsFixedPort (R.port
                (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false port).val) ∧
              (∀ e1, X.IsFixedPort e1 → e1 = R.port
                (generalCutOutputPortEquiv R.data R.wf (Finset.univ.erase s) false port).val) ∧
              (∀ atom : fixed.incidence.Atom,
                let p := nativePresentations R.data R.wf s R.full kindR shape
                  (ActualNativeFreeSpine.canonicalFamily R.wf) atom
                (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
                  else p.topPortAtSlot 0) = port) ∧
              ∀ (dimension : ℕ)
                (state : Definition73AllEdgeRealAssociatedVariables dimension
                  (output.word.target leaf.1).incidence),
                (∀ atom, state ∈
                  (ActualNativeFreeSpine.canonicalFamily
                    (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet epsilon) →
                (∀ q : fixed.incidence.Port,
                  (ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
                    (actualComponentState output leaf no33B i dimension state)).1
                      (fixed.incidence.portEdge q) =
                    state.1 ((output.word.target leaf.1).incidence.portEdge
                      (R.port (generalCutOutputPortEquiv R.data R.wf
                        (Finset.univ.erase s) false q).val))) ∧
                ∀ atom : fixed.incidence.Atom,
                  (ActualNormalCFixedReadback.actualFixedReader R.data R.wf s
                    (actualComponentState output leaf no33B i dimension state)).2 atom =
                    state.2 site := by
  have good : InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X := by
    by_contra notGood
    have normal : InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X :=
      Or.inr (Or.inl ⟨three, notGood⟩)
    have flagged := (normalThreeSelect_iff output leaf i).mpr ⟨X, lookup, three, normal⟩
    rw [unselected] at flagged
    cases flagged
  refine ⟨good, ?_⟩
  let R := actualComponentFreeRemainder output leaf no33B i
  obtain ⟨s, read, kindR, shape, portReader, portComplete⟩ :=
    actual_original_c_three_frame_ports output leaf no33B i X site lookup atoms three kind
  obtain ⟨port, _schedule, fixedForm, uniqueFixed, geometry⟩ :=
    ActualNormalCNativeFactory.exists_extreme_native_source R.data R.wf s
      R.full kindR shape (ActualNativeFreeSpine.canonicalFamily R.wf)
  refine ⟨s, read, kindR, shape, port, (portReader port).mpr fixedForm, ?_, ?_, ?_⟩
  · intro e1 fixedEnd
    have owner : (output.word.target leaf.1).incidence.portAtom e1 = site := by
      change (_ ∈ X.atoms ∧ _) at fixedEnd
      rw [atoms] at fixedEnd
      exact Finset.mem_singleton.mp fixedEnd.1
    obtain ⟨q, decoded⟩ := portComplete e1 owner
    have qFixed := (portReader q).mp (decoded ▸ fixedEnd)
    have same := (uniqueFixed q).mp qFixed
    rw [same] at decoded
    exact decoded.symm
  · intro atom
    dsimp only
    rcases geometry with top | bottom
    · rw [ite_eq_right (by rw [top.1]; decide)]
      exact top.2.2.1 atom
    · rw [ite_eq_left bottom.1]
      exact bottom.2.2.1 atom
  · intro dimension state regular
    obtain ⟨frameRegular, framePorts, frameTimes⟩ :=
      actual_component_frame_source_readback output leaf no33B i dimension state regular
    refine ⟨?_, ?_⟩
    · intro q
      exact (cut_reader_port_phase R.data R.wf (Finset.univ.erase s) false dimension
        (actualComponentState output leaf no33B i dimension state) epsilon frameRegular q).trans (framePorts _)
    · intro atom
      exact (ActualNormalCFixedReadback.actualFixedReader_time R.data R.wf s
        (actualComponentState output leaf no33B i dimension state) atom).trans ((frameTimes s).trans (congrArg state.2 read))

end

end Boltzmann.Estimates.Section92ActualWordCanonicalThreeFrameReadback
