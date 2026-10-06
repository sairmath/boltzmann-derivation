module

public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJoint

/-!
Pure typed readback of the original afterActualNode choice and actualPrefix
successor. Whole CPSAt equality retains all choices, angles and lift inputs
for the same-current numerical fold. No numerical estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadback

open Classical Boltzmann.Molecule
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open Section92ActualCanonicalPrefixJoint Section92ActualWordCanonicalThreeFrameReadback

open scoped ENNReal

noncomputable section

/-- The original selected operation, including its exact choice certificate,
continuation and WHOLE CPS package. The output index is independent, so the
literal successor after undoRemainderCast is accepted without replacing it. -/
def AfterActualNodeReadback
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterS : CoSpineOn afterR.data afterR.wf}
    (after : CPSAt dimension afterR afterS) : Prop :=
    (∃ kept : (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNode.ofKept selection step),
      let selection := Classical.choose kept
      let step : KeptStep R.data R.wf selection :=
        Classical.choose (Classical.choose_spec kept)
      node = PeelNode.ofKept selection step ∧
        ∃ (next' : CoSpineOn (R.peel selection).data (R.peel selection).wf)
          (head' : CPSAt dimension R
            ⟨.cut selection next'.1 (.leaf _ _), .kept selection step next'.1 next'.2⟩),
          HEq next' next ∧ HEq head' current ∧
            HEq after (head'.afterKept R selection step next' epsilon)) ∨
    (∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNode.ofKept selection step),
      ∃ selectedO : (∃ (child : MoleculeData) (deletion : ODeletion R.data child)
          (shape : (generalCutOutputData R.data R.wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
              Finset.univ Finset.univ),
          node = ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩),
        let child := Classical.choose selectedO
        let deletion : ODeletion R.data child :=
          Classical.choose (Classical.choose_spec selectedO)
        let shape : (generalCutOutputData R.data R.wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
              Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec selectedO))
        node = ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩ ∧
          ∃ (next' : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
              (R.peel (Finset.univ.erase deletion.site.atom)).wf)
            (head' : CPSAt dimension R
              ⟨.cut (Finset.univ.erase deletion.site.atom) next'.1 (.leaf _ _),
                .normalSelect deletion shape next'.1 next'.2⟩),
            HEq next' next ∧ HEq head' current ∧
              HEq after (head'.afterSelectedO R deletion shape next' epsilon)) ∨
    (∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNode.ofKept selection step),
      ∃ _ : ¬ (∃ (child : MoleculeData) (deletion : ODeletion R.data child)
          (shape : (generalCutOutputData R.data R.wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
              Finset.univ Finset.univ),
          node = ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩),
        ∃ selectedC : (∃ (site : R.data.incidence.Atom)
            (kind : R.data.incidence.atomKind site = .C)
            (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
              false).incidence.PieceIsThree Finset.univ Finset.univ),
            node = ⟨Finset.univ.erase site,
              fun free next => .collisionSelect R.wf site kind shape free next⟩),
          let site := Classical.choose selectedC
          let kind : R.data.incidence.atomKind site = .C :=
            Classical.choose (Classical.choose_spec selectedC)
          let shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
              false).incidence.PieceIsThree Finset.univ Finset.univ :=
            Classical.choose (Classical.choose_spec (Classical.choose_spec selectedC))
          node = ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩ ∧
            ∃ (next' : CoSpineOn (R.peel (Finset.univ.erase site)).data
                (R.peel (Finset.univ.erase site)).wf)
              (head' : CPSAt dimension R
                ⟨.cut (Finset.univ.erase site) next'.1 (.leaf _ _),
                  .collisionSelect R.wf site kind shape next'.1 next'.2⟩),
              HEq next' next ∧ HEq head' current ∧
                HEq after (head'.afterSelectedC R site kind shape next' epsilon))

/-- Changing only the OUTPUT by an already proved whole-package HEq does
not change the chosen-operation packet. This serves actualPrefix's undo. -/
private theorem afterActualNodeReadback_of_heq
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterS : CoSpineOn afterR.data afterR.wf}
    {afterR' : FreeRemainder target} {afterS' : CoSpineOn afterR'.data afterR'.wf}
    {after : CPSAt dimension afterR afterS} {after' : CPSAt dimension afterR' afterS'}
    (same : HEq after after')
    (read : AfterActualNodeReadback R node next epsilon current after) :
    AfterActualNodeReadback R node next epsilon current after' := by
  unfold AfterActualNodeReadback at read ⊢
  rcases read with kept | selectedO | selectedC
  · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    exact Or.inl ⟨certificate, nodeEq, next', head', nextRead, headRead,
      same.symm.trans afterRead⟩
  · rcases selectedO with
      ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    exact Or.inr (Or.inl ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead,
      same.symm.trans afterRead⟩)
  · rcases selectedC with
      ⟨notKept, notSelectedO, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    exact Or.inr (Or.inr ⟨notKept, notSelectedO, certificate, nodeEq, next', head',
      nextRead, headRead, same.symm.trans afterRead⟩)

universe u v w z

private theorem original_data_pair_back_heq
    {I : Type u} {i j : I}
    (Arg₁ : I → Type v) (Arg₂ : (index : I) → Arg₁ index → Type w)
    (same : i = j) (a : Arg₁ j) (b : Arg₂ j a) :
    let original : Sigma (Arg₂ i) :=
      Eq.mp (congrArg (fun index => Sigma (Arg₂ index)) same.symm) ⟨a, b⟩
    HEq original.1 a ∧ HEq original.2 b := by
  cases same
  exact ⟨HEq.rfl, HEq.rfl⟩

-- Original proof arguments are transported along the SAME equality as well.
-- For Good/cases/notKept/notO/selectedC, instantiate Arg with the data Sigma packet.
-- This helper consumes the original proof; it does not reconstruct nodeCases support.

private theorem original_proof_back
    {I : Type u} {i j : I} (Arg : I → Type v)
    (predicate : (index : I) → Arg index → Prop)
    (same : i = j) (arg : Arg j) (proof : predicate j arg) :
    predicate i (Eq.mp (congrArg Arg same.symm) arg) := by
  cases same
  exact proof

-- EXACT curried shape of the hardest C factory recursor: two data arguments,
-- then five original proof arguments, then a Subtype whose value is the whole CPSAt.
-- This replaces an unjustified HEq.rfl on an APPLIED Eq.rec. It moves only the
-- original function cast across its ORIGINAL arguments; it introduces no operator.

private theorem original_rec_apply_two_five_proofs_val_heq
    {I : Type u} {i j : I}
    (Arg₁ : I → Type v) (Arg₂ : (index : I) → Arg₁ index → Type w)
    (P₁ P₂ P₃ P₄ P₅ : (index : I) → (a : Arg₁ index) → Arg₂ index a → Prop)
    (Value : (index : I) → (a : Arg₁ index) → Arg₂ index a → Type z)
    (Test : (index : I) → (a : Arg₁ index) → (b : Arg₂ index a) → Value index a b → Prop)
    (same : i = j)
    (f : (a : Arg₁ i) → (b : Arg₂ i a) →
      P₁ i a b → P₂ i a b → P₃ i a b → P₄ i a b → P₅ i a b →
      {value : Value i a b // Test i a b value})
    (a : Arg₁ j) (b : Arg₂ j a)
    (p₁ : P₁ j a b) (p₂ : P₂ j a b) (p₃ : P₃ j a b)
    (p₄ : P₄ j a b) (p₅ : P₅ j a b)
    (originalA : Arg₁ i) (originalB : Arg₂ i originalA)
    (q₁ : P₁ i originalA originalB) (q₂ : P₂ i originalA originalB)
    (q₃ : P₃ i originalA originalB) (q₄ : P₄ i originalA originalB)
    (q₅ : P₅ i originalA originalB)
    (firstRead : HEq a originalA) (secondRead : HEq b originalB) :
    HEq
      ((Eq.rec (motive := fun index _ =>
          (a : Arg₁ index) → (b : Arg₂ index a) →
            P₁ index a b → P₂ index a b → P₃ index a b →
              P₄ index a b → P₅ index a b →
              {value : Value index a b // Test index a b value}) f same)
        a b p₁ p₂ p₃ p₄ p₅).1
      (f originalA originalB q₁ q₂ q₃ q₄ q₅).1 := by
  cases same
  have firstEq : a = originalA := eq_of_heq firstRead
  cases firstEq
  have secondEq : b = originalB := eq_of_heq secondRead
  cases secondEq
  exact HEq.rfl

private theorem original_rec_apply_two_three_proofs_val_heq
    {I : Type u} {i j : I}
    (Arg₁ : I → Type v) (Arg₂ : (index : I) → Arg₁ index → Type w)
    (P₁ P₂ P₃ : (index : I) → (a : Arg₁ index) → Arg₂ index a → Prop)
    (Value : (index : I) → (a : Arg₁ index) → Arg₂ index a → Type z)
    (Test : (index : I) → (a : Arg₁ index) → (b : Arg₂ index a) → Value index a b → Prop)
    (same : i = j)
    (f : (a : Arg₁ i) → (b : Arg₂ i a) →
      P₁ i a b → P₂ i a b → P₃ i a b →
      {value : Value i a b // Test i a b value})
    (a : Arg₁ j) (b : Arg₂ j a)
    (p₁ : P₁ j a b) (p₂ : P₂ j a b) (p₃ : P₃ j a b)
    (originalA : Arg₁ i) (originalB : Arg₂ i originalA)
    (q₁ : P₁ i originalA originalB) (q₂ : P₂ i originalA originalB) (q₃ : P₃ i originalA originalB)
    (firstRead : HEq a originalA) (secondRead : HEq b originalB) :
    HEq
      ((Eq.rec (motive := fun index _ =>
          (a : Arg₁ index) → (b : Arg₂ index a) →
            P₁ index a b → P₂ index a b → P₃ index a b →
              {value : Value index a b // Test index a b value}) f same)
        a b p₁ p₂ p₃).1
      (f originalA originalB q₁ q₂ q₃).1 := by
  cases same
  have firstEq : a = originalA := eq_of_heq firstRead
  cases firstEq
  have secondEq : b = originalB := eq_of_heq secondRead
  cases secondEq
  exact HEq.rfl

private theorem original_rec_apply_two_four_proofs_val_heq
    {I : Type u} {i j : I}
    (Arg₁ : I → Type v) (Arg₂ : (index : I) → Arg₁ index → Type w)
    (P₁ P₂ P₃ P₄ : (index : I) → (a : Arg₁ index) → Arg₂ index a → Prop)
    (Value : (index : I) → (a : Arg₁ index) → Arg₂ index a → Type z)
    (Test : (index : I) → (a : Arg₁ index) → (b : Arg₂ index a) → Value index a b → Prop)
    (same : i = j)
    (f : (a : Arg₁ i) → (b : Arg₂ i a) →
      P₁ i a b → P₂ i a b → P₃ i a b → P₄ i a b →
      {value : Value i a b // Test i a b value})
    (a : Arg₁ j) (b : Arg₂ j a)
    (p₁ : P₁ j a b) (p₂ : P₂ j a b) (p₃ : P₃ j a b) (p₄ : P₄ j a b)
    (originalA : Arg₁ i) (originalB : Arg₂ i originalA)
    (q₁ : P₁ i originalA originalB) (q₂ : P₂ i originalA originalB) (q₃ : P₃ i originalA originalB) (q₄ : P₄ i originalA originalB)
    (firstRead : HEq a originalA) (secondRead : HEq b originalB) :
    HEq
      ((Eq.rec (motive := fun index _ =>
          (a : Arg₁ index) → (b : Arg₂ index a) →
            P₁ index a b → P₂ index a b → P₃ index a b → P₄ index a b →
              {value : Value index a b // Test index a b value}) f same)
        a b p₁ p₂ p₃ p₄).1
      (f originalA originalB q₁ q₂ q₃ q₄).1 := by
  cases same
  have firstEq : a = originalA := eq_of_heq firstRead
  cases firstEq
  have secondEq : b = originalB := eq_of_heq secondRead
  cases secondEq
  exact HEq.rfl

/-- Read the original branch choice by transporting its continuation and
whole current along the original node equality. -/
private theorem generic_afterActualNode_readback
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNode R.data R.wf)
    (next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAt dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (nodeCases : ActualPrefixNodeCases R.data R.wf node)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    AfterActualNodeReadback R node next epsilon current
      (CPSAt.afterActualNode R node next epsilon current originalIntegral Q reader
        good nodeCases originalSupport).1 := by
  classical
  let Next (index : PeelNode R.data R.wf) : Type :=
    CoSpineOn (R.peel index.selection).data (R.peel index.selection).wf
  let Head (index : PeelNode R.data R.wf) (continuation : Next index) : Type :=
    CPSAt dimension R
      ⟨.cut index.selection continuation.1 (.leaf _ _),
        index.node continuation.1 continuation.2⟩
  let G (index : PeelNode R.data R.wf) (continuation : Next index)
      (head : Head index continuation) : Prop :=
    head.Good epsilon originalIntegral Q reader
  let Cases (index : PeelNode R.data R.wf) (continuation : Next index)
      (_ : Head index continuation) : Prop := ActualPrefixNodeCases R.data R.wf index
  let Kept (index : PeelNode R.data R.wf) : Prop :=
    ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), index = PeelNode.ofKept selection step
  let SelectedO (index : PeelNode R.data R.wf) : Prop :=
    ∃ (child : MoleculeData) (deletion : ODeletion R.data child)
      (shape : (generalCutOutputData R.data R.wf
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ),
      index = ⟨Finset.univ.erase deletion.site.atom,
        fun free next => .normalSelect deletion shape free next⟩
  let SelectedC (index : PeelNode R.data R.wf) : Prop :=
    ∃ (site : R.data.incidence.Atom) (kind : R.data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
        false).incidence.PieceIsThree Finset.univ Finset.univ),
      index = ⟨Finset.univ.erase site,
        fun free next => .collisionSelect R.wf site kind shape free next⟩
  let Value (index : PeelNode R.data R.wf) (continuation : Next index)
      (_ : Head index continuation) : Type :=
    CPSAt dimension (R.peel index.selection) continuation
  let Test (index : PeelNode R.data R.wf) (continuation : Next index)
      (head : Head index continuation) (after : Value index continuation head) : Prop :=
    after.Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        index.selection dimension (reader original))
  unfold AfterActualNodeReadback
  by_cases kept : ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), node = PeelNode.ofKept selection step
  · refine Or.inl ⟨kept, ?_⟩
    let selection := Classical.choose kept
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec kept)
    have nodeEq : node = PeelNode.ofKept selection step :=
      Classical.choose_spec (Classical.choose_spec kept)
    let sourceNode : PeelNode R.data R.wf := PeelNode.ofKept selection step
    have same : sourceNode = node := nodeEq.symm
    let original : Sigma (Head sourceNode) :=
      Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
    have dataRead : HEq original.1 next ∧ HEq original.2 current :=
      original_data_pair_back_heq Next Head same next current
    have facts : G sourceNode original.1 original.2 ∧
        ActualPrefixNodeCases R.data R.wf sourceNode ∧ Kept sourceNode :=
      original_proof_back (fun index => Sigma (Head index))
        (fun index pair => G index pair.1 pair.2 ∧
          ActualPrefixNodeCases R.data R.wf index ∧ Kept index)
        same ⟨next, current⟩ ⟨good, nodeCases, kept⟩
    change node = PeelNode.ofKept selection step ∧
      ∃ (next' : CoSpineOn (R.peel selection).data (R.peel selection).wf)
        (head' : CPSAt dimension R
          ⟨.cut selection next'.1 (.leaf _ _), .kept selection step next'.1 next'.2⟩),
        HEq next' next ∧ HEq head' current ∧
          HEq (CPSAt.afterActualNode R node next epsilon current originalIntegral Q reader
            good nodeCases originalSupport).1
            (head'.afterKept R selection step next' epsilon)
    refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
    simp only [CPSAt.afterActualNode, dite_eq_left kept]
    exact original_rec_apply_two_three_proofs_val_heq Next Head G Cases
      (fun index _ _ => Kept index) Value Test same _
      next current good nodeCases kept
      original.1 original.2 facts.1 facts.2.1 facts.2.2
      dataRead.1.symm dataRead.2.symm
  · by_cases selectedO : ∃ (child : MoleculeData) (deletion : ODeletion R.data child)
        (shape : (generalCutOutputData R.data R.wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
            Finset.univ Finset.univ),
        node = ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩
    · refine Or.inr (Or.inl ⟨kept, selectedO, ?_⟩)
      let child := Classical.choose selectedO
      let deletion : ODeletion R.data child :=
        Classical.choose (Classical.choose_spec selectedO)
      have shape : (generalCutOutputData R.data R.wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
            Finset.univ Finset.univ :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec selectedO))
      have nodeEq : node = ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedO))
      let sourceNode : PeelNode R.data R.wf :=
        ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩
      have same : sourceNode = node := nodeEq.symm
      let original : Sigma (Head sourceNode) :=
        Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
      have dataRead : HEq original.1 next ∧ HEq original.2 current :=
        original_data_pair_back_heq Next Head same next current
      have facts : G sourceNode original.1 original.2 ∧
          ActualPrefixNodeCases R.data R.wf sourceNode ∧
          ¬ Kept sourceNode ∧ SelectedO sourceNode :=
        original_proof_back (fun index => Sigma (Head index))
          (fun index pair => G index pair.1 pair.2 ∧
            ActualPrefixNodeCases R.data R.wf index ∧ ¬ Kept index ∧ SelectedO index)
          same ⟨next, current⟩ ⟨good, nodeCases, kept, selectedO⟩
      change node = ⟨Finset.univ.erase deletion.site.atom,
          fun free next => .normalSelect deletion shape free next⟩ ∧
        ∃ (next' : CoSpineOn (R.peel (Finset.univ.erase deletion.site.atom)).data
            (R.peel (Finset.univ.erase deletion.site.atom)).wf)
          (head' : CPSAt dimension R
            ⟨.cut (Finset.univ.erase deletion.site.atom) next'.1 (.leaf _ _),
              .normalSelect deletion shape next'.1 next'.2⟩),
          HEq next' next ∧ HEq head' current ∧
            HEq (CPSAt.afterActualNode R node next epsilon current originalIntegral Q reader
              good nodeCases originalSupport).1
              (head'.afterSelectedO R deletion shape next' epsilon)
      refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
      simp only [CPSAt.afterActualNode, dite_eq_right kept, dite_eq_left selectedO]
      exact original_rec_apply_two_four_proofs_val_heq Next Head G Cases
        (fun index _ _ => ¬ Kept index) (fun index _ _ => SelectedO index)
        Value Test same _ next current good nodeCases kept selectedO
        original.1 original.2 facts.1 facts.2.1 facts.2.2.1 facts.2.2.2
        dataRead.1.symm dataRead.2.symm
    · have selectedC : ∃ (site : R.data.incidence.Atom)
          (kind : R.data.incidence.atomKind site = .C)
          (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ),
          node = ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩ := by
        rcases nodeCases with candidate | candidate | candidate
        · exact False.elim (kept candidate)
        · exact False.elim (selectedO candidate)
        · exact candidate
      refine Or.inr (Or.inr ⟨kept, selectedO, selectedC, ?_⟩)
      let site := Classical.choose selectedC
      have kind : R.data.incidence.atomKind site = .C :=
        Classical.choose (Classical.choose_spec selectedC)
      have shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
          false).incidence.PieceIsThree Finset.univ Finset.univ :=
        Classical.choose (Classical.choose_spec (Classical.choose_spec selectedC))
      have nodeEq : node = ⟨Finset.univ.erase site,
          fun free next => .collisionSelect R.wf site kind shape free next⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedC))
      let sourceNode : PeelNode R.data R.wf :=
        ⟨Finset.univ.erase site,
          fun free next => .collisionSelect R.wf site kind shape free next⟩
      have same : sourceNode = node := nodeEq.symm
      let original : Sigma (Head sourceNode) :=
        Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
      have dataRead : HEq original.1 next ∧ HEq original.2 current :=
        original_data_pair_back_heq Next Head same next current
      have facts : G sourceNode original.1 original.2 ∧
          ActualPrefixNodeCases R.data R.wf sourceNode ∧
          ¬ Kept sourceNode ∧ ¬ SelectedO sourceNode ∧ SelectedC sourceNode :=
        original_proof_back (fun index => Sigma (Head index))
          (fun index pair => G index pair.1 pair.2 ∧
            ActualPrefixNodeCases R.data R.wf index ∧
            ¬ Kept index ∧ ¬ SelectedO index ∧ SelectedC index)
          same ⟨next, current⟩ ⟨good, nodeCases, kept, selectedO, selectedC⟩
      change node = ⟨Finset.univ.erase site,
          fun free next => .collisionSelect R.wf site kind shape free next⟩ ∧
        ∃ (next' : CoSpineOn (R.peel (Finset.univ.erase site)).data
            (R.peel (Finset.univ.erase site)).wf)
          (head' : CPSAt dimension R
            ⟨.cut (Finset.univ.erase site) next'.1 (.leaf _ _),
              .collisionSelect R.wf site kind shape next'.1 next'.2⟩),
          HEq next' next ∧ HEq head' current ∧
            HEq (CPSAt.afterActualNode R node next epsilon current originalIntegral Q reader
              good nodeCases originalSupport).1
              (head'.afterSelectedC R site kind shape next' epsilon)
      refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
      simp only [CPSAt.afterActualNode, dite_eq_right kept, dite_eq_right selectedO]
      exact original_rec_apply_two_five_proofs_val_heq Next Head G Cases
        (fun index _ _ => ¬ Kept index) (fun index _ _ => ¬ SelectedO index)
        (fun index _ _ => SelectedC index) Value Test same _
        next current good nodeCases kept selectedO selectedC
        original.1 original.2 facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2
        dataRead.1.symm dataRead.2.symm

open Boltzmann.HardSphere Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word

private theorem actual_remainder_spine_heq
    {target : MoleculeData} {R' R : FreeRemainder target}
    (same : R' = R) (S' : CoSpineOn R'.data R'.wf) :
    HEq (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) same) S')
      S' := by
  cases same
  exact HEq.rfl

private theorem actual_current_reindex_heq
    {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S S' : CoSpineOn R.data R.wf}
    (same : S = S') (current : CPSAt dimension R S) :
    HEq (current.reindexSpine same) current := by
  cases same
  exact HEq.rfl

private theorem actual_after_undo_heq
    {target : MoleculeData} {dimension : ℕ}
    {R' R : FreeRemainder target}
    (same : R' = R) (S' : CoSpineOn R'.data R'.wf)
    (after : CPSAt dimension R
      (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineOn R.data R.wf) same) S')) :
    HEq (after.undoRemainderCast same S') after := by
  cases same
  exact HEq.rfl

/-- The guarded actualPrefix successor consumes THIS original chosen head.
The whole CPS package, actual continuation and original state reader are retained. -/
theorem actual_prefix_step_readback
    {d : ℕ} (p : Proposition325Parameters)
    {source : InitialGainMolecule} {family : Family} {constants : Constants}
    {input : QualifiedSourceInput source family d p.epsilon}
    (output : Output constants input) (leaf : Leaf output.word)
    (no33B : NoThirtyThreeB output)
    (choices : Choices (wordSpine output leaf no33B).2)
    (theta : Angles (wordSpine output leaf no33B).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon)
    (n : ℕ)
    (more : n + 1 < (MixedFixedRootComposition.Blocks.refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).length) :
    let exposed := actual_build_prefix_head output leaf no33B n more
    let node := Classical.choose exposed
    let remainder := Classical.choose_spec exposed
    let sameR := Classical.choose remainder
    let facts := Classical.choose_spec remainder
    let R := actualBuildPrefixFreeRemainder output leaf no33B n
    let next : CoSpineOn (R.peel node.selection).data (R.peel node.selection).wf :=
      Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
          CoSpineOn R.data R.wf) sameR)
        (actualBuildPrefixSpine output leaf no33B (n + 1))
    let previous := actualPrefix p output leaf no33B choices theta Q originalSupport
      n (Or.inl (by omega))
    let current := previous.1
    let head := current.reindexSpine facts.2.1
    ActualPrefixNodeCases R.data R.wf node ∧
      HEq next (actualBuildPrefixSpine output leaf no33B (n + 1)) ∧
      HEq head current ∧
      (∀ dimension
        (state : Definition73AllEdgeRealAssociatedVariables dimension
          (output.word.target leaf.1).incidence),
        HEq (actualBuildPrefixState output leaf no33B (n + 1) dimension state)
          (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection dimension
            (actualBuildPrefixState output leaf no33B n dimension state))) ∧
      AfterActualNodeReadback R node next p.epsilon head
        (actualPrefix p output leaf no33B choices theta Q originalSupport
          (n + 1) (Or.inl more)).1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Classical.choose_spec (Classical.choose_spec
      (actual_build_prefix_head output leaf no33B n more))).1
  · exact actual_remainder_spine_heq
      (Classical.choose (Classical.choose_spec
        (actual_build_prefix_head output leaf no33B n more)))
      (actualBuildPrefixSpine output leaf no33B (n + 1))
  · exact actual_current_reindex_heq _ _
  · exact (Classical.choose_spec (Classical.choose_spec
      (actual_build_prefix_head output leaf no33B n more))).2.2
  · rw [actualPrefix]
    apply afterActualNodeReadback_of_heq _ _ _ _ _
    · exact (actual_after_undo_heq
        (Classical.choose (Classical.choose_spec
          (actual_build_prefix_head output leaf no33B n more)))
        (actualBuildPrefixSpine output leaf no33B (n + 1)) _).symm
    · exact generic_afterActualNode_readback _ _ _ _ _ _ _ _ _ _ _

end
end Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadback
