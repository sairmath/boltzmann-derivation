module

public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Typed readback of the extended prefix transition

The readback of `Section92ActualOriginalPrefixTransitionReadback`, on the
extended co-spine: the original `afterActualNode` choice of
`Section92ActualCanonicalPrefixJointB` and the `actualPrefixB` successor, with
the extra `{33B}` branch. The whole CPS package (choices, angles, lift) of the
successor is read back as the literal after-operator of the chosen node at the
SAME head current, for the same-current numerical fold.

Nonclaims: no estimate and no new operator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadbackB

open Classical Boltzmann.Molecule
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB

open scoped ENNReal

noncomputable section

/-- The original selected operation of the extended node, including its
exact choice certificate, continuation and WHOLE CPS package. -/
def AfterActualNodeReadbackB
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterS : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterS) : Prop :=
    (∃ kept : (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNodeB.ofKept selection step),
      let selection := Classical.choose kept
      let step : KeptStep R.data R.wf selection :=
        Classical.choose (Classical.choose_spec kept)
      node = PeelNodeB.ofKept selection step ∧
        ∃ (next' : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
          (head' : CPSAtB dimension R
            ⟨.cut selection next'.1 (.leaf _ _), .kept selection step next'.1 next'.2⟩),
          HEq next' next ∧ HEq head' current ∧
            HEq after (head'.afterKept R selection step next' epsilon)) ∨
    (∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNodeB.ofKept selection step),
      ∃ thirtyThreeB : (∃ (selection : Finset R.data.incidence.Atom)
          (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false)),
          node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩),
        let selection := Classical.choose thirtyThreeB
        let leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false) :=
          Classical.choose (Classical.choose_spec thirtyThreeB)
        node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ ∧
          ∃ (next' : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
            (head' : CPSAtB dimension R
              ⟨.cut selection next'.1 (.leaf _ _), .thirtyThreeB selection leaf next'.1 next'.2⟩),
            HEq next' next ∧ HEq head' current ∧
              HEq after (head'.afterThirtyThreeB R selection leaf next' epsilon)) ∨
    (∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNodeB.ofKept selection step),
      ∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
          (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false)),
          node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩),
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
          ∃ (next' : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
              (R.peel (Finset.univ.erase deletion.site.atom)).wf)
            (head' : CPSAtB dimension R
              ⟨.cut (Finset.univ.erase deletion.site.atom) next'.1 (.leaf _ _),
                .normalSelect deletion shape next'.1 next'.2⟩),
            HEq next' next ∧ HEq head' current ∧
              HEq after (head'.afterSelectedO R deletion shape next' epsilon)) ∨
    (∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
        (step : KeptStep R.data R.wf selection), node = PeelNodeB.ofKept selection step),
      ∃ _ : ¬ (∃ (selection : Finset R.data.incidence.Atom)
          (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
            (generalCutOutputData_wellFormed R.data R.wf selection false)),
          node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩),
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
            ∃ (next' : CoSpineBOn (R.peel (Finset.univ.erase site)).data
                (R.peel (Finset.univ.erase site)).wf)
              (head' : CPSAtB dimension R
                ⟨.cut (Finset.univ.erase site) next'.1 (.leaf _ _),
                  .collisionSelect R.wf site kind shape next'.1 next'.2⟩),
              HEq next' next ∧ HEq head' current ∧
                HEq after (head'.afterSelectedC R site kind shape next' epsilon))

/-- Changing only the OUTPUT by a whole-package HEq keeps the packet. -/
private theorem afterActualNodeReadbackB_of_heq
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterS : CoSpineBOn afterR.data afterR.wf}
    {afterR' : FreeRemainder target} {afterS' : CoSpineBOn afterR'.data afterR'.wf}
    {after : CPSAtB dimension afterR afterS} {after' : CPSAtB dimension afterR' afterS'}
    (same : HEq after after')
    (read : AfterActualNodeReadbackB R node next epsilon current after) :
    AfterActualNodeReadbackB R node next epsilon current after' := by
  unfold AfterActualNodeReadbackB at read ⊢
  rcases read with kept | thirtyThreeB | selectedO | selectedC
  · rcases kept with ⟨certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    exact Or.inl ⟨certificate, nodeEq, next', head', nextRead, headRead,
      same.symm.trans afterRead⟩
  · rcases thirtyThreeB with
      ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead, afterRead⟩
    exact Or.inr (Or.inl ⟨notKept, certificate, nodeEq, next', head', nextRead, headRead,
      same.symm.trans afterRead⟩)
  · rcases selectedO with
      ⟨notKept, notThirtyThreeB, certificate, nodeEq, next', head', nextRead, headRead,
        afterRead⟩
    exact Or.inr (Or.inr (Or.inl ⟨notKept, notThirtyThreeB, certificate, nodeEq, next', head',
      nextRead, headRead, same.symm.trans afterRead⟩))
  · rcases selectedC with
      ⟨notKept, notThirtyThreeB, notSelectedO, certificate, nodeEq, next', head', nextRead,
        headRead, afterRead⟩
    exact Or.inr (Or.inr (Or.inr ⟨notKept, notThirtyThreeB, notSelectedO, certificate, nodeEq,
      next', head', nextRead, headRead, same.symm.trans afterRead⟩))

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

private theorem original_rec_apply_two_six_proofs_val_heq
    {I : Type u} {i j : I}
    (Arg₁ : I → Type v) (Arg₂ : (index : I) → Arg₁ index → Type w)
    (P₁ P₂ P₃ P₄ P₅ P₆ : (index : I) → (a : Arg₁ index) → Arg₂ index a → Prop)
    (Value : (index : I) → (a : Arg₁ index) → Arg₂ index a → Type z)
    (Test : (index : I) → (a : Arg₁ index) → (b : Arg₂ index a) → Value index a b → Prop)
    (same : i = j)
    (f : (a : Arg₁ i) → (b : Arg₂ i a) →
      P₁ i a b → P₂ i a b → P₃ i a b → P₄ i a b → P₅ i a b → P₆ i a b →
      {value : Value i a b // Test i a b value})
    (a : Arg₁ j) (b : Arg₂ j a)
    (p₁ : P₁ j a b) (p₂ : P₂ j a b) (p₃ : P₃ j a b)
    (p₄ : P₄ j a b) (p₅ : P₅ j a b) (p₆ : P₆ j a b)
    (originalA : Arg₁ i) (originalB : Arg₂ i originalA)
    (q₁ : P₁ i originalA originalB) (q₂ : P₂ i originalA originalB)
    (q₃ : P₃ i originalA originalB) (q₄ : P₄ i originalA originalB)
    (q₅ : P₅ i originalA originalB) (q₆ : P₆ i originalA originalB)
    (firstRead : HEq a originalA) (secondRead : HEq b originalB) :
    HEq
      ((Eq.rec (motive := fun index _ =>
          (a : Arg₁ index) → (b : Arg₂ index a) →
            P₁ index a b → P₂ index a b → P₃ index a b →
              P₄ index a b → P₅ index a b → P₆ index a b →
              {value : Value index a b // Test index a b value}) f same)
        a b p₁ p₂ p₃ p₄ p₅ p₆).1
      (f originalA originalB q₁ q₂ q₃ q₄ q₅ q₆).1 := by
  cases same
  have firstEq : a = originalA := eq_of_heq firstRead
  cases firstEq
  have secondEq : b = originalB := eq_of_heq secondRead
  cases secondEq
  exact HEq.rfl


/-- Read the original branch choice by transporting its continuation and
whole current along the original node equality. -/
private theorem generic_afterActualNode_readbackB
    {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (epsilon : ℝ)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader)
    (nodeCases : ActualPrefixNodeCasesB R.data R.wf node)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, reader original ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet epsilon) :
    AfterActualNodeReadbackB R node next epsilon current
      (CPSAtB.afterActualNode R node next epsilon current originalIntegral Q reader
        good nodeCases originalSupport).1 := by
  classical
  let Next (index : PeelNodeB R.data R.wf) : Type :=
    CoSpineBOn (R.peel index.selection).data (R.peel index.selection).wf
  let Head (index : PeelNodeB R.data R.wf) (continuation : Next index) : Type :=
    CPSAtB dimension R
      ⟨.cut index.selection continuation.1 (.leaf _ _),
        index.node continuation.1 continuation.2⟩
  let G (index : PeelNodeB R.data R.wf) (continuation : Next index)
      (head : Head index continuation) : Prop :=
    head.Good epsilon originalIntegral Q reader
  let Cases (index : PeelNodeB R.data R.wf) (continuation : Next index)
      (_ : Head index continuation) : Prop := ActualPrefixNodeCasesB R.data R.wf index
  let Kept (index : PeelNodeB R.data R.wf) : Prop :=
    ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), index = PeelNodeB.ofKept selection step
  let ThirtyThreeB (index : PeelNodeB R.data R.wf) : Prop :=
    ∃ (selection : Finset R.data.incidence.Atom)
      (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      index = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩
  let SelectedO (index : PeelNodeB R.data R.wf) : Prop :=
    ∃ (child : MoleculeData) (deletion : ODeletion R.data child)
      (shape : (generalCutOutputData R.data R.wf
        (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
          Finset.univ Finset.univ),
      index = ⟨Finset.univ.erase deletion.site.atom,
        fun free next => .normalSelect deletion shape free next⟩
  let SelectedC (index : PeelNodeB R.data R.wf) : Prop :=
    ∃ (site : R.data.incidence.Atom) (kind : R.data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
        false).incidence.PieceIsThree Finset.univ Finset.univ),
      index = ⟨Finset.univ.erase site,
        fun free next => .collisionSelect R.wf site kind shape free next⟩
  let Value (index : PeelNodeB R.data R.wf) (continuation : Next index)
      (_ : Head index continuation) : Type :=
    CPSAtB dimension (R.peel index.selection) continuation
  let Test (index : PeelNodeB R.data R.wf) (continuation : Next index)
      (head : Head index continuation) (after : Value index continuation head) : Prop :=
    after.Good epsilon originalIntegral Q
      (fun original => ActualNativeKeptFreeReadback.freeReader R.data R.wf
        index.selection dimension (reader original))
  unfold AfterActualNodeReadbackB
  by_cases kept : ∃ (selection : Finset R.data.incidence.Atom)
      (step : KeptStep R.data R.wf selection), node = PeelNodeB.ofKept selection step
  · refine Or.inl ⟨kept, ?_⟩
    let selection := Classical.choose kept
    let step : KeptStep R.data R.wf selection :=
      Classical.choose (Classical.choose_spec kept)
    have nodeEq : node = PeelNodeB.ofKept selection step :=
      Classical.choose_spec (Classical.choose_spec kept)
    let sourceNode : PeelNodeB R.data R.wf := PeelNodeB.ofKept selection step
    have same : sourceNode = node := nodeEq.symm
    let original : Sigma (Head sourceNode) :=
      Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
    have dataRead : HEq original.1 next ∧ HEq original.2 current :=
      original_data_pair_back_heq Next Head same next current
    have facts : G sourceNode original.1 original.2 ∧
        ActualPrefixNodeCasesB R.data R.wf sourceNode ∧ Kept sourceNode :=
      original_proof_back (fun index => Sigma (Head index))
        (fun index pair => G index pair.1 pair.2 ∧
          ActualPrefixNodeCasesB R.data R.wf index ∧ Kept index)
        same ⟨next, current⟩ ⟨good, nodeCases, kept⟩
    change node = PeelNodeB.ofKept selection step ∧
      ∃ (next' : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
        (head' : CPSAtB dimension R
          ⟨.cut selection next'.1 (.leaf _ _), .kept selection step next'.1 next'.2⟩),
        HEq next' next ∧ HEq head' current ∧
          HEq (CPSAtB.afterActualNode R node next epsilon current originalIntegral Q reader
            good nodeCases originalSupport).1
            (head'.afterKept R selection step next' epsilon)
    refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
    simp only [CPSAtB.afterActualNode, dite_eq_left kept]
    exact original_rec_apply_two_three_proofs_val_heq Next Head G Cases
      (fun index _ _ => Kept index) Value Test same _
      next current good nodeCases kept
      original.1 original.2 facts.1 facts.2.1 facts.2.2
      dataRead.1.symm dataRead.2.symm
  · by_cases thirtyThreeB : ∃ (selection : Finset R.data.incidence.Atom)
        (leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
          (generalCutOutputData_wellFormed R.data R.wf selection false)),
        node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩
    · refine Or.inr (Or.inl ⟨kept, thirtyThreeB, ?_⟩)
      let selection := Classical.choose thirtyThreeB
      let leaf : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
          (generalCutOutputData_wellFormed R.data R.wf selection false) :=
        Classical.choose (Classical.choose_spec thirtyThreeB)
      have nodeEq : node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ :=
        Classical.choose_spec (Classical.choose_spec thirtyThreeB)
      let sourceNode : PeelNodeB R.data R.wf :=
        ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩
      have same : sourceNode = node := nodeEq.symm
      let original : Sigma (Head sourceNode) :=
        Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
      have dataRead : HEq original.1 next ∧ HEq original.2 current :=
        original_data_pair_back_heq Next Head same next current
      have facts : G sourceNode original.1 original.2 ∧
          ActualPrefixNodeCasesB R.data R.wf sourceNode ∧
          ¬ Kept sourceNode ∧ ThirtyThreeB sourceNode :=
        original_proof_back (fun index => Sigma (Head index))
          (fun index pair => G index pair.1 pair.2 ∧
            ActualPrefixNodeCasesB R.data R.wf index ∧ ¬ Kept index ∧ ThirtyThreeB index)
          same ⟨next, current⟩ ⟨good, nodeCases, kept, thirtyThreeB⟩
      change node = ⟨selection, fun free next => .thirtyThreeB selection leaf free next⟩ ∧
        ∃ (next' : CoSpineBOn (R.peel selection).data (R.peel selection).wf)
          (head' : CPSAtB dimension R
            ⟨.cut selection next'.1 (.leaf _ _), .thirtyThreeB selection leaf next'.1 next'.2⟩),
          HEq next' next ∧ HEq head' current ∧
            HEq (CPSAtB.afterActualNode R node next epsilon current originalIntegral Q reader
              good nodeCases originalSupport).1
              (head'.afterThirtyThreeB R selection leaf next' epsilon)
      refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
      simp only [CPSAtB.afterActualNode, dite_eq_right kept, dite_eq_left thirtyThreeB]
      exact original_rec_apply_two_four_proofs_val_heq Next Head G Cases
        (fun index _ _ => ¬ Kept index) (fun index _ _ => ThirtyThreeB index)
        Value Test same _ next current good nodeCases kept thirtyThreeB
        original.1 original.2 facts.1 facts.2.1 facts.2.2.1 facts.2.2.2
        dataRead.1.symm dataRead.2.symm
    · by_cases selectedO : ∃ (child : MoleculeData) (deletion : ODeletion R.data child)
          (shape : (generalCutOutputData R.data R.wf
            (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
              Finset.univ Finset.univ),
          node = ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩
      · refine Or.inr (Or.inr (Or.inl ⟨kept, thirtyThreeB, selectedO, ?_⟩))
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
        let sourceNode : PeelNodeB R.data R.wf :=
          ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩
        have same : sourceNode = node := nodeEq.symm
        let original : Sigma (Head sourceNode) :=
          Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
        have dataRead : HEq original.1 next ∧ HEq original.2 current :=
          original_data_pair_back_heq Next Head same next current
        have facts : G sourceNode original.1 original.2 ∧
            ActualPrefixNodeCasesB R.data R.wf sourceNode ∧
            ¬ Kept sourceNode ∧ ¬ ThirtyThreeB sourceNode ∧ SelectedO sourceNode :=
          original_proof_back (fun index => Sigma (Head index))
            (fun index pair => G index pair.1 pair.2 ∧
              ActualPrefixNodeCasesB R.data R.wf index ∧ ¬ Kept index ∧
              ¬ ThirtyThreeB index ∧ SelectedO index)
            same ⟨next, current⟩ ⟨good, nodeCases, kept, thirtyThreeB, selectedO⟩
        change node = ⟨Finset.univ.erase deletion.site.atom,
            fun free next => .normalSelect deletion shape free next⟩ ∧
          ∃ (next' : CoSpineBOn (R.peel (Finset.univ.erase deletion.site.atom)).data
              (R.peel (Finset.univ.erase deletion.site.atom)).wf)
            (head' : CPSAtB dimension R
              ⟨.cut (Finset.univ.erase deletion.site.atom) next'.1 (.leaf _ _),
                .normalSelect deletion shape next'.1 next'.2⟩),
            HEq next' next ∧ HEq head' current ∧
              HEq (CPSAtB.afterActualNode R node next epsilon current originalIntegral Q reader
                good nodeCases originalSupport).1
                (head'.afterSelectedO R deletion shape next' epsilon)
        refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
        simp only [CPSAtB.afterActualNode, dite_eq_right kept, dite_eq_right thirtyThreeB, dite_eq_left selectedO]
        exact original_rec_apply_two_five_proofs_val_heq Next Head G Cases
          (fun index _ _ => ¬ Kept index) (fun index _ _ => ¬ ThirtyThreeB index)
          (fun index _ _ => SelectedO index)
          Value Test same _ next current good nodeCases kept thirtyThreeB selectedO
          original.1 original.2 facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2
          dataRead.1.symm dataRead.2.symm
      · have selectedC : ∃ (site : R.data.incidence.Atom)
            (kind : R.data.incidence.atomKind site = .C)
            (shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
              false).incidence.PieceIsThree Finset.univ Finset.univ),
            node = ⟨Finset.univ.erase site,
              fun free next => .collisionSelect R.wf site kind shape free next⟩ := by
          rcases nodeCases with candidate | candidate | candidate | candidate
          · exact False.elim (kept candidate)
          · exact False.elim (thirtyThreeB candidate)
          · exact False.elim (selectedO candidate)
          · exact candidate
        refine Or.inr (Or.inr (Or.inr ⟨kept, thirtyThreeB, selectedO, selectedC, ?_⟩))
        let site := Classical.choose selectedC
        have kind : R.data.incidence.atomKind site = .C :=
          Classical.choose (Classical.choose_spec selectedC)
        have shape : (generalCutOutputData R.data R.wf (Finset.univ.erase site)
            false).incidence.PieceIsThree Finset.univ Finset.univ :=
          Classical.choose (Classical.choose_spec (Classical.choose_spec selectedC))
        have nodeEq : node = ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩ :=
          Classical.choose_spec (Classical.choose_spec (Classical.choose_spec selectedC))
        let sourceNode : PeelNodeB R.data R.wf :=
          ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩
        have same : sourceNode = node := nodeEq.symm
        let original : Sigma (Head sourceNode) :=
          Eq.mp (congrArg (fun index => Sigma (Head index)) same.symm) ⟨next, current⟩
        have dataRead : HEq original.1 next ∧ HEq original.2 current :=
          original_data_pair_back_heq Next Head same next current
        have facts : G sourceNode original.1 original.2 ∧
            ActualPrefixNodeCasesB R.data R.wf sourceNode ∧
            ¬ Kept sourceNode ∧ ¬ ThirtyThreeB sourceNode ∧ ¬ SelectedO sourceNode ∧
              SelectedC sourceNode :=
          original_proof_back (fun index => Sigma (Head index))
            (fun index pair => G index pair.1 pair.2 ∧
              ActualPrefixNodeCasesB R.data R.wf index ∧
              ¬ Kept index ∧ ¬ ThirtyThreeB index ∧ ¬ SelectedO index ∧ SelectedC index)
            same ⟨next, current⟩ ⟨good, nodeCases, kept, thirtyThreeB, selectedO, selectedC⟩
        change node = ⟨Finset.univ.erase site,
            fun free next => .collisionSelect R.wf site kind shape free next⟩ ∧
          ∃ (next' : CoSpineBOn (R.peel (Finset.univ.erase site)).data
              (R.peel (Finset.univ.erase site)).wf)
            (head' : CPSAtB dimension R
              ⟨.cut (Finset.univ.erase site) next'.1 (.leaf _ _),
                .collisionSelect R.wf site kind shape next'.1 next'.2⟩),
            HEq next' next ∧ HEq head' current ∧
              HEq (CPSAtB.afterActualNode R node next epsilon current originalIntegral Q reader
                good nodeCases originalSupport).1
                (head'.afterSelectedC R site kind shape next' epsilon)
        refine ⟨nodeEq, original.1, original.2, dataRead.1, dataRead.2, ?_⟩
        simp only [CPSAtB.afterActualNode, dite_eq_right kept, dite_eq_right thirtyThreeB, dite_eq_right selectedO]
        exact original_rec_apply_two_six_proofs_val_heq Next Head G Cases
          (fun index _ _ => ¬ Kept index) (fun index _ _ => ¬ ThirtyThreeB index)
          (fun index _ _ => ¬ SelectedO index) (fun index _ _ => SelectedC index) Value Test
          same _ next current good nodeCases kept thirtyThreeB selectedO selectedC
          original.1 original.2 facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2.1
          facts.2.2.2.2.2 dataRead.1.symm dataRead.2.symm

open Boltzmann.HardSphere Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word

private theorem actual_remainder_spine_heqB
    {target : MoleculeData} {R' R : FreeRemainder target}
    (same : R' = R) (S' : CoSpineBOn R'.data R'.wf) :
    HEq (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) same) S')
      S' := by
  cases same
  exact HEq.rfl

private theorem actual_current_reindex_heqB
    {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S S' : CoSpineBOn R.data R.wf}
    (same : S = S') (current : CPSAtB dimension R S) :
    HEq (current.reindexSpine same) current := by
  cases same
  exact HEq.rfl

private theorem actual_after_undo_heqB
    {target : MoleculeData} {dimension : ℕ}
    {R' R : FreeRemainder target}
    (same : R' = R) (S' : CoSpineBOn R'.data R'.wf)
    (after : CPSAtB dimension R
      (Eq.mp (congrArg (fun R : FreeRemainder target => CoSpineBOn R.data R.wf) same) S')) :
    HEq (after.undoRemainderCast same S') after := by
  cases same
  exact HEq.rfl

/-- **The guarded `actualPrefixB` successor consumes THIS original chosen
head.** The whole CPS package, actual continuation and original state reader
are retained. -/
theorem actual_prefix_step_readbackB
    {d : ℕ} (p : Proposition325Parameters)
    {source : InitialGainMolecule} {family : Family} {constants : Constants}
    {input : QualifiedSourceInput source family d p.epsilon}
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (Q : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞)
    (originalSupport : ∀ original, Q original ≠ 0 → ∀ atom, original ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed atom).definition73RegularContactStateSet
        p.epsilon)
    (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    let exposed := actual_build_prefix_headB output leaf select noTwo n more
    let node := Classical.choose exposed
    let remainder := Classical.choose_spec exposed
    let sameR := Classical.choose remainder
    let facts := Classical.choose_spec remainder
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
      Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
          CoSpineBOn R.data R.wf) sameR)
        (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
    let previous := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
      n (Or.inl (by omega))
    let current := previous.1
    let head := current.reindexSpine facts.2.1
    ActualPrefixNodeCasesB R.data R.wf node ∧
      HEq next (actualBuildPrefixSpineB output leaf select noTwo (n + 1)) ∧
      HEq head current ∧
      (∀ dimension
        (state : Definition73AllEdgeRealAssociatedVariables dimension
          (output.word.target leaf.1).incidence),
        HEq (actualBuildPrefixStateB output leaf select noTwo (n + 1) dimension state)
          (ActualNativeKeptFreeReadback.freeReader R.data R.wf node.selection dimension
            (actualBuildPrefixStateB output leaf select noTwo n dimension state))) ∧
      AfterActualNodeReadbackB R node next p.epsilon head
        (actualPrefixB p output leaf select noTwo choices theta Q originalSupport
          (n + 1) (Or.inl more)).1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Classical.choose_spec (Classical.choose_spec
      (actual_build_prefix_headB output leaf select noTwo n more))).1
  · exact actual_remainder_spine_heqB
      (Classical.choose (Classical.choose_spec
        (actual_build_prefix_headB output leaf select noTwo n more)))
      (actualBuildPrefixSpineB output leaf select noTwo (n + 1))
  · exact actual_current_reindex_heqB _ _
  · exact (Classical.choose_spec (Classical.choose_spec
      (actual_build_prefix_headB output leaf select noTwo n more))).2.2
  · rw [actualPrefixB]
    apply afterActualNodeReadbackB_of_heq _ _ _ _ _
    · exact (actual_after_undo_heqB
        (Classical.choose (Classical.choose_spec
          (actual_build_prefix_headB output leaf select noTwo n more)))
        (actualBuildPrefixSpineB output leaf select noTwo (n + 1)) _).symm
    · exact generic_afterActualNode_readbackB _ _ _ _ _ _ _ _ _ _ _

end
end Boltzmann.Estimates.Section92ActualOriginalPrefixTransitionReadbackB
