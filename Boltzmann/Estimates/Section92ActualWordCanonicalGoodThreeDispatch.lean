module

public import Boltzmann.Estimates.Section92ActualWordCanonicalGoodThree

/-!
# The original unselected C-three at the SAME word-spine head

The legal word's last original Three is refined to one literal block with
its original source index. Reversal makes it the first block of the actual
plan. The initial full molecule excludes a lone Three base block, so the
existing build really peels it. Its chosen atom is the original site, its
selection is the same erase-site, and its kept node is the existing
canonical C kernel. No independently chosen tree or native kernel is used.
This only identifies the root head; remaining heads and whole rates are
separate necessary producers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordCanonicalGoodThreeDispatch

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open MoleculeData.GeneralCutComponents

noncomputable section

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

private theorem last_three_reverse {M : RawIncidence} (select : ℕ → Bool)
    (mol : M.CutMolecule) (i : ℕ) (X : M.CutComponent) (site : M.Atom)
    (lookup : mol[i]? = some X) (last : i + 1 = mol.length)
    (atoms : X.atoms = {site}) (three : X.IsThree) (unselected : select i = false) :
    (refinePlan select mol).reverse =
      (⟨{site}, .three, false, i⟩ : Block M) ::
        (refinePlanFrom select 0 (mol.take i)).reverse := by
  have split : mol = mol.take i ++ [X] := by
    have split := split_at lookup
    simpa only [last, List.drop_length] using split
  have takeLength : (mol.take i).length = i := by
    rw [List.length_take, Nat.min_eq_left]
    exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp lookup).1
  have component : refineComponent (select i) i X =
      [⟨{site}, .three, false, i⟩] := by
    unfold refineComponent
    rw [ite_eq_right (not_two_of_three three), ite_eq_left three, atoms, unselected]
  unfold refinePlan
  conv_lhs => rw [split]
  rw [refinePlanFrom_append, List.reverse_append]
  simp only [Nat.zero_add, takeLength, refinePlanFrom, component, List.append_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

private theorem threeCNode_transport (target : MoleculeData) (wf : target.WellFormed)
    (full : target.IsFull) (site : target.incidence.Atom)
    (kind : target.incidence.atomKind site = .C) (s : target.incidence.Atom)
    (kindS : target.incidence.atomKind s = .C)
    (shapeS : (generalCutOutputData target wf (Finset.univ.erase s) false).incidence.PieceIsThree
       Finset.univ Finset.univ) (same : s = site) :
    ∃ shape : (generalCutOutputData target wf (Finset.univ.erase site) false).incidence.PieceIsThree
       Finset.univ Finset.univ,
      threeCNode target wf full s kindS shapeS false =
        threeCNode target wf full site kind shape false := by
  subst s
  exact ⟨shapeS, rfl⟩

private theorem root_three_peel (target : MoleculeData) (wf : target.WellFormed)
    (full : target.IsFull) (site : target.incidence.Atom)
    (kind : target.incidence.atomKind site = .C) (i : ℕ)
    (rest : Finset target.incidence.Atom)
    (valid : (⟨{site}, .three, false, i⟩ : Block target.incidence).Valid
      (Finset.univ \ rest))
    (disjoint : Disjoint ({site} : Finset target.incidence.Atom) rest)
    (image : ∀ y, y ∈ {site} ∪ rest ↔
      y ∈ Set.range (FreeRemainder.root target wf full).atom) :
    ∃ shape : (generalCutOutputData target wf (Finset.univ.erase site) false).incidence.PieceIsThree
         Finset.univ Finset.univ,
      peelNode wf (FreeRemainder.root target wf full) ⟨{site}, .three, false, i⟩ rest
        valid disjoint image = threeCNode target wf full site kind shape false := by
  change ThreeValid (⟨{site}, .three, false, i⟩ : Block target.incidence) rest at valid
  have chosen : Classical.choose valid = site := by
    have singleton := (Classical.choose_spec valid).1
    exact Finset.singleton_injective singleton.symm
  have picked : blockAtom (FreeRemainder.root target wf full)
      (Classical.choose_spec valid).1 image = site := by
    have read := blockAtom_spec (FreeRemainder.root target wf full)
      (Classical.choose_spec valid).1 image
    exact read.trans chosen
  let s : target.incidence.Atom :=
    blockAtom (FreeRemainder.root target wf full) (Classical.choose_spec valid).1 image
  have kindS : target.incidence.atomKind s = .C :=
    (congrArg target.incidence.atomKind (show s = site from picked)).trans kind
  have kindR : (FreeRemainder.root target wf full).data.incidence.atomKind
      (blockAtom (FreeRemainder.root target wf full) (Classical.choose_spec valid).1 image) = .C := kindS
  have factor : ∃ shapeS : (generalCutOutputData target wf (Finset.univ.erase s) false).incidence.PieceIsThree
       Finset.univ Finset.univ,
      threeNode (FreeRemainder.root target wf full) ⟨{site}, .three, false, i⟩ rest
        valid disjoint image = threeCNode target wf full s kindS shapeS false := by
    unfold threeNode
    dsimp only
    rw [dite_eq_left kindR]
    exact ⟨_, rfl⟩
  obtain ⟨shapeS, factor⟩ := factor
  obtain ⟨shape, transport⟩ := threeCNode_transport target wf full site kind s kindS shapeS picked
  exact ⟨shape, factor.trans transport⟩

private theorem normalC_peel_continuation (target : MoleculeData) (wf : target.WellFormed)
    (full : target.IsFull) (site : target.incidence.Atom)
    (kind : target.incidence.atomKind site = .C)
    (shape : (generalCutOutputData target wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ) (node : PeelNode target wf)
    (nodeEq : node = threeCNode target wf full site kind shape false)
    (tail : CoSpineOn (generalCutOutputData target wf node.selection true)
      (generalCutOutputData_wellFormed target wf node.selection true)) :
    ∃ (free : ActualProfileCutTree.CutTree
        (generalCutOutputData target wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed target wf (Finset.univ.erase site) true))
      (next : CoSpine free),
      (⟨ActualProfileCutTree.CutTree.cut node.selection tail.1 (.leaf _ _),
        node.node tail.1 tail.2⟩ : CoSpineOn target wf) =
      ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase site) free (.leaf _ _),
        CoSpine.kept (Finset.univ.erase site) (.normalC site kind shape
          (Classical.choice (exists_collisionGeometry target wf site full kind shape))) free next⟩ := by
  subst node
  exact ⟨tail.1, tail.2, rfl⟩

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The actual reversed build invokes the canonical kept C head on the
SAME erase-site. The continuation is the literal free subtree of that build. -/
theorem actual_last_unselected_c_three_word_head (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (last : i + 1 = (outputMolecule output.word leaf).length)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    let target := output.word.target leaf.1
    let wf := (output.word.trace leaf.1).target_wellFormed
    ∃ (shape : (generalCutOutputData target wf (Finset.univ.erase site) false).incidence.PieceIsThree
         Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry target site)
      (free : ActualProfileCutTree.CutTree (generalCutOutputData target wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed target wf (Finset.univ.erase site) true))
      (next : CoSpine free),
      wordSpine output leaf no33B =
        ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase site) free (.leaf _ _),
          CoSpine.kept (Finset.univ.erase site) (.normalC site kind shape geometry) free next⟩ := by
  let target := output.word.target leaf.1
  let wf := (output.word.trace leaf.1).target_wellFormed
  let full := targetFull output leaf
  let B : Block target.incidence := ⟨{site}, .three, false, i⟩
  let earlier := (refinePlanFrom (normalThreeSelect output leaf) 0
    ((outputMolecule output.word leaf).take i)).reverse
  have plan : (refinePlan (normalThreeSelect output leaf)
      (outputMolecule output.word leaf)).reverse = B :: earlier :=
    last_three_reverse _ _ i X site lookup last atoms three unselected
  have chronology := chronoValid_refinePlan_run wf.linePathWellFormed wf.parentAcyclic
    (target.incidence.isRegular_of_isFull full) (normalThreeSelect output leaf)
    leaf.2 Set.univ (output.legal leaf) (output_shapes output leaf (no33B leaf))
  have valid := revValid_reverse_of_chronoValid ∅ _ chronology.1
  have image := image_root wf full chronology.2
  change RevValid ∅ (refinePlan (normalThreeSelect output leaf)
    (outputMolecule output.word leaf)).reverse at valid
  change (∀ x, x ∈ atomsOf (refinePlan (normalThreeSelect output leaf)
    (outputMolecule output.word leaf)).reverse ↔
      x ∈ Set.range (FreeRemainder.root target wf full).atom) at image
  change ∃ shape geometry free next,
    build wf (FreeRemainder.root target wf full)
      (refinePlan (normalThreeSelect output leaf) (outputMolecule output.word leaf)).reverse
      valid image = _
  revert valid image
  generalize revEq : (refinePlan (normalThreeSelect output leaf)
    (outputMolecule output.word leaf)).reverse = rev
  intro valid image
  have reverseEq : rev = B :: earlier := revEq.symm.trans plan
  clear revEq
  subst rev
  revert valid image
  cases earlier with
  | nil =>
      intro valid image
      have head := valid.1
      change ∃ x : target.incidence.Atom, ({site} : Finset target.incidence.Atom) = {x} ∧ target.incidence.degreeIn (Finset.univ \ (∅ ∪ ∅)) x = 3 at head
      obtain ⟨x, _, degree⟩ := head
      rw [Finset.empty_union, Finset.sdiff_empty,
        degreeIn_univ_of_isFull wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full] at degree
      norm_num at degree
  | cons B' rest =>
      intro valid image
      rw [build_cons_cons]
      obtain ⟨shape, nodeEq⟩ := root_three_peel target wf full site kind i
        (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1 (image_head image)
      let node : PeelNode target wf := peelNode wf (FreeRemainder.root target wf full) B
        (∅ ∪ atomsOf (B' :: rest)) valid.1 valid.2.1 (image_head image)
      let tail : CoSpineOn (generalCutOutputData target wf node.selection true)
          (generalCutOutputData_wellFormed target wf node.selection true) :=
        build wf ((FreeRemainder.root target wf full).peel node.selection) (B' :: rest)
          valid.2.2 (image_next wf (FreeRemainder.root target wf full) B (B' :: rest)
            valid.1 valid.2.1 image)
      exact ⟨shape, Classical.choice (exists_collisionGeometry target wf site full kind shape),
        normalC_peel_continuation target wf full site kind shape node nodeEq tail⟩


/-- The original corrected-good witness and literal fixed slot zero are
read at that ACTUAL kept node. Phase/clock readback keeps the entire
original source, so the later own-fiber consumer retains correlations. -/
theorem actual_last_unselected_c_three_word_head_reader (output : Output constants input)
    (leaf : Leaf output.word) (no33B : NoThirtyThreeB output) (i : ℕ)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (site : (output.word.target leaf.1).incidence.Atom)
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (last : i + 1 = (outputMolecule output.word leaf).length)
    (atoms : X.atoms = {site}) (three : X.IsThree)
    (kind : (output.word.target leaf.1).incidence.atomKind site = .C)
    (unselected : normalThreeSelect output leaf i = false) :
    InitialGainGoodness.Component.IsGoodThree (inheritedGain output.word leaf)
      (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take i) X ∧
    let target := output.word.target leaf.1
    let wf := (output.word.trace leaf.1).target_wellFormed
    let fixed := generalCutOutputData target wf (Finset.univ.erase site) false
    ∃ (shape : fixed.incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry target site)
      (free : ActualProfileCutTree.CutTree (generalCutOutputData target wf (Finset.univ.erase site) true)
        (generalCutOutputData_wellFormed target wf (Finset.univ.erase site) true))
      (next : CoSpine free) (port : fixed.incidence.Port),
      wordSpine output leaf no33B =
        ⟨ActualProfileCutTree.CutTree.cut (Finset.univ.erase site) free (.leaf _ _),
          CoSpine.kept (Finset.univ.erase site) (.normalC site kind shape geometry) free next⟩ ∧
      X.IsFixedPort (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false port).val ∧
      (∀ e1, X.IsFixedPort e1 →
        e1 = (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false port).val) ∧
      (∀ atom : fixed.incidence.Atom,
        let p := ActualNormalCNativeState.nativePresentations target wf site
          (targetFull output leaf) kind shape (ActualNativeFreeSpine.canonicalFamily wf) atom
        (if fixed.incidence.portSide port = .bottom then p.bottomPortAtSlot 0
          else p.topPortAtSlot 0) = port) ∧
      ∀ (dimension : ℕ)
        (state : Definition73AllEdgeRealAssociatedVariables dimension target.incidence)
        (presentations : target.incidence.Definition73AtomBranchPresentationFamily),
        (∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) →
        (∀ q : fixed.incidence.Port,
          (ActualNormalCFixedReadback.actualFixedReader target wf site state).1
              (fixed.incidence.portEdge q) =
            state.1 (target.incidence.portEdge
              (generalCutOutputPortEquiv target wf (Finset.univ.erase site) false q).val)) ∧
        (∀ atom : fixed.incidence.Atom,
          (ActualNormalCFixedReadback.actualFixedReader target wf site state).2 atom = state.2 site) := by
  obtain ⟨good, _shape, _ports⟩ :=
    Section92ActualWordCanonicalGoodThree.actual_last_unselected_c_three_ports
      output leaf i X site lookup last atoms three kind unselected
  obtain ⟨shape, geometry, free, next, head⟩ := actual_last_unselected_c_three_word_head
    output leaf no33B i X site lookup last atoms three kind unselected
  obtain ⟨_shape, port, original, unique, slotZero, reader⟩ :=
    Section92ActualWordCanonicalGoodThree.actual_last_unselected_c_three_canonical_reader
      output leaf i X site lookup last atoms three kind unselected
  exact ⟨good, shape, geometry, free, next, port, head, original, unique, slotZero, reader⟩

end

end Boltzmann.Estimates.Section92ActualWordCanonicalGoodThreeDispatch
