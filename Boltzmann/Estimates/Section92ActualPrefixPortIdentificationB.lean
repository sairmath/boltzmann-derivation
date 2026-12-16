module

public import Boltzmann.Estimates.Section92ActualGoodThreeTransfersB
public import Boltzmann.Estimates.Section92ActualIsolatedEventTransfersB

/-!
# Definition 9.4 ports of a block against the ports of its peel node

Locked arXiv:2408.07818v3: Definition 8.3 with Remark 8.6 (printed
pp. 68–69), Definition 8.11 (p. 70), Definition 8.12 (pp. 71–72),
Definition 9.4 (p. 76, pp. 83–84) and the fold (9.74)–(9.80) (pp. 88–89).

The node at index `n` of the actual extended prefix peels the block `B` of
the reversed refined plan off the prefix remainder `R` as the FIXED output of
the actual general cut (`Section92ActualPrefixBlockReaderB`). Definition 9.4
reads the run component `X` of `B` on target ports, through `X.portForm`
(the broken segments of `X` are the segments meeting an atom of a component
listed before `X`, `dead_iff_earlierB`). This module identifies the two
readings at the ports of a singleton block.

* `plan_reverse_drop_subset_earlierB`: the atoms still free after the node
  (the blocks after `B` in the reversed plan) are atoms of components listed
  before `X`, unless `B` is the second (`{2}`) block of a `{33A}` component.
* `remainder_segmentIntact_iffB`: at the site of a singleton block, the
  segment of a remainder port is intact in the state `{site}` exactly when the
  segment of its target port is not broken in `X`.
* `not_affected_of_segmentIntact`: an intact segment is untouched by the cut
  of the site (`OriginalPortAffected`), for every port of that segment; and
  `edgeForm_ne_fixed_of_not_affected`: the fixed output carries no fixed end
  at an untouched port (on a full molecule). Hence a port of the site whose
  target port lies on an unbroken segment of `X` is never the fixed slot of
  the node's chart, nor serial with it.
* Port anatomy of a component on a full molecule: a fixed port lies on a
  broken segment (`dead_of_portForm_fixed`); degree and fixed ports add up to
  four (`card_fixedPortsAt_add_degree`); a broken port at an atom with one
  fixed port lies on that fixed port's maximal segment
  (`sameMaximalOvSegment_of_dead`); two distinct ports of an atom on one
  maximal segment are serial (`serialPortsAt_of_sameMaximalOvSegment`).
* `block_three_free_port_intactB`: at the node of a `{3}` block `{a}` with
  fixed end `e₁`, a remainder port reading a free end `e` of `a` (not serial
  with `e₁` at an O atom) is intact in the state of its atom; and
  `three_external_slots_derivedB`: such a port at the node's kept site is not
  the fixed slot of the node's C chart, and at an O node neither the fixed
  slot nor serial with it (the chart premise of the external branch of
  Definition 9.4(3a), stated with its block premise unfolded).

Nonclaims: no estimate, no measure statement; no claim about blocks that are
not singletons, and no claim about the second block of a `{33A}` component.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualPrefixPortIdentificationB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OvSegment.AffectedSegmentPorts RawIncidence.OvSegment.GeneralCutRaw
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers ActualProfileCutTree
open Section92ActualWordBuildPrefixB Section92ActualEventTransfersB
open Section92ActualPrefixBlockReaderB

noncomputable section

/-! ## The anatomy of a component's ports on a full molecule -/

section Anatomy

variable {M : RawIncidence}

/-- On a full molecule a fixed port of a component lies on a broken segment:
an unbroken segment carries a bond, a free end, or the original (never fixed)
end. -/
theorem dead_of_portForm_fixed (full : M.IsFull) {X : M.CutComponent} {p : M.Port}
    (fixed : X.portForm p = .nonemptyEnd .fixed) : X.dead (M.portEdge p) := by
  by_contra notDead
  by_cases continues : X.Continues p
  · rw [X.portForm_of_continues notDead continues] at fixed
    cases fixed
  · rw [X.portForm_of_outer notDead continues] at fixed
    unfold outerForm at fixed
    cases form : M.edgeForm (M.portEdge p) with
    | bond =>
        rw [form] at fixed
        cases fixed
    | nonemptyEnd status =>
        rw [form] at fixed
        have member : M.portEdge p ∈ M.fixedEndEdges := by
          rw [M.mem_fixedEndEdges]
          rw [form]
          exact fixed
        have empty : M.fixedEndEdges = ∅ := full
        rw [empty] at member
        exact Finset.notMem_empty _ member
    | emptyEnd =>
        rw [form] at fixed
        cases fixed

/-- Degree and fixed ports of a component's atom add up to four. -/
theorem card_fixedPortsAt_add_degree (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (X : M.CutComponent) (a : M.Atom) :
    (X.fixedPortsAt a).card + X.degree a = 4 := by
  classical
  have split : (X.fixedPortsAt a).card + (X.nonFixedPortsAt a).card = (M.portsAtAtom a).card := by
    unfold fixedPortsAt nonFixedPortsAt
    exact Finset.card_filter_add_card_filter_not (s := M.portsAtAtom a)
      (fun p => X.portForm p = .nonemptyEnd .fixed)
  have four := M.card_portsAtAtom_eq_four top bottom a
  unfold CutComponent.degree
  omega

theorem mem_fixedPortsAt_iff (X : M.CutComponent) (a : M.Atom) (p : M.Port) :
    p ∈ X.fixedPortsAt a ↔ M.portAtom p = a ∧ X.portForm p = .nonemptyEnd .fixed := by
  classical
  unfold fixedPortsAt
  rw [Finset.mem_filter, M.mem_portsAtAtom]

/-- Two distinct ports of one atom on one maximal ov-segment are serial. -/
theorem serialPortsAt_of_sameMaximalOvSegment (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {p q : M.Port} (atom : M.portAtom p = M.portAtom q)
    (different : p ≠ q) (same : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q)) :
    M.SerialPortsAt p q := by
  have line := M.lineOfEdge_eq_of_sameMaximalOvSegment same
  refine ⟨atom, fun side => different ?_, line⟩
  exact M.port_eq_of_same_atom_side_line hpath hacyclic atom side line

/-- **A broken port shares the maximal segment of the only fixed port of its
atom.** At a C atom a broken port is fixed; at an O atom a broken bottom port
is fixed and a broken top port is serial with a broken (hence fixed) bottom
port. -/
theorem sameMaximalOvSegment_of_dead (hpath : M.LinePathWellFormed)
    (X : M.CutComponent) {a : M.Atom}
    (one : (X.fixedPortsAt a).card = 1) {f r : M.Port}
    (fixed : X.portForm f = .nonemptyEnd .fixed) (fAt : M.portAtom f = a)
    (rAt : M.portAtom r = a) (dead : X.dead (M.portEdge r)) :
    M.SameMaximalOvSegment (M.portEdge r) (M.portEdge f) := by
  classical
  have unique : ∀ g, M.portAtom g = a → X.portForm g = .nonemptyEnd .fixed → g = f := by
    intro g gAt gFixed
    obtain ⟨single, singleEq⟩ := Finset.card_eq_one.mp one
    have gMem : g ∈ X.fixedPortsAt a := (mem_fixedPortsAt_iff X a g).mpr ⟨gAt, gFixed⟩
    have fMem : f ∈ X.fixedPortsAt a := (mem_fixedPortsAt_iff X a f).mpr ⟨fAt, fixed⟩
    rw [singleEq, Finset.mem_singleton] at gMem fMem
    rw [gMem, fMem]
  have rForm : X.portForm r = brokenForm M r := X.portForm_of_dead dead
  cases kind : M.atomKind a with
  | C =>
      have rFixed : X.portForm r = .nonemptyEnd .fixed := by
        rw [rForm]
        unfold brokenForm
        rw [rAt, kind]
        rfl
      rw [unique r rAt rFixed]
      exact M.sameMaximalOvSegment_refl _
  | O =>
      cases side : M.portSide r with
      | bottom =>
          have rFixed : X.portForm r = .nonemptyEnd .fixed := by
            rw [rForm]
            unfold brokenForm
            rw [rAt, kind, ite_eq_right (fun h => AtomKind.noConfusion h), side]
            rfl
          rw [unique r rAt rFixed]
          exact M.sameMaximalOvSegment_refl _
      | top =>
          obtain ⟨b, serial⟩ := M.exists_serialPartner hpath r
          have bAt : M.portAtom b = a := serial.1.symm.trans rAt
          have bSide : M.portSide b = .bottom := by
            cases bs : M.portSide b with
            | bottom => rfl
            | top => exact absurd (side.trans bs.symm) serial.2.1
          have same : M.SameMaximalOvSegment (M.portEdge r) (M.portEdge b) :=
            M.sameMaximalOvSegment_of_serialPortsAt (by rw [rAt]; exact kind) serial
          have bDead : X.dead (M.portEdge b) := X.dead_congr same dead
          have bFixed : X.portForm b = .nonemptyEnd .fixed := by
            rw [X.portForm_of_dead bDead]
            unfold brokenForm
            rw [bAt, kind, ite_eq_right (fun h => AtomKind.noConfusion h), bSide]
            rfl
          rw [← unique b bAt bFixed]
          exact same

/-- **A free port off the fixed lane is on an unbroken segment.** At an atom
of a component with exactly one fixed port `f`, a port `e` carrying a free
end that is not serial with `f` at an O atom lies on an unbroken segment. -/
theorem not_dead_of_free (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (X : M.CutComponent) {a : M.Atom} (one : (X.fixedPortsAt a).card = 1) {f e : M.Port}
    (fixed : X.portForm f = .nonemptyEnd .fixed) (fAt : M.portAtom f = a)
    (eAt : M.portAtom e = a) (free : X.portForm e = .nonemptyEnd .free)
    (nonserial : M.atomKind a = .O → ¬ M.SerialPortsAt e f) :
    ¬ X.dead (M.portEdge e) := by
  intro dead
  have same := sameMaximalOvSegment_of_dead hpath X one fixed fAt eAt dead
  by_cases equal : e = f
  · rw [equal, fixed] at free
    cases free
  · have serial := serialPortsAt_of_sameMaximalOvSegment hpath hacyclic (eAt.trans fAt.symm)
      equal same
    cases kind : M.atomKind a with
    | O => exact nonserial kind serial
    | C =>
        rw [X.portForm_of_dead dead] at free
        unfold brokenForm at free
        rw [eAt, kind] at free
        cases free

/-- A bond of a component is on an unbroken segment. -/
theorem not_dead_of_bond {X : M.CutComponent} {p : M.Port} (bond : X.portForm p = .bond) :
    ¬ X.dead (M.portEdge p) := by
  intro dead
  rw [X.portForm_of_dead dead] at bond
  unfold brokenForm at bond
  split_ifs at bond

end Anatomy

/-! ## Untouched ports of an actual cut -/

section Untouched

variable {M : RawIncidence}

/-- The first edge of the canonical representative of a port's maximal class
is on the port's maximal segment. -/
theorem sameMaximalOvSegment_canonical_firstEdge (hpath : M.LinePathWellFormed) (P : M.Port) :
    M.SameMaximalOvSegment
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge P))).firstEdge
      (M.portEdge P) := by
  have edgeMember : M.portEdge P ∈
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge P))).edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge P)
  exact (canonicalOriginalSegment hpath
    (M.maximalOvSegmentOf (M.portEdge P))).sameMaximalOvSegment_firstEdge_of_mem edgeMember

/-- **An intact segment is untouched by the cut of its site.** If the
maximal segment of `P` contains no atom other than `site`, then no port `Q`
of that segment is affected by the cut selecting every atom but `site`. -/
theorem not_affected_of_segmentIntact (hpath : M.LinePathWellFormed) {site : M.Atom}
    {P : M.Port} (intact : M.SegmentIntact {site} (M.portEdge P)) {Q : M.Port}
    (same : M.SameMaximalOvSegment (M.portEdge P) (M.portEdge Q)) :
    ¬ OriginalPortAffected hpath (Finset.univ.erase site) Q := by
  rintro ⟨-, ⟨atom, member, selected⟩, -⟩
  have first := sameMaximalOvSegment_canonical_firstEdge hpath Q
  rw [M.segmentAtoms_congr (first.trans (M.sameMaximalOvSegment_symm same))] at member
  have atSite := Finset.mem_singleton.mp (intact member)
  exact (Finset.mem_erase.mp selected).1 atSite

-- copy of the private `inversePort_edge` in ComponentRestrictionBranchPresentation
private theorem inversePort_edge {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization source target components)
    (port : target.incidence.Port) :
    source.incidence.portEdge (restriction.portEquiv.symm port).1 =
      (restriction.edgeEquiv.symm (target.incidence.portEdge port)).1 := by
  have same : (restriction.portEquiv.symm port).edge =
      restriction.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply restriction.edgeEquiv.injective
    rw [← restriction.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val same

/-- **The actual output carries no fixed end at an untouched port** of a full
molecule: an untouched port keeps its original edge, which is not a fixed
end. -/
theorem edgeForm_ne_fixed_of_not_affected (data : MoleculeData) (wf : data.WellFormed)
    (full : data.IsFull) (selection : Finset data.incidence.Atom) (side : Bool)
    (q : (generalCutOutputData data wf selection side).incidence.Port)
    (untouched : ¬ OriginalPortAffected wf.linePathWellFormed selection
      (generalCutOutputPortEquiv data wf selection side q).val) :
    (generalCutOutputData data wf selection side).incidence.edgeForm
      ((generalCutOutputData data wf selection side).incidence.portEdge q) ≠
        .nonemptyEnd .fixed := by
  intro fixed
  let realization := generalCutOutputRealization data wf selection side
  have edgeRead := inversePort_edge realization q
  have form := generalCutOutputEdgeEquiv_edgeForm data wf selection side
    ((generalCutOutputData data wf selection side).incidence.portEdge q)
  rw [generalCutOutputEdgeEquiv_val, ← edgeRead] at form
  change (generalCutData data wf selection).incidence.edgeForm
    ((generalCutData data wf selection).incidence.portEdge
      (generalCutOutputPortEquiv data wf selection side q).val) = _ at form
  have portEq := generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic
    selection _ untouched
  change (generalCutData data wf selection).incidence.portEdge _ = _ at portEq
  rw [portEq] at form
  have named := generalCutRaw_edgeForm_named wf.linePathWellFormed wf.parentAcyclic selection
    (Sum.inl ⟨data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side q).val,
      untouched⟩)
  change (generalCutData data wf selection).incidence.edgeForm _ = _ at named
  rw [named, fixed] at form
  have member : data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side q).val ∈
      data.incidence.fixedEndEdges := by
    rw [RawIncidence.mem_fixedEndEdges]
    exact form
  have empty : data.incidence.fixedEndEdges = ∅ := full
  rw [empty] at member
  exact Finset.notMem_empty _ member

end Untouched

/-! ## The plan blocks after a block -/

section Plan

variable {M : RawIncidence}

private theorem atomsOfB_subset_of_forall {S : Finset M.Atom} :
    ∀ L : List (BlockB M), (∀ B ∈ L, B.atoms ⊆ S) → atomsOfB L ⊆ S
  | [], _ => by simp [atomsOfB]
  | B :: L, h => by
      simp only [atomsOfB]
      exact Finset.union_subset (h B List.mem_cons_self)
        (atomsOfB_subset_of_forall L (fun B' hB' => h B' (List.mem_cons_of_mem _ hB')))

theorem subset_atomsUnion_of_mem {X : M.CutComponent} :
    ∀ {mol : M.CutMolecule}, X ∈ mol → X.atoms ⊆ CutMolecule.atomsUnion mol
  | [], h => by simp at h
  | Y :: mol, h => by
      rw [atomsUnion_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Finset.subset_union_left
      · exact (subset_atomsUnion_of_mem h).trans Finset.subset_union_right

-- adapted from the private refinePlanFrom_append in Section92ActualWordComponentFactor
-- (`refinePlanFrom` replaced by `refinePlanFromB`)
private theorem refinePlanFromB_append (select : ℕ → Bool) :
    ∀ (i : ℕ) (left right : M.CutMolecule),
      refinePlanFromB select i (left ++ right) = refinePlanFromB select i left ++
        refinePlanFromB select (i + left.length) right
  | _, [], _ => by simp only [List.nil_append, List.length_nil, Nat.add_zero, refinePlanFromB]
  | i, X :: left, right => by
      simp only [List.cons_append, refinePlanFromB]
      rw [refinePlanFromB_append select (i + 1) left right, List.append_assoc]
      have index : i + 1 + left.length = i + (X :: left).length := by
        simp only [List.length_cons]
        omega
      rw [index]

/-- The refinement of one component is one block, or the two blocks of a
`{33A}` component whose second block is a `{2}` block. -/
private theorem refineComponentB_shape (s : Bool) (k : ℕ) (X : M.CutComponent) :
    (refineComponentB s k X).length ≤ 1 ∨
      (X.IsThirtyThreeA ∧ ∃ B₃ B₂ : BlockB M, refineComponentB s k X = [B₃, B₂] ∧
        B₂.tag = .two) := by
  unfold refineComponentB
  split_ifs with two three iso pairA pairB
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inr ⟨pairA, _, _, rfl, rfl⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

/-- **The blocks after a block in the reversed plan carry atoms of earlier
components.** For the block `B` at index `n` of the reversed plan, refining
the component `X` at `B.source`, every atom of the blocks after `B` belongs
to a component listed before `X`, unless `B` is the second (`{2}`) block of a
`{33A}` component (`first`). -/
theorem plan_reverse_drop_subset_earlierB (select : ℕ → Bool) (mol : M.CutMolecule) (n : ℕ)
    (B : BlockB M) (block : (refinePlanB select mol).reverse[n]? = some B)
    (X : M.CutComponent) (lookup : mol[B.source]? = some X)
    (first : X.IsThirtyThreeA → B.tag = .three) :
    atomsOfB ((refinePlanB select mol).reverse.drop (n + 1)) ⊆
      CutMolecule.atomsUnion (mol.take B.source) := by
  have bound : B.source < mol.length := (List.getElem?_eq_some_iff.mp lookup).1
  have getX : mol[B.source] = X := (List.getElem?_eq_some_iff.mp lookup).2
  set i := B.source with iDef
  set firstL := refinePlanFromB select 0 (mol.take i) with firstDef
  set comp := refineComponentB (select i) i X with compDef
  set later := refinePlanFromB select (i + 1) (mol.drop (i + 1)) with laterDef
  have split : refinePlanB select mol = firstL ++ (comp ++ later) := by
    unfold refinePlanB
    conv_lhs => rw [← List.take_append_drop i mol]
    rw [refinePlanFromB_append select 0 (mol.take i) (mol.drop i),
      List.drop_eq_getElem_cons bound, getX, List.length_take, min_eq_left bound.le,
      Nat.zero_add]
    rfl
  have reversed : (refinePlanB select mol).reverse =
      later.reverse ++ (comp.reverse ++ firstL.reverse) := by
    rw [split, List.reverse_append, List.reverse_append, List.append_assoc]
  rw [reversed] at block ⊢
  -- `B` is not a later block: their sources exceed `i`
  have notLater : later.reverse.length ≤ n := by
    by_contra early
    rw [List.getElem?_append_left (by omega)] at block
    have member : B ∈ later := List.mem_reverse.mp (List.mem_of_getElem? block)
    obtain ⟨-, -, le, -⟩ := source_of_mem_refinePlanFromB select (i + 1) _ B member
    omega
  rw [List.getElem?_append_right notLater] at block
  set k := n - later.reverse.length with kDef
  -- `B` is not an earlier block: their sources are below `i`
  have inComp : k < comp.reverse.length := by
    by_contra late
    rw [List.getElem?_append_right (by omega)] at block
    have member : B ∈ firstL := List.mem_reverse.mp (List.mem_of_getElem? block)
    obtain ⟨Y, lookupY, -, -⟩ := source_of_mem_refinePlanFromB select 0 _ B member
    rw [Nat.sub_zero] at lookupY
    have below := (List.getElem?_eq_some_iff.mp lookupY).1
    rw [List.length_take] at below
    omega
  rw [List.getElem?_append_left inComp] at block
  -- `B` is the last block of its component in the reversed order
  have lastComp : k + 1 = comp.reverse.length := by
    rcases refineComponentB_shape (select i) i X with short | ⟨pair, B₃, B₂, compEq, tagTwo⟩
    · have short' : comp.length ≤ 1 := short
      rw [List.length_reverse] at inComp ⊢
      omega
    · have compEq' : comp = [B₃, B₂] := compEq
      rw [compEq'] at block inComp ⊢
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.length_cons, List.length_nil] at block inComp ⊢
      rcases Nat.lt_succ_iff_lt_or_eq.mp inComp with zeroOrOne | one
      · have zero : k = 0 := by omega
        rw [zero] at block
        simp only [List.getElem?_cons_zero, Option.some.injEq] at block
        have tagThree := first pair
        rw [← block, tagTwo] at tagThree
        cases tagThree
      · omega
  have dropEq : (later.reverse ++ (comp.reverse ++ firstL.reverse)).drop (n + 1) =
      firstL.reverse := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    have zero : n + 1 - later.reverse.length - comp.reverse.length = 0 := by omega
    rw [zero, List.drop_zero]
  rw [dropEq, atomsOfB_reverse]
  apply atomsOfB_subset_of_forall
  intro B' member
  obtain ⟨Y, lookupY, -, contained⟩ := source_of_mem_refinePlanFromB select 0 _ B' member
  exact contained.trans (subset_atomsUnion_of_mem (List.mem_of_getElem? lookupY))

end Plan

/-! ## The fixed slot of the node's chart -/

section ChartSlot

open Section92ActualGoodThreeEventParent
open Section92ActualThirtyThreeAFoldEventO

/-- **An intact port of the site is not the fixed slot of the C chart.** -/
theorem ne_cSlotPort_zero_of_intact (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (full : data.IsFull) (kind : data.incidence.atomKind site = .C)
    (shape : (generalCutOutputData data wf (Finset.univ.erase site) false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (geometry : ActualMixedNormalAngularPrefix.CGeometry data site) {P : data.incidence.Port}
    (atSite : data.incidence.portAtom P = site)
    (intact : data.incidence.SegmentIntact {site} (data.incidence.portEdge P)) :
    P ≠ cSlotPort data wf site full kind shape geometry 0 := by
  obtain ⟨q, rfl⟩ := exists_decodePort_of_site data wf site P atSite
  apply decodePort_ne_cSlotPort_zero data wf site full kind shape geometry q
  exact edgeForm_ne_fixed_of_not_affected data wf full (Finset.univ.erase site) false q
    (not_affected_of_segmentIntact wf.linePathWellFormed intact
      (data.incidence.sameMaximalOvSegment_refl _))

/-- **An intact port of the site is neither the fixed slot of the O chart nor
serial with it.** -/
theorem oSlotPort_zero_of_intact {source target : MoleculeData}
    (deletion : ODeletion source target) (full : source.IsFull)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ Finset.univ)
    {P : source.incidence.Port} (atSite : source.incidence.portAtom P = deletion.site.atom)
    (intact : source.incidence.SegmentIntact {deletion.site.atom} (source.incidence.portEdge P)) :
    P ≠ oSlotPort deletion full shape 0 ∧
      ¬ source.incidence.SerialPortsAt P (oSlotPort deletion full shape 0) := by
  refine ⟨?_, fun serial => ?_⟩
  · obtain ⟨q, rfl⟩ := exists_decodePort_of_site source deletion.sourceWellFormed
      deletion.site.atom P atSite
    apply decodePort_ne_oSlotPort_zero deletion full shape q
    exact edgeForm_ne_fixed_of_not_affected source deletion.sourceWellFormed full
      (Finset.univ.erase deletion.site.atom) false q
      (not_affected_of_segmentIntact deletion.sourceWellFormed.linePathWellFormed intact
        (source.incidence.sameMaximalOvSegment_refl _))
  · have same := source.incidence.sameMaximalOvSegment_of_serialPortsAt
      (by rw [atSite]; exact deletion.site.isO) serial
    have untouched := not_affected_of_segmentIntact
      deletion.sourceWellFormed.linePathWellFormed intact same
    have notFixed := edgeForm_ne_fixed_of_not_affected source deletion.sourceWellFormed full
      (Finset.univ.erase deletion.site.atom) false
      (chartSlotPort (normalThreePresentations deletion full shape
        (normalThreeAtom deletion full shape)) (normalThreeSide deletion full shape) 0) untouched
    exact decodePort_ne_oSlotPort_zero deletion full shape _ notFixed rfl

end ChartSlot

/-! ## The blocks of the actual prefix -/

section Prefix

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

theorem mem_atomsUnion {M : RawIncidence} {a : M.Atom} :
    ∀ {mol : M.CutMolecule}, a ∈ CutMolecule.atomsUnion mol → ∃ Y ∈ mol, a ∈ Y.atoms
  | [], h => by simp [atomsUnion_nil] at h
  | Y :: mol, h => by
      rw [atomsUnion_cons] at h
      rcases Finset.mem_union.mp h with here | later
      · exact ⟨Y, List.mem_cons_self, here⟩
      · obtain ⟨Z, member, inZ⟩ := mem_atomsUnion later
        exact ⟨Z, List.mem_cons_of_mem _ member, inZ⟩

/-- **The broken segments of a run component** are the segments meeting an
atom of a component listed before it. -/
theorem dead_iff_earlierB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    {i : ℕ} {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[i]? = some X)
    (e : (output.word.target leaf.1).incidence.Edge) :
    X.dead e ↔ ∃ a ∈ CutMolecule.atomsUnion ((outputMolecule output.word leaf).take i),
      a ∈ (output.word.target leaf.1).incidence.segmentAtoms e := by
  have dead : DeadEarlier (output.word.target leaf.1).incidence ∅
      (outputMolecule output.word leaf) :=
    deadEarlier_run leaf.2 (initialState (output.word.target leaf.1)) (output.legal leaf)
      (deadEarlier_initial _)
  rw [deadEarlier_getElem dead lookup e, Finset.empty_union]

/-- The segments of a remainder port at a singleton block, read in the
target: with `rest` the other atoms of the remainder and `E = rest`, the
segment is intact in `{site}` exactly when it meets no atom of `E`. -/
theorem remainder_segmentIntact_iff_of_rest {T : MoleculeData} (R : FreeRemainder T)
    {block rest E : Finset T.incidence.Atom} (disjoint : Disjoint block rest)
    (image : ∀ y, y ∈ block ∪ rest ↔ y ∈ Set.range R.atom)
    (site : R.data.incidence.Atom) (atoms : block = {R.atom site})
    (restSub : rest ⊆ E) (subRest : E ⊆ rest) (P : R.data.incidence.Port) :
    R.data.incidence.SegmentIntact {site} (R.data.incidence.portEdge P) ↔
      ¬ ∃ a ∈ E, a ∈ T.incidence.segmentAtoms (T.incidence.portEdge (R.port P)) := by
  subst atoms
  have notRest : R.atom site ∉ rest := fun member =>
    Finset.disjoint_left.mp disjoint (Finset.mem_singleton_self _) member
  have key := R.intact_iff (Finset.univ.erase site) P
  rw [FreeRemainder.sdiff_erase R site, FreeRemainder.erase_map R site rest notRest image] at key
  rw [key]
  constructor
  · rintro intact ⟨a, earlier, onSegment⟩
    exact (Finset.mem_sdiff.mp (intact onSegment)).2 (subRest earlier)
  · intro notDead a onSegment
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun member =>
      notDead ⟨a, restSub member, onSegment⟩⟩

/-- **Intact remainder segments at the site of a singleton block.** At the
node of a singleton block `B = {R.atom site}` (not the second block of a
`{33A}` component), the segment of a remainder port at the site is intact in
the state `{site}` exactly when the segment of its target port is not broken
in the run component `X` of `B`. -/
theorem remainder_segmentIntact_iffB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    (first : X.IsThirtyThreeA → B.tag = .three)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (atoms : B.atoms = {(actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site})
    (P : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port) :
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.SegmentIntact
        {site} ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P) ↔
      ¬ X.dead ((output.word.target leaf.1).incidence.portEdge
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P)) := by
  obtain ⟨rest, -, disjoint, image, restEq, -, -⟩ :=
    actual_prefix_node_peelB output leaf select noTwo n more B block
  have restSub : rest ⊆ CutMolecule.atomsUnion
      ((outputMolecule output.word leaf).take B.source) := by
    rw [restEq]
    exact plan_reverse_drop_subset_earlierB select _ n B block X lookup first
  have subRest : CutMolecule.atomsUnion ((outputMolecule output.word leaf).take B.source) ⊆
      rest := by
    intro a member
    obtain ⟨Y, earlier, inY⟩ := mem_atomsUnion member
    rw [restEq]
    exact earlier_atoms_subset_remainingB select _ (output_elementaryCore output leaf) n B block
      Y earlier inY
  rw [remainder_segmentIntact_iff_of_rest _ disjoint image site atoms restSub subRest P,
    dead_iff_earlierB output leaf lookup]

end Prefix

/-! ## The free ends of a `{3}` block against the node's chart -/

section ThreeSlots

open Section92ActualGoodThreeEventParent

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The free ends of a `{3}` block are intact at the node.** At the node of
a `{3}` block whose run component `X = {a}` has the fixed end `e₁` at `a`, a
remainder port `P` reading a free end `e` of `a` (not serial with `e₁` when
`a` is an O atom) has its segment intact in the state `{portAtom P}`. -/
theorem block_three_free_port_intactB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three)
    (X : (output.word.target leaf.1).incidence.CutComponent)
    (lookup : (outputMolecule output.word leaf)[B.source]? = some X)
    {a : (output.word.target leaf.1).incidence.Atom} (atomsX : X.atoms = {a})
    {e1 e : (output.word.target leaf.1).incidence.Port} (e1Fixed : X.IsFixedPort e1)
    (e1At : (output.word.target leaf.1).incidence.portAtom e1 = a)
    (eFree : X.IsFreePort e) (eAt : (output.word.target leaf.1).incidence.portAtom e = a)
    (nonserial : (output.word.target leaf.1).incidence.atomKind a = .O →
      ¬ (output.word.target leaf.1).incidence.SerialPortsAt e e1)
    (P : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port)
    (portEq : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P = e) :
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.SegmentIntact
      {(actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P}
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portEdge P) := by
  have targetWf := (output.word.trace leaf.1).target_wellFormed
  obtain ⟨-, shape⟩ := refineComponentB_three (block_componentB output leaf select n B block X
    lookup) three
  obtain ⟨threeX, blockAtoms⟩ : X.IsThree ∧ B.atoms = X.atoms := by
    rcases shape with ⟨isThree, atoms⟩ | ⟨⟨-, m, m', different, atomsM, -⟩, -⟩
    · exact ⟨isThree, atoms⟩
    · have inM : m ∈ X.atoms := by
        rw [atomsM]
        exact Finset.mem_insert_self _ _
      have inM' : m' ∈ X.atoms := by
        rw [atomsM]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [atomsX, Finset.mem_singleton] at inM inM'
      exact absurd (inM.trans inM'.symm) different
  have one : (X.fixedPortsAt a).card = 1 := by
    obtain ⟨b, atomsB, degreeB⟩ := threeX
    have same : b = a := Finset.singleton_injective (atomsB.symm.trans atomsX)
    subst same
    have total := card_fixedPortsAt_add_degree targetWf.atomsHaveTwoTopPorts
      targetWf.atomsHaveTwoBottomPorts X b
    omega
  have eNotDead := not_dead_of_free targetWf.linePathWellFormed targetWf.parentAcyclic X one
    e1Fixed.2 e1At eAt eFree.2 nonserial
  have siteAt : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P) =
        a := by
    rw [(actualBuildPrefixFreeRemainderB output leaf select noTwo n).portAtom P, portEq, eAt]
  have atomsEq : B.atoms = {((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P))} := by
    rw [blockAtoms, atomsX, siteAt]
  have notDead : ¬ X.dead ((output.word.target leaf.1).incidence.portEdge
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P)) := by
    rw [portEq]
    exact eNotDead
  exact (remainder_segmentIntact_iffB output leaf select noTwo n more B block X lookup
    (fun _ => three) _ atomsEq P).mpr notDead

/-- **The chart slots at the external free end of a `{3}` block.** At the
node of an unselected `{3}` block whose component `{a}` has the fixed end
`e₁` and a free end `e` at `a` (not serial with `e₁` at an O atom), the
remainder port `P₁` of `e` at the node's kept site is not the fixed slot of
the node's C chart, and at an O node neither the fixed slot nor serial with
it. The block premise is the external pair of Definition 9.4(3a)(i)–(iii)
(the earlier live port `e′` is not used); this is the chart premise of the
external branch of a `{3}` link node, stated with its block premise
unfolded. -/
theorem three_external_slots_derivedB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
      (B : BlockB (output.word.target leaf.1).incidence),
      (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B →
      B.tag = .three → B.select = false →
      ∀ e e' : (output.word.target leaf.1).incidence.Port,
        (∃ X, (outputMolecule output.word leaf)[B.source]? = some X ∧
          ∃ a, X.atoms = {a} ∧
            ∃ e1, X.IsFixedPort e1 ∧ (output.word.target leaf.1).incidence.portAtom e1 = a ∧
              (∃ n', RawIncidence.GoodnessContext.EarlierLivePort
                ((outputMolecule output.word leaf).take B.source) n' e') ∧
              X.IsFreePort e ∧ (output.word.target leaf.1).incidence.portAtom e = a ∧
              ((output.word.target leaf.1).incidence.atomKind a = .O →
                ¬ (output.word.target leaf.1).incidence.SerialPortsAt e e1)) →
      ∀ (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom),
        KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo n more) site →
      ∀ (P₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Port),
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).port P₁ = e →
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.portAtom P₁ =
          site →
        (∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
            n).data.incidence.atomKind site = .C)
          (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
              (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
          (geometry : ActualMixedNormalAngularPrefix.CGeometry
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data site),
          actualPrefixNodeB output leaf select noTwo n more =
            PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
          P₁ ≠ cSlotPort (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf site
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full kind shape geometry
            0) ∧
        (∀ (child : MoleculeData)
          (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            child)
          (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
              (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
              Finset.univ),
          deletion.site.atom = site →
          actualPrefixNodeB output leaf select noTwo n more =
            PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
          P₁ ≠ oSlotPort deletion (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full
              shape 0 ∧
            ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo
              n).data.incidence.SerialPortsAt P₁
              (oSlotPort deletion (actualBuildPrefixFreeRemainderB output leaf select noTwo
                n).full shape 0)) := by
  intro n more B block three _ e e' ports site _ P₁ portEq atSite
  obtain ⟨X, lookup, a, atomsX, e1, e1Fixed, e1At, -, eFree, eAt, nonserial⟩ := ports
  have intact := block_three_free_port_intactB output leaf select noTwo n more B block three X
    lookup atomsX e1Fixed e1At eFree eAt nonserial P₁ portEq
  rw [atSite] at intact
  refine ⟨fun kind shape geometry _ => ne_cSlotPort_zero_of_intact _ _ site _ kind shape geometry
    atSite intact, fun child deletion shape sameSite _ => ?_⟩
  subst sameSite
  exact oSlotPort_zero_of_intact deletion _ shape atSite intact

end ThreeSlots

end

end Boltzmann.Estimates.Section92ActualPrefixPortIdentificationB
