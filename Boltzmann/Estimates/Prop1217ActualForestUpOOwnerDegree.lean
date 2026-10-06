module

public import Boltzmann.Estimates.Prop1217ActualUpForestDegree
public import Boltzmann.Molecule.Cutting.RunDecomposition

/-!
# O owners in the strict focus of the actual forest UP

The original choice makes every strict descendant degree four. Each later
fixed O-bottom port is read through its serial top port and an actual creating
cut in that SAME original phase. Highest selection and the degree-three pair
rule supply an original ancestor in the phase. The source forest identifies
its direct incoming bond, so at most one fixed O-port can exist before the
owner is cut. No gain, piece-shape or final counting conclusion is an input.

This is the necessary raw-state predecessor for selected original bottom-end
owner payment on the actual retained forest tail; it does not select a tally.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

universe u

-- These three local forest arguments are reused from
-- Prop1217ActualUpForestDegree; their child atom never had a C-kind premise.
private theorem oOwner_reachable_delete_edge_of_oriented_chain
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    (blocked other : V) {first last : V}
    (chain : Relation.ReflTransGen relation first last)
    (avoids : ¬ Relation.ReflTransGen relation blocked last) :
    (G.deleteEdges {s(other, blocked)}).Reachable first last := by
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact SimpleGraph.Reachable.refl _
  | @head first next step suffix inductionHypothesis =>
      have notDeleted : s(first, next) ∉ ({s(other, blocked)} : Set (Sym2 V)) := by
        simp only [Set.mem_singleton_iff]
        intro equal
        rcases Sym2.eq_iff.mp equal with equal | equal
        · exact avoids (equal.2 ▸ suffix)
        · exact avoids (equal.1 ▸ Relation.ReflTransGen.head step suffix)
      exact (SimpleGraph.deleteEdges_adj.mpr ⟨adjacent step, notDeleted⟩).reachable.trans
        inductionHypothesis

private theorem oOwner_parent_unique_of_common_oriented_root
    {V : Type u} (G : SimpleGraph V) (relation : V → V → Prop)
    (acyclic : ∀ vertex, ¬ Relation.TransGen relation vertex vertex)
    (adjacent : ∀ {first last}, relation first last → G.Adj first last)
    (forest : G.IsAcyclic) {root child first second : V}
    (firstPath : Relation.ReflTransGen relation root first)
    (secondPath : Relation.ReflTransGen relation root second)
    (firstParent : relation first child) (secondParent : relation second child) :
    first = second := by
  by_contra different
  have avoidsFirst : ¬ Relation.ReflTransGen relation child first := by
    intro back
    exact acyclic child (Relation.TransGen.tail' back firstParent)
  have avoidsSecond : ¬ Relation.ReflTransGen relation child second := by
    intro back
    exact acyclic child (Relation.TransGen.tail' back secondParent)
  have firstWalk := oOwner_reachable_delete_edge_of_oriented_chain
    G relation adjacent child first firstPath avoidsFirst
  have secondWalk := oOwner_reachable_delete_edge_of_oriented_chain
    G relation adjacent child first secondPath avoidsSecond
  have notDeleted : s(second, child) ∉ ({s(first, child)} : Set (Sym2 V)) := by
    simp only [Set.mem_singleton_iff]
    intro equal
    rcases Sym2.eq_iff.mp equal with equal | equal
    · exact different equal.1.symm
    · exact (adjacent firstParent).ne equal.2.symm
  have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp forest
    (adjacent firstParent)
  exact bridge ((firstWalk.symm.trans secondWalk).trans
    (SimpleGraph.deleteEdges_adj.mpr ⟨adjacent secondParent, notDeleted⟩).reachable)

private theorem oOwner_parent_bond_unique
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (noTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    (forest : M.IsForestIn hbond Finset.univ)
    {S : Finset M.Atom} {root child first second : M.Atom}
    (firstMember : first ∈ M.descendantsIn S root)
    (secondMember : second ∈ M.descendantsIn S root)
    {e f : M.Edge} (firstParent : M.ParentVia e first child)
    (secondParent : M.ParentVia f second child) : e = f := by
  let embed : M.Atom → M.AtomIn Finset.univ := fun a => ⟨a, Finset.mem_univ a⟩
  have within : ∀ {a b : M.Atom}, Relation.ReflTransGen M.Parent a b →
      Relation.ReflTransGen (fun x y : M.AtomIn Finset.univ => M.Parent x.val y.val)
        (embed a) (embed b) := by
    intro a b chain
    induction chain with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail step
  have noCycle : ∀ atom : M.AtomIn Finset.univ,
      ¬ Relation.TransGen (fun x y : M.AtomIn Finset.univ => M.Parent x.val y.val) atom atom := by
    intro atom cycle
    exact acyclic atom.val (cycle.lift Subtype.val (fun _ _ parent => parent))
  have adjacent : ∀ {x y : M.AtomIn Finset.univ}, M.Parent x.val y.val →
      (M.bondSimpleGraph Finset.univ).Adj x y := by
    intro x y parent
    exact (M.bondSimpleGraph_adj Finset.univ x y).mpr
      ⟨fun equal => acyclic.parent_ne parent (congrArg Subtype.val equal), Or.inl parent⟩
  have same : first = second := congrArg Subtype.val
    (oOwner_parent_unique_of_common_oriented_root (M.bondSimpleGraph Finset.univ)
      (fun x y : M.AtomIn Finset.univ => M.Parent x.val y.val) noCycle adjacent
      (M.p1218_bondSimpleGraph_isAcyclic_of_isForestIn hbond Finset.univ forest)
      (root := embed root) (child := embed child) (first := embed first) (second := embed second)
      (within ((M.toy_mem_descendantsIn_iff S root first).mp firstMember).2)
      (within ((M.toy_mem_descendantsIn_iff S root second).mp secondMember).2)
      ⟨e, firstParent⟩ ⟨f, secondParent⟩)
  subst second
  have different : first ≠ child := acyclic.parent_ne ⟨e, firstParent⟩
  have eAtoms := M.r106_mem_segmentAtoms_of_parentVia firstParent
  have fAtoms := M.r106_mem_segmentAtoms_of_parentVia secondParent
  have sameSegment := noTwo first child different e f eAtoms.1 eAtoms.2 fAtoms.1 fAtoms.2
  obtain ⟨r, rOwner, rSide, rEdge⟩ := M.exists_port_of_edgeAtAtomOnSide firstParent.2.2
  obtain ⟨s, sOwner, sSide, sEdge⟩ := M.exists_port_of_edgeAtAtomOnSide secondParent.2.2
  have lines : M.lineOfEdge (M.portEdge r) = M.lineOfEdge (M.portEdge s) := by
    rw [rEdge, sEdge]
    exact M.lineOfEdge_eq_of_sameMaximalOvSegment sameSegment
  have ports := M.port_eq_of_same_atom_side_line path acyclic
    (rOwner.trans sOwner.symm) (rSide.trans sSide.symm) lines
  exact rEdge.symm.trans ((congrArg M.portEdge ports).trans sEdge)

private theorem oOwner_highest_segment_ancestor
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    {st : UpState M} {p m : M.Atom} (r : M.Port)
    (owner : M.portAtom r = p) (side : M.portSide r = .top)
    (highest : M.IsHighestIn st.focus m) (focus : p ∈ st.focus)
    (member : m ∈ M.segmentAtoms (M.portEdge r)) (different : m ≠ p) :
    M.SeesAtom r m ∧ M.Precedes p m := by
  rcases M.seesAtom_or_serial_of_top path acyclic side member
    (by simpa only [owner] using different) with seen |
      ⟨bottomPort, bottomOwner, bottomSide, _same, below⟩
  · refine ⟨seen, ?_⟩
    simpa only [owner] using
      M.precedes_of_ovParent path (M.ovParent_of_seesAtom_top side seen)
  · have lower : M.Precedes m p := by
      simpa only [bottomOwner, owner] using
        M.precedes_of_ovParent path (M.ovParent_of_seesAtom_bottom bottomSide below)
    exact False.elim (highest.2 p focus lower)

/-- A creator on either side of a surviving O owner still supplies an
ancestor in the original phase. The pair's second atom is not presumed to be
in the focus. Its actual degree-three live-direction law is used instead. -/
private theorem oOwner_phase_cut_segment_ancestor
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    (S₀ Sq : Finset M.Atom) (root : M.Atom)
    (same : Sq = M.descendantsIn S₀ root)
    {st next : UpState M} {A : Finset M.Atom}
    (step : M.UpStep st A next) (invariant : M.UpInvariant st) (mono : M.MonoProperty st)
    (remaining : st.remaining ⊆ S₀) (focusEqual : st.focus = Sq ∩ st.remaining)
    {p b : M.Atom} (r : M.Port) (owner : M.portAtom r = p)
    (side : M.portSide r = .top) (inPhase : p ∈ Sq) (alive : p ∈ next.remaining)
    (inCut : b ∈ A) (onSegment : b ∈ M.segmentAtoms (M.portEdge r))
    (intact : M.SegmentIntact st.remaining (M.portEdge r)) :
    ∃ a : M.Atom, a ∈ Sq ∧ a ∈ A ∧ M.SeesAtom r a ∧ M.Precedes p a := by
  have beforeAlive : p ∈ st.remaining := step.remaining_subset alive
  have ownerFocus : p ∈ st.focus := by
    rw [focusEqual]
    exact Finset.mem_inter.mpr ⟨inPhase, beforeAlive⟩
  have notCut : p ∉ A := by
    rw [step.remaining_eq_sdiff] at alive
    exact (Finset.mem_sdiff.mp alive).2
  cases step with
  | degTwo empty _ _ =>
      exact False.elim (Finset.notMem_empty p (empty ▸ ownerFocus))
  | chooseDegThree empty _ _ =>
      exact False.elim (Finset.notMem_empty p (empty ▸ ownerFocus))
  | chooseAny empty _ _ _ =>
      exact False.elim (Finset.notMem_empty p (empty ▸ ownerFocus))
  | @cutSingle m highest _ =>
      have equal : b = m := Finset.mem_singleton.mp inCut
      subst b
      have different : m ≠ p := by
        intro equal
        exact notCut (by simp [equal])
      obtain ⟨seen, above⟩ := oOwner_highest_segment_ancestor path acyclic r owner side
        highest ownerFocus onSegment different
      exact ⟨m, (Finset.mem_inter.mp (focusEqual ▸ highest.1)).1,
        Finset.mem_singleton_self m, seen, above⟩
  | @cutPair m k highest _ kept _differentPair degreePartner adjacent =>
      have differentHighest : m ≠ p := by
        intro equal
        exact notCut (by simp [equal])
      have differentPartner : k ≠ p := by
        intro equal
        exact notCut (by simp [equal])
      have highestInPhase : m ∈ Sq :=
        (Finset.mem_inter.mp (focusEqual ▸ highest.1)).1
      have resultOfHighest (member : m ∈ M.segmentAtoms (M.portEdge r)) :
          ∃ a : M.Atom, a ∈ Sq ∧ a ∈ ({m, k} : Finset M.Atom) ∧
            M.SeesAtom r a ∧ M.Precedes p a := by
        obtain ⟨seen, above⟩ := oOwner_highest_segment_ancestor path acyclic r owner side
          highest ownerFocus member differentHighest
        exact ⟨m, highestInPhase, by simp, seen, above⟩
      have alternatives : b = m ∨ b = k := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using inCut
      rcases alternatives with equal | equal
      · subst b
        exact resultOfHighest onSegment
      · subst b
        rcases M.seesAtom_or_serial_of_top path acyclic side onSegment
          (by simpa only [owner] using differentPartner) with seen |
            ⟨bottomPort, bottomOwner, bottomSide, samePort, below⟩
        · have partnerAbove : M.Precedes p k := by
            simpa only [owner] using
              M.precedes_of_ovParent path (M.ovParent_of_seesAtom_top side seen)
          rcases adjacent with parentPartner | parentHighest
          · have partnerNotFocus : k ∉ st.focus := by
              intro member
              exact highest.2 k member
                (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parentPartner))
            have partnerOutside : k ∈ st.remaining \ (st.focus \ st.anchor) :=
              Finset.mem_sdiff.mpr ⟨kept, fun member =>
                partnerNotFocus (Finset.mem_sdiff.mp member).1⟩
            have noFixedTop : M.atomKind k = .C → ∀ q : M.Port,
                M.portAtom q = k → M.portSide q = .top →
                M.portForm st.remaining q ≠ .nonemptyEnd .fixed := by
              intro kind q qOwner qSide
              exact mono.2 q (qOwner ▸ partnerOutside) (qOwner ▸ kind) qSide
            have highestOnSegment := M.mem_segmentAtoms_of_two_ovChildIn
              path regular top bottom kept degreePartner noFixedTop owner side intact seen
              differentPartner parentPartner
            exact resultOfHighest highestOnSegment
          · have highestDesc : m ∈ M.descendantsIn S₀ root := same ▸ highestInPhase
            have partnerDesc := (M.mem_descendantsIn_of_ovParent path acyclic highestDesc
              (M.ovParent_of_ovParentIn parentHighest) (remaining kept)).1
            exact ⟨k, same.symm ▸ partnerDesc, by simp, seen, partnerAbove⟩
        · have partnerBelow : M.Precedes k p := by
            simpa only [bottomOwner, owner] using
              M.precedes_of_ovParent path (M.ovParent_of_seesAtom_bottom bottomSide below)
          rcases adjacent with parentPartner | parentHighest
          · have highestBelow : M.Precedes m p := Relation.TransGen.trans partnerBelow
              (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parentPartner))
            exact False.elim (highest.2 p ownerFocus highestBelow)
          · obtain ⟨anchor, anchorEqual, localFocus⟩ :
                ∃ anchor : M.Atom, st.anchor = {anchor} ∧
                  st.focus = M.descendantsIn st.remaining anchor := by
              rcases invariant.anchor_spec with ⟨_, empty⟩ | phase
              · exact False.elim (Finset.notMem_empty p (empty ▸ ownerFocus))
              · exact phase
            have highestDesc : m ∈ M.descendantsIn st.remaining anchor :=
              localFocus ▸ highest.1
            obtain ⟨partnerDesc, notAnchor⟩ := M.mem_descendantsIn_of_ovParent
              path acyclic highestDesc (M.ovParent_of_ovParentIn parentHighest) kept
            have partnerStrict : k ∈ st.focus \ st.anchor := by
              refine Finset.mem_sdiff.mpr ⟨localFocus.symm ▸ partnerDesc, ?_⟩
              simpa only [anchorEqual, Finset.mem_singleton] using notAnchor
            have noFixedBottom : M.atomKind k = .C → ∀ q : M.Port,
                M.portAtom q = k → M.portSide q = .bottom →
                M.portForm st.remaining q ≠ .nonemptyEnd .fixed := by
              intro kind q qOwner qSide
              exact mono.1 q (qOwner ▸ partnerStrict) (qOwner ▸ kind) qSide
            have bottomIntact : M.SegmentIntact st.remaining (M.portEdge bottomPort) :=
              (M.segmentIntact_congr st.remaining samePort).mp intact
            have highestOnSegment := M.mem_segmentAtoms_of_two_ovParentIn
              path regular top bottom kept degreePartner noFixedBottom (bottomOwner.trans owner) bottomSide
              bottomIntact below differentPartner parentHighest
            rw [← M.segmentAtoms_congr samePort] at highestOnSegment
            exact resultOfHighest highestOnSegment

/-- The ordinary original top bond at an O owner is retained literally;
the ancestor need not be the direct parent or a C atom. -/
private theorem oOwner_direct_parent_in_phase
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (S₀ Sq S : Finset M.Atom) (root : M.Atom)
    (same : Sq = M.descendantsIn S₀ root) (subset : S ⊆ S₀)
    {p a : M.Atom} (r : M.Port) (owner : M.portAtom r = p)
    (side : M.portSide r = .top) (inPhase : a ∈ Sq)
    (intact : M.SegmentIntact S (M.portEdge r)) (seen : M.SeesAtom r a) :
    ∃ b : M.Atom, b ∈ Sq ∧ M.ParentVia (M.portEdge r) b p := by
  have ownerTop : M.EdgeAtAtomOnSide p .top (M.portEdge r) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, owner, side, rfl⟩
  rcases seen with ⟨bottomSide, _⟩ | ⟨_, upper, upperAt, chain⟩
  · exact False.elim (by rw [side] at bottomSide; cases bottomSide)
  · rcases Relation.ReflTransGen.cases_head chain with equal |
      ⟨next, firstStep, suffix⟩
    · have ancestorBottom : M.EdgeAtAtomOnSide a .bottom (M.portEdge r) := by
        simpa only [equal] using upperAt
      exact ⟨a, inPhase, M.parentVia_of_edgeAtAtomOnSide path ancestorBottom ownerTop⟩
    · obtain ⟨o, _kind, serial⟩ := firstStep
      have parent : M.ParentVia (M.portEdge r) o p :=
        M.parentVia_of_edgeAtAtomOnSide path serial.1 ownerTop
      obtain ⟨s, sOwner, _, sEdge⟩ := M.exists_port_of_edgeAtAtomOnSide serial.1
      have onSegment : o ∈ M.segmentAtoms (M.portEdge r) := by
        simpa only [sOwner, sEdge] using M.portAtom_mem_segmentAtoms s
      have inStart : o ∈ S₀ := subset (intact onSegment)
      have ancestorDesc : a ∈ M.descendantsIn S₀ root := same ▸ inPhase
      have belowAncestor : M.Precedes o a :=
        M.precedes_of_chain path serial.2.1 suffix upperAt
      have parentDesc := (M.mem_descendantsIn_of_precedes acyclic ancestorDesc
        belowAncestor inStart).1
      exact ⟨o, same.symm ▸ parentDesc, parent⟩

private theorem oOwner_choice_strict_degree_four
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts)
    {before after : UpState M} {A : Finset M.Atom}
    (step : M.UpStep before A after) (empty : A = ∅) (mono : M.MonoProperty before)
    {p : M.Atom} (strict : p ∈ after.focus \ after.anchor) :
    M.degreeIn before.remaining p = 4 := by
  cases step with
  | @degTwo n _ _ _ =>
      exact False.elim (Finset.singleton_ne_empty n empty)
  | @cutSingle m _ _ =>
      exact False.elim (Finset.singleton_ne_empty m empty)
  | @cutPair m k _ _ _ _ _ _ =>
      have member : m ∈ (∅ : Finset M.Atom) := empty ▸ (by simp)
      exact False.elim (Finset.notMem_empty m member)
  | @chooseDegThree n _ noTwo lowest =>
      obtain ⟨descendant, notAnchor⟩ := Finset.mem_sdiff.mp strict
      obtain ⟨alive, equalOrBelow⟩ := (M.mem_descendantsIn before.remaining n p).mp descendant
      have below : M.Precedes p n := by
        rcases equalOrBelow with equal | below
        · exact False.elim (notAnchor (by simp [equal]))
        · exact below
      have lower := M.two_le_degreeIn_of_monoProperty path acyclic regular top bottom mono alive
      have sum := M.degreeIn_add_card_fixedPortsIn top bottom before.remaining p
      have notTwo := noTwo p alive
      have notThree : M.degreeIn before.remaining p ≠ 3 := fun degree =>
        lowest.2 p (Finset.mem_filter.mpr ⟨alive, degree⟩) below
      omega
  | @chooseAny n _ noTwo noThree _ =>
      obtain ⟨descendant, _notAnchor⟩ := Finset.mem_sdiff.mp strict
      have alive := (M.mem_descendantsIn before.remaining n p).mp descendant |>.1
      have lower := M.two_le_degreeIn_of_monoProperty path acyclic regular top bottom mono alive
      have sum := M.degreeIn_add_card_fixedPortsIn top bottom before.remaining p
      have notTwo := noTwo p alive
      have notThree := noThree p alive
      omega

private theorem oOwner_fixed_ports_phase_parents
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTop : M.NoCTopFixedEnd)
    {st : UpState M} (run : M.UpRun M.initialUpState st)
    {p : M.Atom} (strict : p ∈ st.focus \ st.anchor) (kind : M.atomKind p = .O) :
    ∃ (choice : UpState M) (root : M.Atom) (Sq : Finset M.Atom),
      Sq = M.descendantsIn choice.remaining root ∧
      ∀ r ∈ M.fixedPortsIn st.remaining p,
        M.portSide r = .bottom ∧
        ∃ b : M.Atom, b ∈ Sq ∧
          M.ParentVia (M.portEdge (M.serialPartner path r)) b p := by
  obtain ⟨ownerFocus, notAnchor⟩ := Finset.mem_sdiff.mp strict
  obtain ⟨choice, root, Sq, phasePrefix, _choiceEmpty, same, select, suffix,
    anchorEqual, focusEqual⟩ := q1217_up_original_phase run ⟨p, ownerFocus⟩
  have ownerInPhase : p ∈ Sq := (Finset.mem_inter.mp (focusEqual ▸ ownerFocus)).1
  have differentRoot : p ≠ root := by
    intro equal
    exact notAnchor (by simp [anchorEqual, equal])
  have ownerStrictChoice : p ∈ Sq \ ({root} : Finset M.Atom) :=
    Finset.mem_sdiff.mpr ⟨ownerInPhase, by simpa only [Finset.mem_singleton] using differentRoot⟩
  have choiceMono := (M.upRun_invariants path acyclic regular top bottom phasePrefix
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)).2
  have choiceDegree := oOwner_choice_strict_degree_four path acyclic regular top bottom
    select rfl choiceMono ownerStrictChoice
  have choiceFixedCard : (M.fixedPortsIn choice.remaining p).card = 0 := by
    have sum := M.degreeIn_add_card_fixedPortsIn top bottom choice.remaining p
    omega
  have choiceNotFixed (r : M.Port) (owner : M.portAtom r = p) :
      M.portForm choice.remaining r ≠ .nonemptyEnd .fixed := by
    intro fixed
    have member := (M.mem_fixedPortsIn choice.remaining p r).mpr ⟨owner, fixed⟩
    rw [Finset.card_eq_zero] at choiceFixedCard
    exact Finset.notMem_empty r (choiceFixedCard ▸ member)
  have currentInvariant := (M.upRun_invariants path acyclic regular top bottom run
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)).1
  have ownerAlive : p ∈ st.remaining := currentInvariant.focus_subset ownerFocus
  have startFocus : Sq = Sq ∩ choice.remaining := by
    rw [same]
    exact (Finset.inter_eq_left.mpr (M.descendantsIn_subset choice.remaining root)).symm
  refine ⟨choice, root, Sq, same, ?_⟩
  intro r member
  obtain ⟨rOwner, currentFixed⟩ := (M.mem_fixedPortsIn st.remaining p r).mp member
  have broken : ¬ M.SegmentIntact st.remaining (M.portEdge r) := by
    intro currentIntact
    have choiceIntact := currentIntact.mono (M.upRun_remaining_subset suffix)
    have sameForm : M.portForm choice.remaining r = M.portForm st.remaining r := by
      rw [M.portForm_of_intact choiceIntact, M.portForm_of_intact currentIntact]
    exact choiceNotFixed r rOwner (sameForm.trans currentFixed)
  have rSide : M.portSide r = .bottom := by
    cases side : M.portSide r with
    | bottom => rfl
    | top =>
        have free := M.portForm_of_broken_oAtom_top broken (rOwner ▸ kind) side
        exact False.elim (EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj
          (free.symm.trans currentFixed)))
  let topPort := M.serialPartner path r
  have serial : M.SerialPortsAt r topPort := M.serialPortsAt_serialPartner path r
  have topOwner : M.portAtom topPort = p := serial.1.symm.trans rOwner
  have topSide : M.portSide topPort = .top := by
    cases side : M.portSide topPort with
    | top => rfl
    | bottom => exact False.elim (serial.2.1 (rSide.trans side.symm))
  have samePort : M.SameMaximalOvSegment (M.portEdge r) (M.portEdge topPort) :=
    M.sameMaximalOvSegment_of_serialPortsAt (rOwner ▸ kind) serial
  obtain ⟨before, A, after, b, beforeRun, step, inCut, _beforeNotFixed,
    _afterFixed, onSegment, intact, afterRun⟩ :=
    M.p1210_exists_creating_step_between suffix (choiceNotFixed r rOwner) currentFixed
  have afterAlive : p ∈ after.remaining := M.upRun_remaining_subset afterRun ownerAlive
  have beforeAlive : p ∈ before.remaining := step.remaining_subset afterAlive
  have beforeFocus : before.focus = Sq ∩ before.remaining :=
    M.p1210_phase_focus_eq_inter_of_survivor Sq ownerInPhase beforeRun startFocus beforeAlive
  have runBefore := M.p1210_upRun_trans phasePrefix
    (M.p1210_upRun_trans (M.p1210_upRun_of_step select) beforeRun)
  obtain ⟨beforeInvariant, beforeMono⟩ := M.upRun_invariants path acyclic regular top bottom
    runBefore M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)
  have remaining := M.upRun_remaining_subset beforeRun
  change before.remaining ⊆ choice.remaining at remaining
  have topIntact : M.SegmentIntact before.remaining (M.portEdge topPort) :=
    (M.segmentIntact_congr before.remaining samePort).mp intact
  have onTopSegment : b ∈ M.segmentAtoms (M.portEdge topPort) := by
    rwa [← M.segmentAtoms_congr samePort]
  obtain ⟨a, aPhase, _aCut, seen, _above⟩ := oOwner_phase_cut_segment_ancestor
    path acyclic regular top bottom choice.remaining Sq root same step beforeInvariant beforeMono
    remaining beforeFocus topPort topOwner topSide ownerInPhase afterAlive inCut onTopSegment topIntact
  obtain ⟨parent, parentPhase, parentVia⟩ := oOwner_direct_parent_in_phase path acyclic
    choice.remaining Sq before.remaining root same remaining topPort topOwner topSide aPhase topIntact seen
  exact ⟨rSide, parent, parentPhase, parentVia⟩

/-- On the actual raw forest UP, a surviving O atom in the strict focus has
at most one fixed serial lane, hence degree at least three. The phase choice,
its original carrier and all creating cuts are derived from this same run. -/
theorem q1217_up_forest_strict_focus_O_degree
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (forest : M.IsForestIn hbond Finset.univ)
    (noTop : M.NoCTopFixedEnd)
    {st : UpState M} (run : M.UpRun M.initialUpState st)
    {p : M.Atom} (focus : p ∈ st.focus \ st.anchor) (kind : M.atomKind p = .O) :
    3 ≤ M.degreeIn st.remaining p := by
  obtain ⟨choice, root, Sq, same, parents⟩ := oOwner_fixed_ports_phase_parents
    path acyclic regular top bottom noTop run focus kind
  have bounded : (M.fixedPortsIn st.remaining p).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro r rMember s sMember
    obtain ⟨rSide, a, aPhase, aParent⟩ := parents r rMember
    obtain ⟨sSide, b, bPhase, bParent⟩ := parents s sMember
    have equalEdges := oOwner_parent_bond_unique path acyclic noTwo hbond forest
      (same ▸ aPhase) (same ▸ bPhase) aParent bParent
    have rSerial := M.serialPortsAt_serialPartner path r
    have sSerial := M.serialPortsAt_serialPartner path s
    have rOwner := ((M.mem_fixedPortsIn st.remaining p r).mp rMember).1
    have sOwner := ((M.mem_fixedPortsIn st.remaining p s).mp sMember).1
    have topOwners : M.portAtom (M.serialPartner path r) =
        M.portAtom (M.serialPartner path s) :=
      rSerial.1.symm.trans (rOwner.trans (sOwner.symm.trans sSerial.1))
    have topSides : M.portSide (M.serialPartner path r) =
        M.portSide (M.serialPartner path s) := by
      have first : M.portSide (M.serialPartner path r) ≠ .bottom := by
        simpa only [rSide] using Ne.symm rSerial.2.1
      have second : M.portSide (M.serialPartner path s) ≠ .bottom := by
        simpa only [sSide] using Ne.symm sSerial.2.1
      cases firstSide : M.portSide (M.serialPartner path r) with
      | bottom => exact False.elim (first firstSide)
      | top =>
          cases secondSide : M.portSide (M.serialPartner path s) with
          | bottom => exact False.elim (second secondSide)
          | top => rfl
    have equalPorts := M.port_eq_of_same_atom_side_line path acyclic topOwners topSides
      (congrArg M.lineOfEdge equalEdges)
    exact M.serialPartner_injective path acyclic equalPorts
  have total := M.degreeIn_add_card_fixedPortsIn top bottom st.remaining p
  omega

end Boltzmann.HardSphere
