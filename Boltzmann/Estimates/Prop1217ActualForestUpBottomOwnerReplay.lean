module

public import Boltzmann.Estimates.Prop1217ActualForestUpOOwnerDegree
public import Boltzmann.Estimates.Prop1217ActualFixedForestUpReplay
public import Boltzmann.Estimates.Prop1217ActualRetainedBottomSegment

/-!
# The actual owner of a retained original bottom end in forest UP

A first cut on an end's segment need not contain the original end owner.
If that cut leaves the owner alive, the directed end geometry puts the
owner in the strict focus. This persists until its own cut. The same raw
forest execution therefore gives degree at least three at that own cut.
The literal native port and atom decoders transport this fact to the
original recorded tally, without choosing another UP execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

private theorem bottomOwner_above_of_segment
    {M : RawIncidence} (path : M.LinePathWellFormed)
    (p : M.Port) (side : M.portSide p = .bottom)
    (free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    {b : M.Atom} (member : b ∈ M.segmentAtoms (M.portEdge p))
    (different : b ≠ M.portAtom p) :
    ∃ q : M.Port, M.portAtom q = M.portAtom p ∧ M.portSide q = .top ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) ∧ M.SeesAtom q b ∧
      M.Precedes (M.portAtom p) b := by
  rcases M.seesAtom_or_serial_of_bottom path side member different with seen |
    ⟨q, owner, top, same, seen⟩
  · exact False.elim (M.not_seesAtom_of_nonemptyEnd path free b seen)
  · exact ⟨q, owner, top, same, seen, by
      simpa only [owner] using
        M.precedes_of_ovParent path (M.ovParent_of_seesAtom_top top seen)⟩

private theorem bottomOwner_strict_of_below_highest
    {M : RawIncidence} (acyclic : M.ParentAcyclic)
    {st : UpState M} (invariant : M.UpInvariant st)
    {a m : M.Atom} (highest : M.IsHighestIn st.focus m)
    (alive : a ∈ st.remaining) (below : M.Precedes a m) :
    a ∈ st.focus \ st.anchor := by
  obtain ⟨root, anchor, focus⟩ : ∃ root : M.Atom, st.anchor = {root} ∧
      st.focus = M.descendantsIn st.remaining root := by
    rcases invariant.anchor_spec with ⟨_, empty⟩ | phase
    · exact False.elim (Finset.notMem_empty m (empty ▸ highest.1))
    · exact phase
  obtain ⟨member, different⟩ := M.mem_descendantsIn_of_precedes acyclic
    (focus ▸ highest.1) below alive
  refine Finset.mem_sdiff.mpr ⟨focus.symm ▸ member, ?_⟩
  simpa only [anchor, Finset.mem_singleton] using different

/-- A cut breaking the original end's segment puts an unpaid owner into
the strict focus. The outside-focus partner uses its actual live-direction
law; it is not assumed to lie in the highest atom's descendant set. -/
private theorem bottomOwner_strict_after_first_break
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (forest : M.IsForestIn hbond Finset.univ)
    (noTop : M.NoCTopFixedEnd)
    {st next : UpState M} {A : Finset M.Atom}
    (run : M.UpRun M.initialUpState st) (step : M.UpStep st A next)
    (p : M.Port) (side : M.portSide p = .bottom)
    (free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    (nonfixed : ∀ q : M.Port, M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
      M.edgeForm (M.portEdge q) ≠ .nonemptyEnd .fixed)
    (intact : M.SegmentIntact st.remaining (M.portEdge p))
    (alive : M.portAtom p ∈ next.remaining)
    (b : M.Atom) (inCut : b ∈ A) (onSegment : b ∈ M.segmentAtoms (M.portEdge p)) :
    M.portAtom p ∈ next.focus \ next.anchor := by
  obtain ⟨invariant, mono⟩ := M.upRun_invariants path acyclic regular top bottom run
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)
  have beforeAlive : M.portAtom p ∈ st.remaining := step.remaining_subset alive
  have notCut : M.portAtom p ∉ A := by
    rw [step.remaining_eq_sdiff] at alive
    exact (Finset.mem_sdiff.mp alive).2
  have different : b ≠ M.portAtom p := fun equal => notCut (equal ▸ inCut)
  let e : M.BottomEnd := ⟨M.portEdge p,
    (M.isBottomEnd_iff _).mpr ⟨(M.mem_endEdges _).mpr (Or.inl free),
      Or.inr ⟨p, (M.mem_portsOfEdge _ _).mpr rfl, side⟩⟩⟩
  have degree : 3 ≤ M.degreeIn st.remaining b :=
    q1217_up_forest_bottom_segment_degree path acyclic regular top bottom noTwo hbond
      forest noTop run e (by
        change M.edgeForm (M.portEdge p) ≠ .emptyEnd
        rw [free]
        intro impossible
        cases impossible) nonfixed intact onSegment
  have afterStrict (strict : M.portAtom p ∈ st.focus \ st.anchor)
      (nextFocus : next.focus = st.focus \ A) (nextAnchor : next.anchor = st.anchor) :
      M.portAtom p ∈ next.focus \ next.anchor := by
    rw [nextFocus, nextAnchor]
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp strict).1, notCut⟩,
        (Finset.mem_sdiff.mp strict).2⟩
  cases step with
  | @degTwo n _ _ two =>
      have same : b = n := Finset.mem_singleton.mp inCut
      rw [same, two] at degree
      omega
  | chooseDegThree _ _ _ => exact False.elim (Finset.notMem_empty b inCut)
  | chooseAny _ _ _ _ => exact False.elim (Finset.notMem_empty b inCut)
  | @cutSingle m highest _ =>
      have same : b = m := Finset.mem_singleton.mp inCut
      obtain ⟨_q, _owner, _top, _same, _seen, below⟩ :=
        bottomOwner_above_of_segment path p side free onSegment different
      have strict := bottomOwner_strict_of_below_highest acyclic invariant highest beforeAlive
        (same ▸ below)
      exact afterStrict strict (by rw [Finset.sdiff_singleton_eq_erase]) rfl
  | @cutPair m k highest _ kept _differentPair partnerDegree adjacent =>
      have highestDifferent : m ≠ M.portAtom p := by
        intro equal
        exact notCut (by simp [equal])
      have resultOfHighest (member : m ∈ M.segmentAtoms (M.portEdge p)) :
          M.portAtom p ∈ st.focus \ st.anchor := by
        obtain ⟨_q, _owner, _top, _same, _seen, below⟩ :=
          bottomOwner_above_of_segment path p side free member highestDifferent
        exact bottomOwner_strict_of_below_highest acyclic invariant highest beforeAlive below
      have strict : M.portAtom p ∈ st.focus \ st.anchor := by
        rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using inCut :
            b = m ∨ b = k) with same | same
        · exact resultOfHighest (same ▸ onSegment)
        · subst b
          obtain ⟨q, owner, qSide, samePort, seen, below⟩ :=
            bottomOwner_above_of_segment path p side free onSegment different
          rcases adjacent with parentPartner | parentHighest
          · have outside : k ∉ st.focus := by
              intro member
              exact highest.2 k member
                (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parentPartner))
            have outsideStrict : k ∈ st.remaining \ (st.focus \ st.anchor) :=
              Finset.mem_sdiff.mpr ⟨kept, fun member =>
                outside (Finset.mem_sdiff.mp member).1⟩
            have noFixedTop : M.atomKind k = .C → ∀ r : M.Port,
                M.portAtom r = k → M.portSide r = .top →
                M.portForm st.remaining r ≠ .nonemptyEnd .fixed := by
              intro kind r rOwner rSide
              exact mono.2 r (rOwner ▸ outsideStrict) (rOwner ▸ kind) rSide
            have qIntact := (M.segmentIntact_congr st.remaining samePort).mp intact
            have highestOnSegment := M.mem_segmentAtoms_of_two_ovChildIn path regular top bottom
              kept partnerDegree noFixedTop owner qSide qIntact seen different parentPartner
            rw [← M.segmentAtoms_congr samePort] at highestOnSegment
            exact resultOfHighest highestOnSegment
          · have belowHighest : M.Precedes (M.portAtom p) m := Relation.TransGen.trans
              (M.precedes_of_ovParent path (M.ovParent_of_ovParentIn parentHighest)) below
            exact bottomOwner_strict_of_below_highest acyclic invariant highest beforeAlive belowHighest
      exact afterStrict strict rfl rfl

private theorem bottomOwner_broken_strict_step
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (forest : M.IsForestIn hbond Finset.univ)
    (noTop : M.NoCTopFixedEnd) (p : M.Port) (side : M.portSide p = .bottom)
    (free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    (nonfixed : ∀ q : M.Port, M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
      M.edgeForm (M.portEdge q) ≠ .nonemptyEnd .fixed)
    {st next : UpState M} {A : Finset M.Atom}
    (run : M.UpRun M.initialUpState st) (step : M.UpStep st A next)
    (previous : M.portAtom p ∈ st.remaining →
      ¬ M.SegmentIntact st.remaining (M.portEdge p) → M.portAtom p ∈ st.focus \ st.anchor)
    (alive : M.portAtom p ∈ next.remaining)
    (broken : ¬ M.SegmentIntact next.remaining (M.portEdge p)) :
    M.portAtom p ∈ next.focus \ next.anchor := by
  by_cases intact : M.SegmentIntact st.remaining (M.portEdge p)
  · obtain ⟨b, member, removed⟩ := M.exists_removed_atom_of_not_segmentIntact broken
    have inCut := M.mem_cut_of_mem_sdiff step (intact member) removed
    exact bottomOwner_strict_after_first_break path acyclic regular top bottom noTwo hbond forest
      noTop run step p side free nonfixed intact alive b inCut member
  · have strict := previous (step.remaining_subset alive) intact
    obtain ⟨focus, notAnchor⟩ := Finset.mem_sdiff.mp strict
    have notCut : M.portAtom p ∉ A := by
      rw [step.remaining_eq_sdiff] at alive
      exact (Finset.mem_sdiff.mp alive).2
    cases step with
    | degTwo empty _ _ => exact False.elim (Finset.notMem_empty _ (empty ▸ focus))
    | chooseDegThree empty _ _ => exact False.elim (Finset.notMem_empty _ (empty ▸ focus))
    | chooseAny empty _ _ _ => exact False.elim (Finset.notMem_empty _ (empty ▸ focus))
    | cutSingle _ _ =>
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨fun equal => notCut (by simp [equal]), focus⟩, notAnchor⟩
    | cutPair _ _ _ _ _ _ =>
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨focus, notCut⟩, notAnchor⟩

private theorem bottomOwner_broken_strict_run
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (forest : M.IsForestIn hbond Finset.univ)
    (noTop : M.NoCTopFixedEnd) (p : M.Port) (side : M.portSide p = .bottom)
    (free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    (nonfixed : ∀ q : M.Port, M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
      M.edgeForm (M.portEdge q) ≠ .nonemptyEnd .fixed)
    {start fin : UpState M} (run : M.UpRun start fin) :
    M.UpRun M.initialUpState start →
    (M.portAtom p ∈ start.remaining → ¬ M.SegmentIntact start.remaining (M.portEdge p) →
      M.portAtom p ∈ start.focus \ start.anchor) →
    M.portAtom p ∈ fin.remaining → ¬ M.SegmentIntact fin.remaining (M.portEdge p) →
      M.portAtom p ∈ fin.focus \ fin.anchor := by
  induction run with
  | nil _ => intro _ previous; exact previous
  | @cons st next fin A step _ ih =>
      intro rawPrefix previous
      exact ih (M.p1210_upRun_trans rawPrefix (M.p1210_upRun_of_step step))
        (bottomOwner_broken_strict_step path acyclic regular top bottom noTwo hbond forest
          noTop p side free nonfixed rawPrefix step previous)

private theorem bottomOwner_degree
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (forest : M.IsForestIn hbond Finset.univ)
    (noTop : M.NoCTopFixedEnd) (p : M.Port) (side : M.portSide p = .bottom)
    (free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    (nonfixed : ∀ q : M.Port, M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
      M.edgeForm (M.portEdge q) ≠ .nonemptyEnd .fixed)
    {st : UpState M} (run : M.UpRun M.initialUpState st)
    (alive : M.portAtom p ∈ st.remaining) : 3 ≤ M.degreeIn st.remaining (M.portAtom p) := by
  by_cases intact : M.SegmentIntact st.remaining (M.portEdge p)
  · let e : M.BottomEnd := ⟨M.portEdge p,
      (M.isBottomEnd_iff _).mpr ⟨(M.mem_endEdges _).mpr (Or.inl free),
        Or.inr ⟨p, (M.mem_portsOfEdge _ _).mpr rfl, side⟩⟩⟩
    exact q1217_up_forest_bottom_segment_degree path acyclic regular top bottom noTwo hbond
      forest noTop run e (by
        change M.edgeForm (M.portEdge p) ≠ .emptyEnd
        rw [free]
        intro impossible
        cases impossible) nonfixed intact
      (M.portAtom_mem_segmentAtoms p)
  · have initial : M.portAtom p ∈ M.initialUpState.remaining →
        ¬ M.SegmentIntact M.initialUpState.remaining (M.portEdge p) →
        M.portAtom p ∈ M.initialUpState.focus \ M.initialUpState.anchor := by
      intro _ broken
      exact False.elim (broken (M.segmentIntact_univ _))
    have strict := bottomOwner_broken_strict_run path acyclic regular top bottom noTwo hbond
      forest noTop p side free nonfixed run (UpRun.nil _) initial alive intact
    cases kind : M.atomKind (M.portAtom p) with
    | C =>
        exact q1217_up_forest_strict_focus_C_degree path acyclic regular top bottom noTwo
          hbond forest noTop run strict kind
    | O =>
        exact q1217_up_forest_strict_focus_O_degree path acyclic regular top bottom noTwo
          hbond forest noTop run strict kind

private theorem bottomOwner_step_occurs {M : RawIncidence} {start fin : UpState M}
    {steps : List (UpState M × Finset M.Atom)} (trace : M.ToyUpRun start steps fin)
    (entry : UpState M × Finset M.Atom) (member : entry ∈ steps) :
    ∃ next, M.UpRun start entry.1 ∧ M.UpStep entry.1 entry.2 next := by
  induction trace with
  | nil _ => exact False.elim (List.not_mem_nil member)
  | cons step _ ih =>
      rcases List.mem_cons.mp member with equal | later
      · subst entry
        exact ⟨_, UpRun.nil _, step⟩
      · obtain ⟨next, runBefore, cut⟩ := ih later
        exact ⟨next, UpRun.cons step runBefore, cut⟩

private theorem bottomOwner_tally_degree
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (noTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) (forest : M.IsForestIn hbond Finset.univ)
    (noTop : M.NoCTopFixedEnd)
    {steps : List (UpState M × Finset M.Atom)} {fin : UpState M}
    (trace : M.ToyUpRun M.initialUpState steps fin) (T : M.proposition1217Tally)
    (recorded : T.steps = M.proposition1218UpCutSteps steps)
    (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
    (p : M.Port) (side : M.portSide p = .bottom)
    (free : M.edgeForm (M.portEdge p) = .nonemptyEnd .free)
    (nonfixed : ∀ q : M.Port, M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) →
      M.edgeForm (M.portEdge q) ≠ .nonemptyEnd .fixed)
    (owned : M.portAtom p ∈ sa.2) : 3 ≤ M.degreeIn sa.1 (M.portAtom p) := by
  rw [recorded, proposition1218UpCutSteps] at member
  obtain ⟨entry, filtered, equal⟩ := List.mem_map.mp member
  have actual := (List.mem_filter.mp filtered).1
  obtain ⟨next, runBefore, step⟩ := bottomOwner_step_occurs trace entry actual
  subst sa
  have invariant := (M.upRun_invariants path acyclic regular top bottom runBefore
    M.p1210_upInvariant_initialUpState (M.monoProperty_initialUpState noTop)).1
  have alive : M.portAtom p ∈ entry.1.remaining := step.cut_subset invariant owned
  exact bottomOwner_degree path acyclic regular top bottom noTwo hbond forest noTop p side
    free nonfixed runBefore alive

private theorem bottomOwner_port_edge_reader (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    let cut := OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
    let F := generalCutOutputData data wf Sᶜ false
    let R := generalCutOutputRealization data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p : F.incidence.Port,
      (R.edgeEquiv.symm (F.incidence.portEdge p)).val = cut.portEdge (ports p).val := by
  intro cut F R ports p
  change (R.edgeEquiv.symm (F.incidence.portEdge p)).val = (R.portEquiv.symm p).edge.val
  apply congrArg Subtype.val
  apply R.edgeEquiv.injective
  rw [Equiv.apply_symm_apply, ← R.portEdge_map]
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem bottomOwner_same_segment_reflect
    (data : MoleculeData) (wf : data.WellFormed) (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p q : F.incidence.Port,
      F.incidence.SameMaximalOvSegment (F.incidence.portEdge p) (F.incidence.portEdge q) →
      data.incidence.SameMaximalOvSegment (data.incidence.portEdge (ports p).val)
        (data.incidence.portEdge (ports q).val) := by
  intro F ports p q same
  let R := generalCutOutputRealization data wf Sᶜ false
  have raw := R.sameMaximalOvSegment_reflect same
  rw [bottomOwner_port_edge_reader data wf S p, bottomOwner_port_edge_reader data wf S q] at raw
  have classes := ActualCutClassReflection.originalClass_eq_of_same
    wf.linePathWellFormed wf.parentAcyclic Sᶜ raw
  rw [ActualCutClassReflection.originalClass_port,
    ActualCutClassReflection.originalClass_port] at classes
  exact (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp (congrArg Subtype.val classes)

/-- Preserve the actual bottom port as well as its segment: its owner is
the atom that must pay the original mark. -/
private theorem bottomOwner_native_port
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.incidence.IsFull) (S : Finset data.incidence.Atom)
    (e : data.incidence.BottomEnd) (nonempty : data.incidence.edgeForm e.val ≠ .emptyEnd)
    (intact : data.incidence.SegmentIntact S e.val)
    (p : data.incidence.Port) (edge : data.incidence.portEdge p = e.val) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    ∃ q : F.incidence.Port,
      (atoms (F.incidence.portAtom q)).val = data.incidence.portAtom p ∧
      F.incidence.portSide q = .bottom ∧
      F.incidence.edgeForm (F.incidence.portEdge q) = .nonemptyEnd .free ∧
      ∀ r : F.incidence.Port, F.incidence.SameMaximalOvSegment (F.incidence.portEdge q)
        (F.incidence.portEdge r) → F.incidence.edgeForm (F.incidence.portEdge r) ≠ .nonemptyEnd .fixed := by
  intro F atoms
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  have originalFree : M.edgeForm e.val = .nonemptyEnd .free := by
    obtain ⟨form, _⟩ := (M.isBottomEnd_iff e.val).mp e.property
    rcases (M.mem_endEdges e.val).mp form with free | fixed | empty
    · exact free
    · exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) e.val fixed)
    · exact False.elim (nonempty empty)
  have pSide : M.portSide p = .bottom := by
    obtain ⟨_, empty | ⟨r, member, side⟩⟩ := (M.isBottomEnd_iff e.val).mp e.property
    · exact False.elim (nonempty empty)
    have same := M.nonemptyEnd_unique_port wf.linePathWellFormed originalFree
      edge ((M.mem_portsOfEdge e.val r).mp member)
    exact (congrArg M.portSide same).trans side
  have ownerIn : M.portAtom p ∈ S := intact (edge ▸ M.portAtom_mem_segmentAtoms p)
  have selected : decide (M.portAtom p ∈ Sᶜ) = false := by
    simp only [Finset.mem_compl, ownerIn, not_true_eq_false, decide_false]
  let q := ports.symm ⟨p, selected⟩
  have decoded : (ports q).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
  have qIntact : M.SegmentIntact S (M.portEdge (ports q).val) := by rwa [decoded, edge]
  obtain ⟨corr, _, form, _, sameIntact, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  obtain ⟨_, owners, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  refine ⟨q, (owners q).symm.trans (congrArg M.portAtom decoded),
    (sides q).trans ((congrArg M.portSide decoded).trans pSide), ?_, ?_⟩
  · rw [form q, sameIntact q qIntact, M.portForm_of_intact qIntact, decoded, edge]
    exact originalFree
  · intro r same
    have originalSame := bottomOwner_same_segment_reflect data wf S q r same
    have rIntact := (M.segmentIntact_congr S originalSame).mp qIntact
    rw [form r, sameIntact r rIntact, M.portForm_of_intact rIntact]
    exact (M.isFull_iff_no_fixedEnd.mp full) _

private theorem bottomOwner_original_tally_degree
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (full : data.incidence.IsFull) (S : Finset data.incidence.Atom) :
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ (steps : List (UpState F.incidence × Finset F.incidence.Atom)) (fin : UpState F.incidence)
      (nativeT : F.incidence.proposition1217Tally) (T : data.incidence.proposition1217Tally),
      F.incidence.ToyUpRun F.incidence.initialUpState steps fin →
      nativeT.steps = F.incidence.proposition1218UpCutSteps steps →
      F.incidence.NoTwoOvSegments →
      F.incidence.IsForestIn (generalCutOutputData_wellFormed data wf Sᶜ false).linePathWellFormed.bondOrientation
        Finset.univ → F.incidence.NoCTopFixedEnd →
      T.steps = nativeT.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) →
      ∀ sa ∈ T.steps, ∀ e : data.incidence.BottomEnd,
        data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact S e.val →
        ∀ p : data.incidence.Port, data.incidence.portEdge p = e.val → data.incidence.portAtom p ∈ sa.2 →
          3 ≤ data.incidence.degreeIn sa.1 (data.incidence.portAtom p) := by
  intro F atoms decode steps fin nativeT T trace recorded noTwo forest noTop mapped sa member e nonempty intact p edge owned
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  have regularF := generalCutOutputData_isRegular data wf Sᶜ regular false
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  have selected (a : F.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have imageMember (V : Finset F.incidence.Atom) (a : F.incidence.Atom) :
      decode a ∈ V.image decode ↔ a ∈ V := by
    constructor
    · rintro member
      obtain ⟨b, inV, same⟩ := Finset.mem_image.mp member
      exact injective same ▸ inV
    · intro member
      exact Finset.mem_image.mpr ⟨a, member, rfl⟩
  have nativeState (V : Finset F.incidence.Atom) :
      (Finset.univ.filter (fun a => decode a ∉ S \ V.image decode)) = V := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      selected a, true_and, imageMember, not_not]
  have originalState (V : Finset F.incidence.Atom) : S \ (S \ V.image decode) = V.image decode := by
    apply Finset.sdiff_sdiff_eq_self
    intro a member
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp member
    exact selected b
  rw [mapped] at member
  obtain ⟨native, nativeMember, same⟩ := List.mem_map.mp member
  subst sa
  obtain ⟨q, owner, side, free, nonfixed⟩ := bottomOwner_native_port data wf regular full S e nonempty intact p edge
  have qOwned : F.incidence.portAtom q ∈ native.2 := by
    apply (imageMember native.2 (F.incidence.portAtom q)).mp
    change (atoms (F.incidence.portAtom q)).val ∈ native.2.image decode
    rw [owner]
    exact owned
  have degree := bottomOwner_tally_degree wfF.linePathWellFormed wfF.parentAcyclic regularF
    wfF.atomsHaveTwoTopPorts wfF.atomsHaveTwoBottomPorts noTwo wfF.linePathWellFormed.bondOrientation
    forest noTop trace nativeT recorded native nativeMember q side free nonfixed qOwned
  have ownerAlive : F.incidence.portAtom q ∈ native.1 := nativeT.piece_subset native nativeMember qOwned
  have survives : decode (F.incidence.portAtom q) ∉ S \ native.1.image decode := by
    simp only [Finset.mem_sdiff, selected, true_and, imageMember, not_not, ownerAlive]
  have decodedDegree := p1218_actual_fixed_degree_sdiff data wf regular S (S \ native.1.image decode)
    (F.incidence.portAtom q) survives
  rw [nativeState, originalState, owner] at decodedDegree
  exact decodedDegree ▸ degree

/-- One actual native forest replay retains its raw execution and the
literal original tally. Each retained nonempty bottom end is paid at its
own owner, whose degree at that same cut is at least three. EMPTY ends are
kept outside this statement and require their separate allocation ledger. -/
theorem q1217_actual_fixed_forest_bottom_owner_replay
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed) (S : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn hbond S)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn S S) :
    let fixed := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let decode := fun a : fixed.incidence.Atom => (atoms a).val
    ∃ (steps : List (UpState fixed.incidence × Finset fixed.incidence.Atom))
        (fin : UpState fixed.incidence) (nativeT : fixed.incidence.proposition1217Tally)
        (T : data.incidence.proposition1217Tally),
      fixed.incidence.ToyUpRun fixed.incidence.initialUpState steps fin ∧ fin.remaining = ∅ ∧
      nativeT.start = Finset.univ ∧ nativeT.steps = fixed.incidence.proposition1218UpCutSteps steps ∧
      nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
      T.start = S ∧ T.steps = nativeT.steps.map (fun sa => (sa.1.image decode, sa.2.image decode)) ∧
      T.fourCount = nativeT.fourCount ∧ T.thirtyThreeBCount = 0 ∧ T.fortyFourCount = 0 ∧
      T.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ S)).card ∧
      (∀ sa ∈ T.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ nativeT.steps, ∀ e : fixed.incidence.BottomEnd,
        fixed.incidence.edgeForm e.val ≠ .emptyEnd →
        (∀ p : fixed.incidence.Port, fixed.incidence.SameMaximalOvSegment e.val (fixed.incidence.portEdge p) →
          fixed.incidence.edgeForm (fixed.incidence.portEdge p) ≠ .nonemptyEnd .fixed) →
        fixed.incidence.SegmentIntact sa.1 e.val → (sa.2 ∩ fixed.incidence.segmentAtoms e.val).Nonempty →
        fixed.incidence.PieceIsThree sa.1 sa.2 ∨ fixed.incidence.PieceIsFour sa.1 sa.2 ∨
          fixed.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      ∀ sa ∈ T.steps, ∀ e : data.incidence.BottomEnd,
        data.incidence.edgeForm e.val ≠ .emptyEnd → data.incidence.SegmentIntact S e.val →
        ∀ p : data.incidence.Port, data.incidence.portEdge p = e.val → data.incidence.portAtom p ∈ sa.2 →
          3 ≤ data.incidence.degreeIn sa.1 (data.incidence.portAtom p) ∧
            (data.incidence.PieceIsThree sa.1 sa.2 ∨ data.incidence.PieceIsFour sa.1 sa.2 ∨
              data.incidence.PieceIsThirtyThreeA sa.1 sa.2) := by
  intro fixed atoms decode
  obtain ⟨steps, fin, nativeT, T, trace, terminal, start, recorded, noB, no44,
    originalStart, mapped, four, originalNoB, originalNo44, fourBound, shapes, firstShapes⟩ :=
    q1217_actual_fixed_forest_up_replay data wf regular noTwo hbond S forest sourceNoTop
  let wfF := generalCutOutputData_wellFormed data wf Sᶜ false
  have noTwoF := p1218_actual_output_noTwoOvSegments data wf noTwo Sᶜ false
  have selected (a : fixed.incidence.Atom) : decode a ∈ S := by simpa using (atoms a).property
  have whole : (Finset.univ.filter (fun a : fixed.incidence.Atom => decode a ∈ S)) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, selected]
  have forestF : fixed.incidence.IsForestIn wfF.linePathWellFormed.bondOrientation Finset.univ := by
    have inherited := p1218_actual_fixed_forest data wf regular hbond S S forest
    change fixed.incidence.IsForestIn wfF.linePathWellFormed.bondOrientation
      (Finset.univ.filter (fun a => decode a ∈ S)) at inherited
    rwa [whole] at inherited
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  obtain ⟨corr, owner, form, sameC, _, _, _, _⟩ :=
    p1218_stageFour_fixed_state_port_correspondence data wf regular S
  obtain ⟨kind, literalOwner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf Sᶜ false
  have noTopF : fixed.incidence.NoCTopFixedEnd := by
    intro p pKind pSide isFixed
    have literalKind : data.incidence.atomKind (data.incidence.portAtom (ports p).val) = .C := by
      rw [literalOwner, ← kind]
      exact pKind
    have originalKind : data.incidence.atomKind (data.incidence.portAtom (corr p).val) = .C := by
      rw [owner, ← kind]
      exact pKind
    have originalSide : data.incidence.portSide (corr p).val = .top :=
      (sameC p literalKind).2.symm.trans pSide
    exact sourceNoTop (corr p).val (corr p).property originalKind originalSide
      ((form p).symm.trans isFixed)
  refine ⟨steps, fin, nativeT, T, trace, terminal, start, recorded, noB, no44,
    originalStart, mapped, four, originalNoB, originalNo44, fourBound, shapes, firstShapes, ?_⟩
  intro sa member e nonempty intact p edge owned
  have degree := bottomOwner_original_tally_degree data wf regular full S steps fin nativeT T
    trace recorded noTwoF forestF noTopF mapped sa member e nonempty intact p edge owned
  refine ⟨degree, ?_⟩
  rcases shapes sa member with two | three | four | pair
  · obtain ⟨n, singleton, twoAt⟩ := two
    have same : data.incidence.portAtom p = n := Finset.mem_singleton.mp (singleton ▸ owned)
    have twoDegree := twoAt.1
    have inCut : n ∈ sa.2 := singleton.symm ▸ Finset.mem_singleton_self n
    rw [data.incidence.pieceDegree_eq_degreeIn wf.linePathWellFormed regular inCut] at twoDegree
    rw [same, twoDegree] at degree
    omega
  · exact Or.inl three
  · exact Or.inr (Or.inl four)
  · exact Or.inr (Or.inr pair)

end Boltzmann.HardSphere
