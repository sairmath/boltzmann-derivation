module

public import Boltzmann.Molecule.Section14FixedTopSpineFixedPortsProof
public import Boltzmann.Molecule.Section14FixedTopSpineLeafKinds
public import Boltzmann.Molecule.Section14TerminalPortPhase
public import Boltzmann.Molecule.Section14TerminalPortLift
public import Boltzmann.Molecule.ActualThreeOriginalAtomReadback
public import Boltzmann.Molecule.ActualTerminalClassReflection
public import Boltzmann.Molecule.Definition818ActualTerminalFixedOrigin
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases
public import Boltzmann.Molecule.Cutting.RunDecomposition
public import Boltzmann.Molecule.Cutting.Prop122Three
public import Boltzmann.Molecule.Cutting.CutDirection

/-!
# Ports and classes of the far `{33A}` pair of a tally spine (node B5r, H1)

Locked arXiv:2408.07818v3, Definition 8.2 (printed p. 68), Definition 8.3(2) (printed
pp. 68--70), Definition 8.12 (printed pp. 71--72), Definition 8.16 (printed p. 74),
Section 14.3 Point 5 (printed pp. 176--177).

Combinatorial facts used to place the far `{33A}` pair bound on the tally sided spine:

* `eq_portAtom_of_mem_segmentAtoms_fixedEnd`: in a regular molecule the maximal ov-segment of an
  original fixed end carries no other atom (Definition 8.2);
* `exists_fixedPortRHS_of_portForm_fixed`: a port carrying a fixed end in a cut state `S`
  (Definition 8.3(2b)) has, in its maximal ov-segment and at its atom, a port satisfying the
  fixed-port condition of F3 (`FixedPortRHS`) for the atoms cut before, `univ \ S`;
* `portForm_fixed_of_subset`: in a regular molecule a fixed end of a state stays fixed in every
  smaller state containing its atom;
* `exists_portForm_fixed_of_broken`: a broken maximal ov-segment carries a fixed end at each of
  its surviving atoms;
* `not_sameClass_of_intact`: a class intact in `S` through two atoms is not the class of a fixed
  end of `S`;
* `sourceEdge_portEdge_sameClass`: the original coordinate read by a terminal edge lies in the
  maximal ov-segment of the original port it decodes to;
* `exists_port_of_ne_emptyEnd`, `takeWhile_ne_eq_take_idxOf`: bookkeeping.

No law and no estimate is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14SingleAtomLeafFactory

open Classical
open Section14FixedTopSpineFixedPortsProof

noncomputable section

section Incidence

variable {M : RawIncidence}

private theorem side_eq_of_ne_of_ne {s t u : Side} (hs : s ≠ u) (ht : t ≠ u) : s = t := by
  cases s <;> cases t <;> cases u <;> simp_all

/-- **Definition 8.2.** In a regular molecule, the maximal ov-segment of an original fixed end
carries only the end's atom. -/
theorem eq_portAtom_of_mem_segmentAtoms_fixedEnd (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) (regular : M.IsRegular) {q : M.Port}
    (fixedForm : M.edgeForm (M.portEdge q) = .nonemptyEnd .fixed) {b : M.Atom}
    (member : b ∈ M.segmentAtoms (M.portEdge q)) : b = M.portAtom q := by
  by_contra different
  have blind : ∀ p' : M.Port, M.portAtom p' = M.portAtom q → M.portSide p' ≠ M.portSide q →
      M.SameMaximalOvSegment (M.portEdge q) (M.portEdge p') → ¬ M.SeesAtom p' b := by
    intro p' atom side same sees
    cases kind : M.atomKind (M.portAtom q) with
    | C =>
        cases hq : M.portSide q with
        | bottom =>
            have hp' : M.portSide p' = .top := by
              cases h : M.portSide p' with
              | bottom => exact absurd (h.trans hq.symm) side
              | top => rfl
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic atom.symm kind hq hp' same
        | top =>
            have hp' : M.portSide p' = .bottom := by
              cases h : M.portSide p' with
              | bottom => rfl
              | top => exact absurd (h.trans hq.symm) side
            exact M.not_both_sides_on_segment_of_cAtom hpath hacyclic atom
              (by rw [atom]; exact kind) hp' hq (M.sameMaximalOvSegment_symm same)
    | O =>
        obtain ⟨r, serial, free⟩ := M.isRegularIn hpath regular Finset.univ q (Finset.mem_univ _)
          kind (by rw [M.portForm_univ]; exact fixedForm)
        rw [M.portForm_univ] at free
        have equal : p' = r := M.port_eq_of_same_atom_side_line hpath hacyclic
          (atom.trans serial.1) (side_eq_of_ne_of_ne side (fun h => serial.2.1 h.symm))
          ((M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm.trans serial.2.2)
        rw [equal] at sees
        exact M.not_seesAtom_of_nonemptyEnd hpath free b sees
  cases side : M.portSide q with
  | bottom =>
      rcases M.seesAtom_or_serial_of_bottom hpath side member different with sees |
        ⟨p', atom, top, same, sees⟩
      · exact M.not_seesAtom_of_nonemptyEnd hpath fixedForm b sees
      · exact blind p' atom (by rw [top, side]; exact fun h => Side.noConfusion h) same sees
  | top =>
      rcases M.seesAtom_or_serial_of_top hpath hacyclic side member different with sees |
        ⟨p', atom, bottom, same, sees⟩
      · exact M.not_seesAtom_of_nonemptyEnd hpath fixedForm b sees
      · exact blind p' atom (by rw [bottom, side]; exact fun h => Side.noConfusion h) same sees

/-- **A fixed end of a cut state is seen by the leaf of its atom.** A port carrying a fixed end
in the state `S` (Definition 8.3(2b)) has, at its atom and in its maximal ov-segment, a port
satisfying F3's fixed-port condition for the atoms cut before, `univ \ S`. -/
theorem exists_fixedPortRHS_of_portForm_fixed (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {S : Finset M.Atom} {q : M.Port} (inside : M.portAtom q ∈ S)
    (fixedForm : M.portForm S q = .nonemptyEnd .fixed) :
    ∃ q' : M.Port, M.portAtom q' = M.portAtom q ∧
      M.SameMaximalOvSegment (M.portEdge q) (M.portEdge q') ∧
      FixedPortRHS M (Finset.univ \ S) q' := by
  by_cases intact : M.SegmentIntact S (M.portEdge q)
  · rw [M.portForm_of_intact intact] at fixedForm
    exact ⟨q, rfl, M.sameMaximalOvSegment_refl _, Or.inr fixedForm⟩
  · obtain ⟨b, member, outside⟩ : ∃ b ∈ M.segmentAtoms (M.portEdge q), b ∉ S :=
      Finset.not_subset.mp intact
    have different : b ≠ M.portAtom q := fun same => outside (same ▸ inside)
    have cut : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, outside⟩
    cases kind : M.atomKind (M.portAtom q) with
    | C =>
        have sees : M.SeesAtom q b := by
          cases side : M.portSide q with
          | bottom => exact M.seesAtom_of_cAtom_bottom hpath side kind member different
          | top => exact M.seesAtom_of_cAtom_top hpath side kind member different
        refine ⟨q, rfl, M.sameMaximalOvSegment_refl _, Or.inl ⟨⟨b, cut, different, sees⟩, ?_⟩⟩
        rintro ⟨kindO, _⟩
        rw [kind] at kindO
        exact AtomKind.noConfusion kindO
    | O =>
        have bottom : M.portSide q = .bottom := by
          cases side : M.portSide q with
          | bottom => rfl
          | top =>
              rw [M.portForm_of_broken_oAtom_top intact kind side] at fixedForm
              exact absurd (EdgeForm.nonemptyEnd.inj fixedForm) (fun h => EndStatus.noConfusion h)
        by_cases seesQ : M.Section14SeesCut (Finset.univ \ S) q
        · refine ⟨q, rfl, M.sameMaximalOvSegment_refl _, Or.inl ⟨seesQ, ?_⟩⟩
          rintro ⟨_, top, _⟩
          rw [bottom] at top
          exact Side.noConfusion top
        · rcases M.seesAtom_or_serial_of_bottom hpath bottom member different with sees |
            ⟨p', atom, top, same, sees⟩
          · exact absurd ⟨b, cut, different, sees⟩ seesQ
          · refine ⟨p', atom, same, Or.inl ⟨⟨b, cut, by rw [atom]; exact different, sees⟩, ?_⟩⟩
            rintro ⟨_, _, r, serial, seesR⟩
            have rSide : M.portSide r = .bottom := by
              cases h : M.portSide r with
              | bottom => rfl
              | top => exact absurd (top.trans h.symm) serial.2.1
            have equal : r = q := M.port_eq_of_same_atom_side_line hpath hacyclic
              (serial.1.symm.trans atom) (rSide.trans bottom.symm)
              (serial.2.2.symm.trans (M.lineOfEdge_eq_of_sameMaximalOvSegment same).symm)
            exact seesQ (equal ▸ seesR)

/-- In a regular molecule a fixed end of a cut state stays fixed in every smaller state that
keeps its atom. -/
theorem portForm_fixed_of_subset (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) {S T : Finset M.Atom} (sub : T ⊆ S) {q : M.Port}
    (inside : M.portAtom q ∈ T) (fixedForm : M.portForm S q = .nonemptyEnd .fixed) :
    M.portForm T q = .nonemptyEnd .fixed := by
  by_cases intact : M.SegmentIntact S (M.portEdge q)
  · rw [M.portForm_of_intact intact] at fixedForm
    have intactT : M.SegmentIntact T (M.portEdge q) := fun b member => by
      rw [eq_portAtom_of_mem_segmentAtoms_fixedEnd hpath hacyclic regular fixedForm member]
      exact inside
    rw [M.portForm_of_intact intactT]
    exact fixedForm
  · have brokenT : ¬ M.SegmentIntact T (M.portEdge q) := fun h => intact (h.mono sub)
    cases kind : M.atomKind (M.portAtom q) with
    | C => exact M.portForm_of_broken_cAtom brokenT kind
    | O =>
        cases side : M.portSide q with
        | bottom => exact M.portForm_of_broken_oAtom_bottom brokenT kind side
        | top =>
            rw [M.portForm_of_broken_oAtom_top intact kind side] at fixedForm
            exact absurd (EdgeForm.nonemptyEnd.inj fixedForm) (fun h => EndStatus.noConfusion h)

/-- A broken maximal ov-segment carries a fixed end of the state at each of its atoms' ports. -/
theorem exists_portForm_fixed_of_broken (hpath : M.LinePathWellFormed) {S : Finset M.Atom}
    {q : M.Port} (broken : ¬ M.SegmentIntact S (M.portEdge q)) :
    ∃ q' : M.Port, M.portAtom q' = M.portAtom q ∧
      M.SameMaximalOvSegment (M.portEdge q) (M.portEdge q') ∧
      M.portForm S q' = .nonemptyEnd .fixed := by
  cases kind : M.atomKind (M.portAtom q) with
  | C => exact ⟨q, rfl, M.sameMaximalOvSegment_refl _, M.portForm_of_broken_cAtom broken kind⟩
  | O =>
      cases side : M.portSide q with
      | bottom =>
          exact ⟨q, rfl, M.sameMaximalOvSegment_refl _,
            M.portForm_of_broken_oAtom_bottom broken kind side⟩
      | top =>
          obtain ⟨r, serial⟩ := M.exists_serialPartner hpath q
          have same := M.sameMaximalOvSegment_of_serialPortsAt kind serial
          have rBottom : M.portSide r = .bottom := by
            cases h : M.portSide r with
            | bottom => rfl
            | top => exact absurd (side.trans h.symm) serial.2.1
          refine ⟨r, serial.1.symm, same, ?_⟩
          have brokenR : ¬ M.SegmentIntact S (M.portEdge r) := fun h =>
            broken ((M.segmentIntact_congr S same).mpr h)
          exact M.portForm_of_broken_oAtom_bottom brokenR (by rw [← serial.1]; exact kind) rBottom

/-- A class intact in `S` through two different atoms is not the class of a fixed end of the
state `S`. -/
theorem not_sameClass_of_intact (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (regular : M.IsRegular) {S : Finset M.Atom} {p q : M.Port}
    (intact : M.SegmentIntact S (M.portEdge p)) {a b : M.Atom}
    (ha : a ∈ M.segmentAtoms (M.portEdge p)) (hb : b ∈ M.segmentAtoms (M.portEdge p))
    (different : a ≠ b) (fixedForm : M.portForm S q = .nonemptyEnd .fixed) :
    ¬ M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
  intro same
  by_cases intactQ : M.SegmentIntact S (M.portEdge q)
  · rw [M.portForm_of_intact intactQ] at fixedForm
    rw [M.segmentAtoms_congr same] at ha hb
    exact different ((eq_portAtom_of_mem_segmentAtoms_fixedEnd hpath hacyclic regular fixedForm
      ha).trans (eq_portAtom_of_mem_segmentAtoms_fixedEnd hpath hacyclic regular fixedForm hb).symm)
  · exact intactQ ((M.segmentIntact_congr S same).mp intact)

/-- A nonempty edge has a port. -/
theorem exists_port_of_ne_emptyEnd (hpath : M.LinePathWellFormed) {e : M.Edge}
    (nonempty : M.edgeForm e ≠ .emptyEnd) : ∃ p : M.Port, M.portEdge p = e := by
  cases form : M.edgeForm e with
  | bond =>
      obtain ⟨p, member⟩ := Finset.card_pos.mp
        (by rw [hpath.bondOrientation.bottomPort_card e form]; exact Nat.one_pos)
      exact ⟨p, ((M.mem_portsOfEdgeOnSide _ _ _).mp member).1⟩
  | nonemptyEnd status =>
      obtain ⟨p, member⟩ := Finset.card_pos.mp
        (by rw [hpath.nonemptyEndArity e status form]; exact Nat.one_pos)
      exact ⟨p, (M.mem_portsOfEdge e p).mp member⟩
  | emptyEnd => exact absurd form nonempty

end Incidence

/-- `takeWhile (· ≠ a)` is the prefix before the first occurrence of `a`. -/
theorem takeWhile_ne_eq_take_idxOf {α : Type*} [DecidableEq α] (a : α) :
    ∀ l : List α, l.takeWhile (fun b => decide (b ≠ a)) = l.take (l.idxOf a)
  | [] => rfl
  | x :: rest => by
      by_cases same : x = a
      · subst same
        simp only [List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false, List.idxOf_cons_self,
          List.take_zero, Bool.false_eq_true, ↓reduceIte]
      · rw [List.takeWhile_cons, ite_eq_left (by simpa only [ne_eq, decide_eq_true_eq] using same),
          List.idxOf_cons_ne _ same, List.take_succ_cons, takeWhile_ne_eq_take_idxOf a rest]

/-! ## Terminal coordinates and original classes -/

section Terminal

open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ComponentRestrictionConstruction

private theorem realization_portEdge_val {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (R : ComponentRestrictionRealization source target components) (port : target.incidence.Port) :
    (R.edgeEquiv.symm (target.incidence.portEdge port)).val =
      source.incidence.portEdge (R.portEquiv.symm port).val := by
  have same : (R.portEquiv.symm port).edge = R.edgeEquiv.symm (target.incidence.portEdge port) := by
    apply R.edgeEquiv.injective
    rw [← R.portEdge_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← same]
  rfl

private theorem cut_port_class (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (port : (generalCutOutputData data wf selection side).incidence.Port) :
    data.incidence.SameMaximalOvSegment
      (ActualTerminalClassReflection.childOriginalEdge data wf selection side
        ((generalCutOutputData data wf selection side).incidence.portEdge port))
      (data.incidence.portEdge (generalCutOutputPortEquiv data wf selection side port).val) := by
  have read := realization_portEdge_val (generalCutOutputRealization data wf selection side) port
  unfold ActualTerminalClassReflection.childOriginalEdge
  have read' : (generalCutOutputEdgeEquiv data wf selection side
      ((generalCutOutputData data wf selection side).incidence.portEdge port)).val =
      (RawIncidence.OvSegment.GeneralCutLinePath.generalCutIncidence wf.linePathWellFormed
        wf.parentAcyclic selection).portEdge (generalCutOutputPortEquiv data wf selection side port).val :=
    read
  rw [read']
  apply (data.incidence.maximalOvSegmentEdges_eq_iff _ _).mp
  exact congrArg Subtype.val ((ActualCutClassReflection.originalEdge_class _ _ _ _).trans
    (ActualCutClassReflection.originalClass_port _ _ _ _))

/-- **The class of a terminal coordinate.** The original coordinate read by the edge at a
terminal port (`ActualTerminalClassReflection.sourceEdge`) lies in the maximal ov-segment of the
original port that the terminal port decodes to (`Section14TerminalWitnessReadback.originalPort`). -/
theorem sourceEdge_portEdge_sameClass {data : MoleculeData} {wf : data.WellFormed}
    (tree : CutTree data wf) :
    ∀ (terminal : TerminalComponent tree) (port : (terminalData tree terminal).incidence.Port),
      data.incidence.SameMaximalOvSegment
        (ActualTerminalClassReflection.sourceEdge tree terminal
          ((terminalData tree terminal).incidence.portEdge port))
        (data.incidence.portEdge (Section14TerminalWitnessReadback.originalPort tree terminal port)) := by
  induction tree with
  | leaf data wf =>
      intro terminal port
      have read := realization_portEdge_val (canonicalComponentRestrictionRealization wf {terminal}) port
      have key : ActualTerminalClassReflection.sourceEdge (CutTree.leaf data wf) terminal
          ((terminalData (CutTree.leaf data wf) terminal).incidence.portEdge port) =
          data.incidence.portEdge
            (Section14TerminalWitnessReadback.originalPort (CutTree.leaf data wf) terminal port) :=
        read
      rw [key]
      exact data.incidence.sameMaximalOvSegment_refl _
  | @cut data wf selection free fixed ihFree ihFixed =>
      intro terminal port
      cases terminal with
      | inl terminal =>
          exact (ActualTerminalClassReflection.childOriginalEdge_sameClass data wf selection true
            (ihFree terminal port)).trans (cut_port_class data wf selection true _)
      | inr terminal =>
          exact (ActualTerminalClassReflection.childOriginalEdge_sameClass data wf selection false
            (ihFixed terminal port)).trans (cut_port_class data wf selection false _)

end Terminal

end

end Boltzmann.Molecule.Section14SingleAtomLeafFactory
