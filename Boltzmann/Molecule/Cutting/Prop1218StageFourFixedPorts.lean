module

public import Boltzmann.Molecule.Cutting.Prop1218StageThreeCurrentCutDegree
public import Boltzmann.Molecule.Definition83GeneralCutComponents

/-!
# Actual owned ports of the standalone fixed state

The literal fixed-output decoder preserves C ports and current surviving
bond endpoints. On an old broken O pair, the actual fixed/free orientation
can differ from the canonical state convention. A pairwise involution gives
the exact form correspondence while preserving owners and serial pairs.
The native incidence and its port sides are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open OvSegment OvSegment.AffectedSegmentPorts OvSegment.OriginalPortBridge
open OvSegment.OriginalCutIncidence OvSegment.OriginalCutArity
open OvSegment.GeneralCutRaw OvSegment.GeneralCutLinePath OvSegment.GeneralCutRegular
open Definition812OrderedCut
open MoleculeData.GeneralCutComponents

variable {M : RawIncidence}

private theorem fixedState_intact_port_form
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) {p : M.Port}
    (intact : M.SegmentIntact S (M.portEdge p)) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.edgeForm (N0.portEdge p) = M.edgeForm (M.portEdge p) := by
  classical
  let segment := canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))
  have member : M.portEdge p ∈ segment.edges := by
    apply List.mem_toFinset.mp
    change M.portEdge p ∈
      (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))).edges.toFinset
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge p)
  have atoms := M.segmentAtoms_congr (segment.sameMaximalOvSegment_firstEdge_of_mem member)
  have untouched : ¬ OriginalPortAffected hpath Sᶜ p := by
    intro affected
    obtain ⟨b, hb, selected⟩ := affected.2.1
    have incident : b ∈ M.segmentAtoms (M.portEdge p) := by
      rw [← atoms]
      exact hb
    exact (Finset.mem_compl.mp selected) (intact incident)
  change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
    ((generalCutRaw hpath hacyclic Sᶜ).portEdge p) = _
  rw [generalCutRaw_portEdge_untouched hpath hacyclic Sᶜ p untouched,
    generalCutRaw_untouched_edgeForm]

private theorem fixedState_broken_o_pair
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (S : Finset M.Atom) {p : M.Port}
    (hp : M.portAtom p ∈ S) (hO : M.atomKind (M.portAtom p) = .O)
    (broken : ¬ M.SegmentIntact S (M.portEdge p)) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    let q := M.serialPartner hpath p
    (N0.portForm S p = .nonemptyEnd .fixed ∧
      N0.portForm S q = .nonemptyEnd .free) ∨
    (N0.portForm S p = .nonemptyEnd .free ∧
      N0.portForm S q = .nonemptyEnd .fixed) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let q := M.serialPartner hpath p
  have serial : M.SerialPortsAt p q := M.serialPortsAt_serialPartner hpath p
  have hq : M.portAtom q ∈ S := serial.1.symm ▸ hp
  have qKind : M.atomKind (M.portAtom q) = .O := serial.1.symm ▸ hO
  have actualForm (r : M.Port) (hr : M.portAtom r ∈ S) :
      N0.portForm S r = N0.edgeForm (N0.portEdge r) :=
    N0.portForm_of_intact (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S hr)
  have hasFixed : N0.edgeForm (N0.portEdge p) = .nonemptyEnd .fixed ∨
      N0.edgeForm (N0.portEdge q) = .nonemptyEnd .fixed := by
    classical
    let segment := canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))
    have member : M.portEdge p ∈ segment.edges := by
      apply List.mem_toFinset.mp
      change M.portEdge p ∈
        (canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))).edges.toFinset
      rw [canonicalOriginalSegment_edges]
      exact M.mem_maximalOvSegmentOf (M.portEdge p)
    have atoms := M.segmentAtoms_congr (segment.sameMaximalOvSegment_firstEdge_of_mem member)
    have atPort : M.portAtom p ∈ M.segmentAtoms segment.firstEdge := by
      rw [atoms]
      exact M.portAtom_mem_segmentAtoms p
    obtain ⟨b, hb, outside⟩ :
        ∃ b, b ∈ M.segmentAtoms (M.portEdge p) ∧ b ∉ S := by
      by_contra noWitness
      apply broken
      intro b hb
      by_contra outside
      exact noWitness ⟨b, hb, outside⟩
    have affected : OriginalClassAffected hpath Sᶜ
        (M.maximalOvSegmentOf (M.portEdge p)) := by
      refine ⟨⟨b, ?_, Finset.mem_compl.mpr outside⟩,
        ⟨M.portAtom p, atPort, ?_⟩⟩
      · change b ∈ M.segmentAtoms segment.firstEdge
        rw [atoms]
        exact hb
      · intro selected
        exact (Finset.mem_compl.mp selected) hp
    let edgeClass : AffectedOriginalClass hpath Sᶜ :=
      ⟨M.maximalOvSegmentOf (M.portEdge p), affected⟩
    let maximal := canonicalOriginalSegment_isMaximal hpath edgeClass.val
    let nonempty := affectedClass_atoms_nonempty hpath Sᶜ edgeClass
    let selected := affectedClass_selected_nonempty hpath Sᶜ edgeClass
    let coordinates := atomBondCountIndexEquiv hpath hacyclic segment maximal nonempty
    let index := coordinates.symm ⟨M.portAtom p, atPort⟩
    let indices := originalSelectedIndices hpath hacyclic segment maximal nonempty Sᶜ
    let indicesNonempty :=
      originalSelectedIndices_nonempty hpath hacyclic segment maximal nonempty Sᶜ selected
    have indexAtom : (coordinates index).val = M.portAtom p := by
      exact congrArg Subtype.val (coordinates.apply_symm_apply ⟨M.portAtom p, atPort⟩)
    have unselected : index ∉ indices := by
      intro chosen
      have chosenAtom := (mem_originalSelectedIndices hpath hacyclic segment maximal
        nonempty Sᶜ index).mp chosen
      change (coordinates index).val ∈ Sᶜ at chosenAtom
      rw [indexAtom] at chosenAtom
      exact (Finset.mem_compl.mp chosenAtom) hp
    let fixed : Incidence.FixedCopy indices := ⟨index, unselected⟩
    let ordered := Incidence.fixedCopyPort indices indicesNonempty fixed
    let q := orderedOriginalBondPortEquiv hpath segment ordered
    have orderedAtom : ordered.val.1 = index := by
      dsimp only [ordered, Incidence.fixedCopyPort]
      split_ifs <;> rfl
    have qAtom : M.portAtom q.val = M.portAtom p := by
      have owner := orderedOriginalBondPortEquiv_atom hpath hacyclic segment
        maximal nonempty ordered
      change M.portAtom q.val = (coordinates ordered.val.1).val at owner
      rw [orderedAtom, indexAtom] at owner
      exact owner
    have qFixed : (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge q.val) = .nonemptyEnd .fixed := by
      rw [generalCutRaw_portEdge_affected hpath hacyclic Sᶜ ⟨edgeClass, q⟩,
        generalCutRaw_edgeForm_named]
      change originalBondCutEdgeForm hpath hacyclic segment maximal nonempty Sᶜ selected
        (originalBondCutPortEdge hpath hacyclic segment maximal nonempty Sᶜ selected
          (orderedOriginalBondPortEquiv hpath segment ordered)) = _
      rw [originalBondCutPortEdge_apply_ordered]
      change EdgeFormData.edgeForm indices indicesNonempty
        (Incidence.portEdge indices indicesNonempty
          (Incidence.fixedCopyPort indices indicesNonempty fixed)) = _
      rw [Incidence.portEdge_fixedCopyPort]
      rfl
    have qMember : M.portEdge q.val ∈ segment.edges := by
      obtain ⟨bond, edgeEq⟩ := q.property
      rw [edgeEq]
      exact (OvSegment.mem_bondsInSegment segment bond.val).mp bond.property
    have sameLine : M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q.val) :=
      (segment.lineOfEdge_eq_firstEdge_of_mem member).trans
        (segment.lineOfEdge_eq_firstEdge_of_mem qMember).symm
    by_cases sameSide : M.portSide p = M.portSide q.val
    · have equal : p = q.val :=
        M.port_eq_of_same_atom_side_line hpath hacyclic qAtom.symm sameSide sameLine
      left
      change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge p) = _
      rw [equal]
      exact qFixed
    · have serial : M.SerialPortsAt p q.val := ⟨qAtom.symm, sameSide, sameLine⟩
      have equal : M.serialPartner hpath p = q.val :=
        M.serialPartner_unique hpath hacyclic
          (M.serialPortsAt_serialPartner hpath p) serial
      right
      change (generalCutRaw hpath hacyclic Sᶜ).edgeForm
        ((generalCutRaw hpath hacyclic Sᶜ).portEdge (M.serialPartner hpath p)) = _
      rw [equal]
      exact qFixed
  change (N0.portForm S p = .nonemptyEnd .fixed ∧
    N0.portForm S q = .nonemptyEnd .free) ∨
    (N0.portForm S p = .nonemptyEnd .free ∧
    N0.portForm S q = .nonemptyEnd .fixed)
  rw [actualForm p hp, actualForm q hq]
  rcases hasFixed with fixed | fixed
  · obtain ⟨r, paired, freeForm⟩ :=
      generalCutRaw_fixed_port_free_partner hpath hacyclic Sᶜ hreg p hO fixed
    have same : q = r := M.serialPartner_unique hpath hacyclic serial paired
    refine Or.inl ⟨fixed, ?_⟩
    rw [same]
    exact freeForm
  · obtain ⟨r, paired, freeForm⟩ :=
      generalCutRaw_fixed_port_free_partner hpath hacyclic Sᶜ hreg q qKind fixed
    have same : r = p :=
      M.serialPartner_unique hpath hacyclic paired (M.serialPortsAt_symm serial)
    refine Or.inr ⟨?_, fixed⟩
    rw [same] at freeForm
    exact freeForm

private theorem fixedState_port_involution
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (S : Finset M.Atom) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    ∃ sigma : M.Port ≃ M.Port,
      (∀ p, sigma (sigma p) = p) ∧
      (∀ p, M.portAtom (sigma p) = M.portAtom p) ∧
      (∀ p, M.portAtom p ∈ S → N0.portForm S (sigma p) = M.portForm S p) ∧
      (∀ p, M.atomKind (M.portAtom p) = .C → sigma p = p) ∧
      (∀ p, M.SegmentIntact S (M.portEdge p) → sigma p = p) ∧
      (∀ p, M.portAtom p ∈ S → N0.portForm S p = .bond → sigma p = p) ∧
      (∀ p q, M.SerialPortsAt (sigma p) (sigma q) ↔ M.SerialPortsAt p q) ∧
      (∀ p, sigma p = p ∨ M.SerialPortsAt p (sigma p)) := by
  classical
  let N0 := generalCutIncidence hpath hacyclic Sᶜ
  let r := M.serialPartner hpath
  let old : M.Port → EdgeForm := M.portForm S
  let fresh : M.Port → EdgeForm := N0.portForm S
  have serial (p : M.Port) : M.SerialPortsAt p (r p) :=
    M.serialPortsAt_serialPartner hpath p
  have rr (p : M.Port) : r (r p) = p :=
    M.serialPartner_unique hpath hacyclic (serial (r p))
      (M.serialPortsAt_symm (serial p))
  have rOwner (p : M.Port) : M.portAtom (r p) = M.portAtom p :=
    (serial p).1.symm
  have pair_match {p : M.Port} (alive : M.portAtom p ∈ S)
      (kind : M.atomKind (M.portAtom p) = .O)
      (broken : ¬ M.SegmentIntact S (M.portEdge p)) :
      (fresh p = old p ∧ fresh (r p) = old (r p)) ∨
        (fresh (r p) = old p ∧ fresh p = old (r p)) := by
    have same := M.sameMaximalOvSegment_of_serialPortsAt kind (serial p)
    have brokenR : ¬ M.SegmentIntact S (M.portEdge (r p)) :=
      fun intact => broken ((M.segmentIntact_congr S same).mpr intact)
    have kindR : M.atomKind (M.portAtom (r p)) = .O := by
      rw [rOwner p]
      exact kind
    have actual :
        (fresh p = .nonemptyEnd .fixed ∧ fresh (r p) = .nonemptyEnd .free) ∨
          (fresh p = .nonemptyEnd .free ∧ fresh (r p) = .nonemptyEnd .fixed) :=
      fixedState_broken_o_pair hpath hacyclic hreg S alive kind broken
    have canonical :
        (old p = .nonemptyEnd .fixed ∧ old (r p) = .nonemptyEnd .free) ∨
          (old p = .nonemptyEnd .free ∧ old (r p) = .nonemptyEnd .fixed) := by
      cases side : M.portSide p with
      | bottom =>
          have partnerSide : M.portSide (r p) = .top := by
            cases otherSide : M.portSide (r p) with
            | bottom =>
                exact False.elim ((serial p).2.1 (side.trans otherSide.symm))
            | top => rfl
          exact Or.inl
            ⟨M.portForm_of_broken_oAtom_bottom broken kind side,
              M.portForm_of_broken_oAtom_top brokenR kindR partnerSide⟩
      | top =>
          have partnerSide : M.portSide (r p) = .bottom := by
            cases otherSide : M.portSide (r p) with
            | bottom => rfl
            | top =>
                exact False.elim ((serial p).2.1 (side.trans otherSide.symm))
          exact Or.inr
            ⟨M.portForm_of_broken_oAtom_top broken kind side,
              M.portForm_of_broken_oAtom_bottom brokenR kindR partnerSide⟩
    rcases actual with ⟨ap, ar⟩ | ⟨ap, ar⟩ <;>
      rcases canonical with ⟨cp, cr⟩ | ⟨cp, cr⟩ <;>
      simp [ap, ar, cp, cr]
  have mismatch_partner {p : M.Port} (alive : M.portAtom p ∈ S)
      (kind : M.atomKind (M.portAtom p) = .O)
      (broken : ¬ M.SegmentIntact S (M.portEdge p)) :
      fresh (r p) ≠ old (r p) ↔ fresh p ≠ old p := by
    rcases pair_match alive kind broken with matched | reversed
    · simp [matched.1, matched.2]
    · rw [reversed.1, reversed.2]
      constructor
      · exact fun h equal => h equal.symm
      · exact fun h equal => h equal.symm
  let flip (p : M.Port) : Prop :=
    M.portAtom p ∈ S ∧ M.atomKind (M.portAtom p) = .O ∧
      ¬ M.SegmentIntact S (M.portEdge p) ∧ fresh p ≠ old p
  have flip_forward (p : M.Port) (h : flip p) : flip (r p) := by
    obtain ⟨alive, kind, broken, mismatch⟩ := h
    have same := M.sameMaximalOvSegment_of_serialPortsAt kind (serial p)
    have brokenR : ¬ M.SegmentIntact S (M.portEdge (r p)) :=
      fun intact => broken ((M.segmentIntact_congr S same).mpr intact)
    refine ⟨?_, ?_, brokenR, (mismatch_partner alive kind broken).mpr mismatch⟩
    · rw [rOwner p]
      exact alive
    · rw [rOwner p]
      exact kind
  have flip_partner (p : M.Port) : flip (r p) ↔ flip p := by
    constructor
    · intro h
      simpa only [rr p] using flip_forward (r p) h
    · exact flip_forward p
  let swap (p : M.Port) : M.Port := if flip p then r p else p
  have involutive : Function.Involutive swap := by
    intro p
    by_cases h : flip p
    · have hr : flip (r p) := (flip_partner p).mpr h
      simp only [swap, ite_eq_left h, ite_eq_left hr, rr p]
    · simp only [swap, ite_eq_right h]
  have commute (p : M.Port) : swap (r p) = r (swap p) := by
    by_cases h : flip p
    · have hr : flip (r p) := (flip_partner p).mpr h
      simp only [swap, ite_eq_left h, ite_eq_left hr]
    · have hr : ¬ flip (r p) := fun hr => h ((flip_partner p).mp hr)
      simp only [swap, ite_eq_right h, ite_eq_right hr]
  have owner (p : M.Port) : M.portAtom (swap p) = M.portAtom p := by
    by_cases h : flip p
    · simpa only [swap, ite_eq_left h] using rOwner p
    · simp only [swap, ite_eq_right h]
  have injective : Function.Injective swap := by
    intro p q equal
    calc
      p = swap (swap p) := (involutive p).symm
      _ = swap (swap q) := congrArg swap equal
      _ = q := involutive q
  have serial_iff_partner (p q : M.Port) : M.SerialPortsAt p q ↔ r p = q := by
    constructor
    · exact fun h => M.serialPartner_unique hpath hacyclic (serial p) h
    · intro equal
      rw [← equal]
      exact serial p
  have serial_preserved (p q : M.Port) :
      M.SerialPortsAt (swap p) (swap q) ↔ M.SerialPortsAt p q := by
    constructor
    · intro h
      have equal : r (swap p) = swap q :=
        (serial_iff_partner (swap p) (swap q)).mp h
      have oldEqual : r p = q := injective ((commute p).trans equal)
      exact (serial_iff_partner p q).mpr oldEqual
    · intro h
      have oldEqual : r p = q := (serial_iff_partner p q).mp h
      exact (serial_iff_partner (swap p) (swap q)).mpr
        ((commute p).symm.trans (congrArg swap oldEqual))
  have match_forms {p : M.Port} (alive : M.portAtom p ∈ S) :
      fresh (swap p) = old p := by
    by_cases h : flip p
    · have keepFlip := h
      obtain ⟨_, kind, broken, mismatch⟩ := h
      rcases pair_match alive kind broken with matched | reversed
      · exact False.elim (mismatch matched.1)
      · simpa only [swap, ite_eq_left keepFlip] using reversed.1
    · have straight : fresh p = old p := by
        by_cases intact : M.SegmentIntact S (M.portEdge p)
        · calc
            fresh p = N0.edgeForm (N0.portEdge p) :=
              N0.portForm_of_intact
                (p1218_currentCut_segmentIntact_on_remainder hpath hacyclic S alive)
            _ = M.edgeForm (M.portEdge p) :=
              fixedState_intact_port_form hpath hacyclic S intact
            _ = old p := (M.portForm_of_intact intact).symm
        · cases kind : M.atomKind (M.portAtom p) with
          | C =>
              have original : old p = .nonemptyEnd .fixed :=
                M.portForm_of_broken_cAtom intact kind
              have actual : fresh p = .nonemptyEnd .fixed :=
                (p1218_currentCut_cPort_fixed_iff hpath hacyclic S alive kind).mpr original
              exact actual.trans original.symm
          | O =>
              by_contra mismatch
              exact h ⟨alive, kind, intact, mismatch⟩
      simpa only [swap, ite_eq_right h] using straight
  let sigma : M.Port ≃ M.Port :=
    { toFun := swap
      invFun := swap
      left_inv := involutive
      right_inv := involutive }
  refine ⟨sigma, involutive, owner, ?_, ?_, ?_, ?_, serial_preserved, ?_⟩
  · intro p alive
    exact match_forms alive
  · intro p kind
    have noFlip : ¬ flip p := by
      rintro ⟨_, otherKind, _, _⟩
      rw [kind] at otherKind
      cases otherKind
    change swap p = p
    simp only [swap, ite_eq_right noFlip]
  · intro p intact
    have noFlip : ¬ flip p := fun h => h.2.2.1 intact
    change swap p = p
    simp only [swap, ite_eq_right noFlip]
  · intro p alive bond
    have noFlip : ¬ flip p := by
      rintro ⟨_, kind, broken, _⟩
      have actual :
          (fresh p = .nonemptyEnd .fixed ∧ fresh (r p) = .nonemptyEnd .free) ∨
            (fresh p = .nonemptyEnd .free ∧ fresh (r p) = .nonemptyEnd .fixed) :=
        fixedState_broken_o_pair hpath hacyclic hreg S alive kind broken
      rcases actual with ⟨fixed, _⟩ | ⟨free, _⟩
      · cases bond.symm.trans fixed
      · cases bond.symm.trans free
    change swap p = p
    simp only [swap, ite_eq_right noFlip]
  · intro p
    change swap p = p ∨ M.SerialPortsAt p (swap p)
    by_cases h : flip p
    · right
      simpa only [swap, ite_eq_left h] using serial p
    · left
      simp only [swap, ite_eq_right h]

private theorem fixedState_output_decoder (data : MoleculeData)
    (wf : data.WellFormed) (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let N0 := OvSegment.GeneralCutLinePath.generalCutIncidence
      wf.linePathWellFormed wf.parentAcyclic Sᶜ
    let F := MoleculeData.GeneralCutComponents.generalCutOutputData data wf Sᶜ false
    let atoms := MoleculeData.GeneralCutComponents.generalCutOutputAtomEquiv
      data wf Sᶜ false
    let ports := MoleculeData.GeneralCutComponents.generalCutOutputPortEquiv
      data wf Sᶜ false
    (∀ p, M.portAtom (ports p).1 = (atoms (F.incidence.portAtom p)).1) ∧
    (∀ p, F.incidence.edgeForm (F.incidence.portEdge p) =
      N0.edgeForm (N0.portEdge (ports p).1)) ∧
    (∀ p, F.incidence.portSide p = M.portSide (ports p).1) ∧
    (∀ p q, F.incidence.SerialPortsAt p q ↔
      M.SerialPortsAt (ports p).1 (ports q).1) := by
  classical
  let M := data.incidence
  let N0 := OvSegment.GeneralCutLinePath.generalCutIncidence
    wf.linePathWellFormed wf.parentAcyclic Sᶜ
  let F := MoleculeData.GeneralCutComponents.generalCutOutputData data wf Sᶜ false
  let atoms := MoleculeData.GeneralCutComponents.generalCutOutputAtomEquiv
    data wf Sᶜ false
  let ports := MoleculeData.GeneralCutComponents.generalCutOutputPortEquiv
    data wf Sᶜ false
  let R := MoleculeData.GeneralCutComponents.generalCutOutputRealization
    data wf Sᶜ false
  change (∀ p : F.incidence.Port,
      M.portAtom (ports p).1 = (atoms (F.incidence.portAtom p)).1) ∧
    (∀ p : F.incidence.Port, F.incidence.edgeForm (F.incidence.portEdge p) =
      N0.edgeForm (N0.portEdge (ports p).1)) ∧
    (∀ p : F.incidence.Port, F.incidence.portSide p = M.portSide (ports p).1) ∧
    (∀ p q : F.incidence.Port, F.incidence.SerialPortsAt p q ↔
      M.SerialPortsAt (ports p).1 (ports q).1)
  have owner (p : F.incidence.Port) :
      M.portAtom (ports p).1 = (atoms (F.incidence.portAtom p)).1 := by
    change (R.portEquiv.symm p).atom.1 =
      (R.atomEquiv.symm (F.incidence.portAtom p)).1
    have same : (R.portEquiv.symm p).atom =
        R.atomEquiv.symm (F.incidence.portAtom p) := by
      apply R.atomEquiv.injective
      rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  have port_edge (p : F.incidence.Port) :
      F.incidence.portEdge p = R.edgeEquiv (R.portEquiv.symm p).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm p)
  have form (p : F.incidence.Port) :
      F.incidence.edgeForm (F.incidence.portEdge p) =
        N0.edgeForm (N0.portEdge (ports p).1) := by
    rw [port_edge p]
    exact R.edgeForm_map (R.portEquiv.symm p).edge
  have sides (p : F.incidence.Port) :
      F.incidence.portSide p = M.portSide (ports p).1 := by
    have mapped := R.portSide_map (R.portEquiv.symm p)
    change F.incidence.portSide (R.portEquiv (R.portEquiv.symm p)) =
      M.portSide (ports p).1 at mapped
    rwa [Equiv.apply_symm_apply] at mapped
  have port_line (p : F.incidence.Port) :
      F.incidence.lineOfEdge (F.incidence.portEdge p) =
        R.lineEquiv ((R.portEquiv.symm p).edge.line R.sourceWellFormed) := by
    rw [port_edge p]
    exact R.lineOfEdge_map (R.portEquiv.symm p).edge
  have whole_serial (p q : M.Port) :
      N0.SerialPortsAt p q ↔ M.SerialPortsAt p q := by
    constructor
    · rintro ⟨same, opposite, line⟩
      refine ⟨same, opposite, ?_⟩
      have oldLine := congrArg
        (OvSegment.GeneralCutRaw.generalCutRaw
          wf.linePathWellFormed wf.parentAcyclic Sᶜ).toyCutRelineOldLine line
      let raw := generalCutRaw wf.linePathWellFormed wf.parentAcyclic Sᶜ
      change raw.toyCutRelineOldLine
          (raw.toyCutReline.lineOfEdge (raw.portEdge p)) =
        raw.toyCutRelineOldLine
          (raw.toyCutReline.lineOfEdge (raw.portEdge q)) at oldLine
      rw [toyCutRelineOldLine_lineOfEdge, toyCutRelineOldLine_lineOfEdge] at oldLine
      exact (generalCutRaw_port_oldLine wf.linePathWellFormed wf.parentAcyclic Sᶜ p).symm.trans
        (oldLine.trans (generalCutRaw_port_oldLine wf.linePathWellFormed wf.parentAcyclic Sᶜ q))
    · intro serial
      refine ⟨serial.1, serial.2.1, ?_⟩
      rcases OvSegment.GeneralCutRegular.generalCutIncidence_serialPair_of_original_ports
        wf.linePathWellFormed wf.parentAcyclic Sᶜ p q serial with forward | backward
      · exact forward.2.2
      · exact backward.2.2.symm
  refine ⟨owner, form, sides, ?_⟩
  intro p q
  have owner_iff :
      F.incidence.portAtom p = F.incidence.portAtom q ↔
        M.portAtom (ports p).1 = M.portAtom (ports q).1 := by
    constructor
    · intro same
      exact (owner p).trans
        ((congrArg (fun atom => (atoms atom).1) same).trans (owner q).symm)
    · intro same
      apply atoms.injective
      apply Subtype.ext
      exact (owner p).symm.trans (same.trans (owner q))
  have line_iff :
      F.incidence.lineOfEdge (F.incidence.portEdge p) =
          F.incidence.lineOfEdge (F.incidence.portEdge q) ↔
        N0.lineOfEdge (N0.portEdge (ports p).1) =
          N0.lineOfEdge (N0.portEdge (ports q).1) := by
    rw [port_line p, port_line q]
    constructor
    · intro same
      exact congrArg Subtype.val (R.lineEquiv.injective same)
    · intro same
      apply congrArg R.lineEquiv
      exact Subtype.ext same
  calc
    F.incidence.SerialPortsAt p q ↔
        N0.SerialPortsAt (ports p).1 (ports q).1 := by
      change (F.incidence.portAtom p = F.incidence.portAtom q ∧
          F.incidence.portSide p ≠ F.incidence.portSide q ∧
          F.incidence.lineOfEdge (F.incidence.portEdge p) =
            F.incidence.lineOfEdge (F.incidence.portEdge q)) ↔
        (M.portAtom (ports p).1 = M.portAtom (ports q).1 ∧
          M.portSide (ports p).1 ≠ M.portSide (ports q).1 ∧
          N0.lineOfEdge (N0.portEdge (ports p).1) =
            N0.lineOfEdge (N0.portEdge (ports q).1))
      rw [owner_iff, sides p, sides q, line_iff]
    _ ↔ M.SerialPortsAt (ports p).1 (ports q).1 :=
      whole_serial (ports p).1 (ports q).1

/-- The actual standalone fixed output has an exact owned-port correspondence
with the canonical state, allowing only exchanges within an original serial pair. -/
theorem p1218_stageFour_fixed_state_port_correspondence
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wellFormed Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wellFormed Sᶜ false
    let ports := generalCutOutputPortEquiv data wellFormed Sᶜ false
    ∃ correspondence : F.incidence.Port ≃
        {p : M.Port // M.portAtom p ∈ S},
      (∀ p, M.portAtom (correspondence p).1 =
        (atoms (F.incidence.portAtom p)).1) ∧
      (∀ p, F.incidence.edgeForm (F.incidence.portEdge p) =
        M.portForm S (correspondence p).1) ∧
      (∀ p, M.atomKind (M.portAtom (ports p).1) = .C →
        (correspondence p).1 = (ports p).1 ∧
        F.incidence.portSide p = M.portSide (correspondence p).1) ∧
      (∀ p, M.SegmentIntact S (M.portEdge (ports p).1) →
        (correspondence p).1 = (ports p).1) ∧
      (∀ p, F.incidence.edgeForm (F.incidence.portEdge p) = .bond →
        (correspondence p).1 = (ports p).1) ∧
      (∀ p q, F.incidence.SerialPortsAt p q ↔
        M.SerialPortsAt (correspondence p).1 (correspondence q).1) ∧
      (∀ p, (correspondence p).1 = (ports p).1 ∨
        M.SerialPortsAt (ports p).1 (correspondence p).1) := by
  classical
  let M := data.incidence
  let N0 := generalCutIncidence wellFormed.linePathWellFormed wellFormed.parentAcyclic Sᶜ
  let F := generalCutOutputData data wellFormed Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wellFormed Sᶜ false
  let ports := generalCutOutputPortEquiv data wellFormed Sᶜ false
  obtain ⟨swap, twice, sameOwner, matching, sameC, sameIntact, sameBond, sameSerial,
      samePair⟩ :=
    fixedState_port_involution wellFormed.linePathWellFormed
      wellFormed.parentAcyclic regular S
  obtain ⟨decoderOwner, decoderForm, decoderSide, decoderSerial⟩ :=
    fixedState_output_decoder data wellFormed S
  let owned : F.incidence.Port ≃ {p : M.Port // M.portAtom p ∈ S} :=
    ports.trans (Equiv.subtypeEquivRight (fun p => by simp [M]))
  let rename : {p : M.Port // M.portAtom p ∈ S} ≃
      {p : M.Port // M.portAtom p ∈ S} :=
    { toFun := fun p => ⟨swap p.1, by rw [sameOwner]; exact p.2⟩
      invFun := fun p => ⟨swap p.1, by rw [sameOwner]; exact p.2⟩
      left_inv := fun p => Subtype.ext (twice p.1)
      right_inv := fun p => Subtype.ext (twice p.1) }
  let correspondence := owned.trans rename
  have value (p : F.incidence.Port) :
      (correspondence p).1 = swap (ports p).1 := rfl
  have selected (p : F.incidence.Port) : M.portAtom (ports p).1 ∈ S := by
    have member := (ports p).2
    simpa using member
  have actualForm (p : M.Port) (hp : M.portAtom p ∈ S) :
      N0.portForm S p = N0.edgeForm (N0.portEdge p) :=
    N0.portForm_of_intact (p1218_currentCut_segmentIntact_on_remainder
      wellFormed.linePathWellFormed wellFormed.parentAcyclic S hp)
  refine ⟨correspondence, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [value, sameOwner]
    exact decoderOwner p
  · intro p
    have retained : M.portAtom (swap (ports p).1) ∈ S := by
      rw [sameOwner]
      exact selected p
    have matched := matching (swap (ports p).1) retained
    rw [twice] at matched
    rw [value]
    exact (decoderForm p).trans ((actualForm (ports p).1 (selected p)).symm.trans matched)
  · intro p kind
    have equal := sameC (ports p).1 kind
    constructor
    · rw [value]
      exact equal
    · rw [value, equal]
      exact decoderSide p
  · intro p intact
    rw [value]
    exact sameIntact (ports p).1 intact
  · intro p bond
    rw [value]
    apply sameBond (ports p).1 (selected p)
    rw [actualForm (ports p).1 (selected p), ← decoderForm p]
    exact bond
  · intro p q
    rw [value, value]
    exact (decoderSerial p q).trans (sameSerial (ports p).1 (ports q).1).symm
  · intro p
    rw [value]
    exact samePair (ports p).1


end Boltzmann.Molecule.RawIncidence
