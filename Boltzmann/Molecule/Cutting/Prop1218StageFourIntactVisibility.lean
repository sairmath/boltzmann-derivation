module

public import Boltzmann.Molecule.Cutting.Prop1218StageFourFixedPorts

/-!
# Intact visibility in the actual standalone fixed output

The literal fixed-output decoder preserves directed serial chains anchored
at an intact original segment. Intermediate ports are proved retained from
that segment before lifting them, and edge fibers are reflected only after
intactness has been established. This gives actual outward visibility in
both directions, including inherited ends.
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

private theorem fixedIntact_raw_fiber
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (S : Finset M.Atom) (p q : M.Port)
    (intact : M.SegmentIntact S (M.portEdge p)) :
    let N0 := generalCutIncidence hpath hacyclic Sᶜ
    N0.portEdge p = N0.portEdge q ↔ M.portEdge p = M.portEdge q := by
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
  change (generalCutRaw hpath hacyclic Sᶜ).portEdge p =
      (generalCutRaw hpath hacyclic Sᶜ).portEdge q ↔ M.portEdge p = M.portEdge q
  rw [generalCutRaw_portEdge_untouched hpath hacyclic Sᶜ p untouched]
  constructor
  · intro same
    exact ((generalCutRaw_untouched_fiber hpath hacyclic Sᶜ
      ⟨M.portEdge p, untouched⟩ q).mp same.symm).symm
  · intro same
    exact ((generalCutRaw_untouched_fiber hpath hacyclic Sᶜ
      ⟨M.portEdge p, untouched⟩ q).mpr same.symm).symm

private theorem fixedIntact_output_decoder (data : MoleculeData)
    (wf : data.WellFormed) (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    (∀ a, F.incidence.atomKind a = M.atomKind (atoms a).val) ∧
    (∀ p, M.portAtom (ports p).val = (atoms (F.incidence.portAtom p)).val) ∧
    (∀ p, F.incidence.portSide p = M.portSide (ports p).val) ∧
    (∀ p q, F.incidence.SerialPortsAt p q ↔
      M.SerialPortsAt (ports p).val (ports q).val) ∧
    (∀ p q, M.SegmentIntact S (M.portEdge (ports p).val) →
      (F.incidence.portEdge p = F.incidence.portEdge q ↔
        M.portEdge (ports p).val = M.portEdge (ports q).val)) := by
  classical
  let M := data.incidence
  let N0 := generalCutIncidence wf.linePathWellFormed wf.parentAcyclic Sᶜ
  let F := generalCutOutputData data wf Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wf Sᶜ false
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  let R := generalCutOutputRealization data wf Sᶜ false
  change (∀ a : F.incidence.Atom, F.incidence.atomKind a = M.atomKind (atoms a).val) ∧
    (∀ p : F.incidence.Port,
      M.portAtom (ports p).val = (atoms (F.incidence.portAtom p)).val) ∧
    (∀ p : F.incidence.Port, F.incidence.portSide p = M.portSide (ports p).val) ∧
    (∀ p q : F.incidence.Port, F.incidence.SerialPortsAt p q ↔
      M.SerialPortsAt (ports p).val (ports q).val) ∧
    (∀ p q : F.incidence.Port, M.SegmentIntact S (M.portEdge (ports p).val) →
      (F.incidence.portEdge p = F.incidence.portEdge q ↔
        M.portEdge (ports p).val = M.portEdge (ports q).val))
  have kinds (a : F.incidence.Atom) :
      F.incidence.atomKind a = M.atomKind (atoms a).val := by
    have mapped := R.atomKind_map (R.atomEquiv.symm a)
    change F.incidence.atomKind (R.atomEquiv (R.atomEquiv.symm a)) =
      M.atomKind (atoms a).val at mapped
    rwa [Equiv.apply_symm_apply] at mapped
  have owner (p : F.incidence.Port) :
      M.portAtom (ports p).val = (atoms (F.incidence.portAtom p)).val := by
    change (R.portEquiv.symm p).atom.val =
      (R.atomEquiv.symm (F.incidence.portAtom p)).val
    have same : (R.portEquiv.symm p).atom =
        R.atomEquiv.symm (F.incidence.portAtom p) := by
      apply R.atomEquiv.injective
      rw [← R.portAtom_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg Subtype.val same
  have port_edge (p : F.incidence.Port) :
      F.incidence.portEdge p = R.edgeEquiv (R.portEquiv.symm p).edge := by
    simpa only [Equiv.apply_symm_apply] using R.portEdge_map (R.portEquiv.symm p)
  have sides (p : F.incidence.Port) :
      F.incidence.portSide p = M.portSide (ports p).val := by
    have mapped := R.portSide_map (R.portEquiv.symm p)
    change F.incidence.portSide (R.portEquiv (R.portEquiv.symm p)) =
      M.portSide (ports p).val at mapped
    rwa [Equiv.apply_symm_apply] at mapped
  have port_line (p : F.incidence.Port) :
      F.incidence.lineOfEdge (F.incidence.portEdge p) =
        R.lineEquiv ((R.portEquiv.symm p).edge.line R.sourceWellFormed) := by
    rw [port_edge p]
    exact R.lineOfEdge_map (R.portEquiv.symm p).edge
  have edge_iff (p q : F.incidence.Port) :
      F.incidence.portEdge p = F.incidence.portEdge q ↔
        N0.portEdge (ports p).val = N0.portEdge (ports q).val := by
    rw [port_edge p, port_edge q]
    constructor
    · intro same
      exact congrArg Subtype.val (R.edgeEquiv.injective same)
    · intro same
      apply congrArg R.edgeEquiv
      exact Subtype.ext same
  have whole_serial (p q : M.Port) :
      N0.SerialPortsAt p q ↔ M.SerialPortsAt p q := by
    constructor
    · rintro ⟨same, opposite, line⟩
      refine ⟨same, opposite, ?_⟩
      have oldLine := congrArg
        (generalCutRaw wf.linePathWellFormed wf.parentAcyclic Sᶜ).toyCutRelineOldLine line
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
  refine ⟨kinds, owner, sides, ?_, ?_⟩
  · intro p q
    have owner_iff :
        F.incidence.portAtom p = F.incidence.portAtom q ↔
          M.portAtom (ports p).val = M.portAtom (ports q).val := by
      constructor
      · intro same
        exact (owner p).trans
          ((congrArg (fun atom => (atoms atom).val) same).trans (owner q).symm)
      · intro same
        apply atoms.injective
        apply Subtype.ext
        exact (owner p).symm.trans (same.trans (owner q))
    have line_iff :
        F.incidence.lineOfEdge (F.incidence.portEdge p) =
            F.incidence.lineOfEdge (F.incidence.portEdge q) ↔
          N0.lineOfEdge (N0.portEdge (ports p).val) =
            N0.lineOfEdge (N0.portEdge (ports q).val) := by
      rw [port_line p, port_line q]
      constructor
      · intro same
        exact congrArg Subtype.val (R.lineEquiv.injective same)
      · intro same
        apply congrArg R.lineEquiv
        exact Subtype.ext same
    calc
      F.incidence.SerialPortsAt p q ↔
          N0.SerialPortsAt (ports p).val (ports q).val := by
        change (F.incidence.portAtom p = F.incidence.portAtom q ∧
            F.incidence.portSide p ≠ F.incidence.portSide q ∧
            F.incidence.lineOfEdge (F.incidence.portEdge p) =
              F.incidence.lineOfEdge (F.incidence.portEdge q)) ↔
          (M.portAtom (ports p).val = M.portAtom (ports q).val ∧
            M.portSide (ports p).val ≠ M.portSide (ports q).val ∧
            N0.lineOfEdge (N0.portEdge (ports p).val) =
              N0.lineOfEdge (N0.portEdge (ports q).val))
        rw [owner_iff, sides p, sides q, line_iff]
      _ ↔ M.SerialPortsAt (ports p).val (ports q).val :=
        whole_serial (ports p).val (ports q).val
  · intro p q intact
    exact (edge_iff p q).trans
      (fixedIntact_raw_fiber wf.linePathWellFormed wf.parentAcyclic S
        (ports p).val (ports q).val intact)

private theorem fixedIntact_anchored_chains
    (data : MoleculeData) (wf : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf Sᶜ false
    let ports := generalCutOutputPortEquiv data wf Sᶜ false
    ∀ p q : F.incidence.Port,
      M.SegmentIntact S (M.portEdge (ports p).val) →
      ((Relation.ReflTransGen F.incidence.OSerialNext
          (F.incidence.portEdge p) (F.incidence.portEdge q) ↔
        Relation.ReflTransGen M.OSerialNext
          (M.portEdge (ports p).val) (M.portEdge (ports q).val)) ∧
       (Relation.ReflTransGen F.incidence.OSerialNext
          (F.incidence.portEdge q) (F.incidence.portEdge p) ↔
        Relation.ReflTransGen M.OSerialNext
          (M.portEdge (ports q).val) (M.portEdge (ports p).val))) := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wf Sᶜ false
  let ports := generalCutOutputPortEquiv data wf Sᶜ false
  obtain ⟨kind, owner, sides, serial, fiber⟩ := fixedIntact_output_decoder data wf S
  have along {e f : M.Edge} (reach : Relation.ReflTransGen M.OSerialNext e f) :
      M.SegmentIntact S e ↔ M.SegmentIntact S f := by
    apply M.segmentIntact_congr S
    exact Relation.ReflTransGen.mono (fun _ _ step => Or.inl step) _ _ reach
  have nativeStep {e f : F.incidence.Edge} (step : F.incidence.OSerialNext e f) :
      ∃ r s : F.incidence.Port,
        F.incidence.portEdge r = e ∧ F.incidence.portEdge s = f ∧
        M.OSerialNext (M.portEdge (ports r).val) (M.portEdge (ports s).val) := by
    obtain ⟨a, isO, stepSerial⟩ := step
    obtain ⟨r, rAtom, rSide, rEdge⟩ :=
      (F.incidence.edgeAtAtomOnSide_iff _ _ _).mp stepSerial.1
    obtain ⟨s, sAtom, sSide, sEdge⟩ :=
      (F.incidence.edgeAtAtomOnSide_iff _ _ _).mp stepSerial.2.1
    have paired : F.incidence.SerialPortsAt r s := by
      refine ⟨rAtom.trans sAtom.symm, ?_, ?_⟩
      · rw [rSide, sSide]
        exact fun impossible => Side.noConfusion impossible
      · rw [rEdge, sEdge]
        exact stepSerial.2.2
    have oldPair := (serial r s).mp paired
    have oldKind : M.atomKind (M.portAtom (ports r).val) = .O := by
      rw [owner r, ← kind (F.incidence.portAtom r), rAtom]
      exact isO
    refine ⟨r, s, rEdge, sEdge, M.portAtom (ports r).val, oldKind, ?_⟩
    refine ⟨?_, ?_, oldPair.2.2⟩
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨(ports r).val, rfl, (sides r).symm.trans rSide, rfl⟩
    · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr
        ⟨(ports s).val, oldPair.1.symm, (sides s).symm.trans sSide, rfl⟩
  let liftPort (r : M.Port) (inside : M.portAtom r ∈ S) : F.incidence.Port :=
    ports.symm ⟨r, by simpa using inside⟩
  have decodedLift (r : M.Port) (inside : M.portAtom r ∈ S) :
      (ports (liftPort r inside)).val = r := by
    exact congrArg Subtype.val (ports.apply_symm_apply ⟨r, by simpa using inside⟩)
  have originalStep {e f : M.Edge} (step : M.OSerialNext e f)
      (intact : M.SegmentIntact S e) :
      ∃ r s : F.incidence.Port,
        M.portEdge (ports r).val = e ∧ M.portEdge (ports s).val = f ∧
        F.incidence.OSerialNext (F.incidence.portEdge r) (F.incidence.portEdge s) := by
    have intactNext := (along (Relation.ReflTransGen.single step)).mp intact
    obtain ⟨a, isO, stepSerial⟩ := step
    obtain ⟨r, rAtom, rSide, rEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp stepSerial.1
    obtain ⟨s, sAtom, sSide, sEdge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp stepSerial.2.1
    have rInside : M.portAtom r ∈ S := by
      apply intact
      rw [← rEdge]
      exact M.portAtom_mem_segmentAtoms r
    have sInside : M.portAtom s ∈ S := by
      apply intactNext
      rw [← sEdge]
      exact M.portAtom_mem_segmentAtoms s
    let rF := liftPort r rInside
    let sF := liftPort s sInside
    have oldPair : M.SerialPortsAt r s := by
      refine ⟨rAtom.trans sAtom.symm, ?_, ?_⟩
      · rw [rSide, sSide]
        exact fun impossible => Side.noConfusion impossible
      · rw [rEdge, sEdge]
        exact stepSerial.2.2
    have paired : F.incidence.SerialPortsAt rF sF := by
      apply (serial rF sF).mpr
      change M.SerialPortsAt (ports (liftPort r rInside)).val (ports (liftPort s sInside)).val
      rw [decodedLift r rInside, decodedLift s sInside]
      exact oldPair
    have rBottom : F.incidence.portSide rF = .bottom := by
      rw [sides rF]
      change M.portSide (ports (liftPort r rInside)).val = .bottom
      rw [decodedLift r rInside]
      exact rSide
    have sTop : F.incidence.portSide sF = .top := by
      rw [sides sF]
      change M.portSide (ports (liftPort s sInside)).val = .top
      rw [decodedLift s sInside]
      exact sSide
    have nativeKind : F.incidence.atomKind (F.incidence.portAtom rF) = .O := by
      rw [kind (F.incidence.portAtom rF), ← owner rF]
      change M.atomKind (M.portAtom (ports (liftPort r rInside)).val) = .O
      rw [decodedLift r rInside, rAtom]
      exact isO
    refine ⟨rF, sF, ?_, ?_, F.incidence.portAtom rF, nativeKind, ?_⟩
    · change M.portEdge (ports (liftPort r rInside)).val = e
      rw [decodedLift r rInside]
      exact rEdge
    · change M.portEdge (ports (liftPort s sInside)).val = f
      rw [decodedLift s sInside]
      exact sEdge
    · refine ⟨?_, ?_, paired.2.2⟩
      · exact (F.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨rF, rfl, rBottom, rfl⟩
      · exact (F.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨sF, paired.1.symm, sTop, rfl⟩
  have nativeForward : ∀ {e f : F.incidence.Edge},
      Relation.ReflTransGen F.incidence.OSerialNext e f →
      ∀ p q : F.incidence.Port,
        F.incidence.portEdge p = e → F.incidence.portEdge q = f →
        M.SegmentIntact S (M.portEdge (ports p).val) →
        Relation.ReflTransGen M.OSerialNext
          (M.portEdge (ports p).val) (M.portEdge (ports q).val) := by
    intro e f reach
    induction reach with
    | refl =>
        intro p q first last intact
        have equal : M.portEdge (ports p).val = M.portEdge (ports q).val :=
          (fiber p q intact).mp (first.trans last.symm)
        simpa only [equal] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen M.OSerialNext
            (M.portEdge (ports q).val) (M.portEdge (ports q).val))
    | @tail middle finish prior step ih =>
        intro p q first last intact
        obtain ⟨r, s, rEdge, sEdge, oldStep⟩ := nativeStep step
        have before := ih p r first rEdge intact
        have intactR := (along before).mp intact
        have intactS := (along (Relation.ReflTransGen.single oldStep)).mp intactR
        have equal : M.portEdge (ports s).val = M.portEdge (ports q).val :=
          (fiber s q intactS).mp (sEdge.trans last.symm)
        simpa only [equal] using before.tail oldStep
  have nativeBackward : ∀ {e f : F.incidence.Edge},
      Relation.ReflTransGen F.incidence.OSerialNext e f →
      ∀ p q : F.incidence.Port,
        F.incidence.portEdge p = e → F.incidence.portEdge q = f →
        M.SegmentIntact S (M.portEdge (ports q).val) →
        Relation.ReflTransGen M.OSerialNext
          (M.portEdge (ports p).val) (M.portEdge (ports q).val) := by
    intro e f reach
    induction reach using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro p q first last intact
        have equal : M.portEdge (ports q).val = M.portEdge (ports p).val :=
          (fiber q p intact).mp (last.trans first.symm)
        simpa only [equal] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen M.OSerialNext
            (M.portEdge (ports p).val) (M.portEdge (ports p).val))
    | @head start middle step suffix ih =>
        intro p q first last intact
        obtain ⟨r, s, rEdge, sEdge, oldStep⟩ := nativeStep step
        have after := ih s q sEdge last intact
        have intactS := (along after).mpr intact
        have intactR := (along (Relation.ReflTransGen.single oldStep)).mpr intactS
        have equal : M.portEdge (ports r).val = M.portEdge (ports p).val :=
          (fiber r p intactR).mp (rEdge.trans first.symm)
        simpa only [equal] using Relation.ReflTransGen.head oldStep after
  have originalForward : ∀ {e f : M.Edge},
      Relation.ReflTransGen M.OSerialNext e f →
      ∀ p q : F.incidence.Port,
        M.portEdge (ports p).val = e → M.portEdge (ports q).val = f →
        M.SegmentIntact S e →
        Relation.ReflTransGen F.incidence.OSerialNext
          (F.incidence.portEdge p) (F.incidence.portEdge q) := by
    intro e f reach
    induction reach with
    | refl =>
        intro p q first last intact
        have atFirst : M.SegmentIntact S (M.portEdge (ports p).val) := by
          rw [first]
          exact intact
        have equal : F.incidence.portEdge p = F.incidence.portEdge q :=
          (fiber p q atFirst).mpr (first.trans last.symm)
        simpa only [equal] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen F.incidence.OSerialNext
            (F.incidence.portEdge q) (F.incidence.portEdge q))
    | @tail middle finish prior step ih =>
        intro p q first last intact
        have intactMiddle := (along prior).mp intact
        obtain ⟨r, s, rEdge, sEdge, newStep⟩ := originalStep step intactMiddle
        have before := ih p r first rEdge intact
        have intactS : M.SegmentIntact S (M.portEdge (ports s).val) := by
          rw [sEdge]
          exact (along (Relation.ReflTransGen.single step)).mp intactMiddle
        have equal : F.incidence.portEdge s = F.incidence.portEdge q :=
          (fiber s q intactS).mpr (sEdge.trans last.symm)
        simpa only [equal] using before.tail newStep
  have originalBackward : ∀ {e f : M.Edge},
      Relation.ReflTransGen M.OSerialNext e f →
      ∀ p q : F.incidence.Port,
        M.portEdge (ports p).val = e → M.portEdge (ports q).val = f →
        M.SegmentIntact S f →
        Relation.ReflTransGen F.incidence.OSerialNext
          (F.incidence.portEdge p) (F.incidence.portEdge q) := by
    intro e f reach
    induction reach using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro p q first last intact
        have atLast : M.SegmentIntact S (M.portEdge (ports q).val) := by
          rw [last]
          exact intact
        have equal : F.incidence.portEdge q = F.incidence.portEdge p :=
          (fiber q p atLast).mpr (last.trans first.symm)
        simpa only [equal] using
          (Relation.ReflTransGen.refl : Relation.ReflTransGen F.incidence.OSerialNext
            (F.incidence.portEdge p) (F.incidence.portEdge p))
    | @head start middle step suffix ih =>
        intro p q first last intact
        have intactMiddle := (along suffix).mpr intact
        have intactStart := (along (Relation.ReflTransGen.single step)).mpr intactMiddle
        obtain ⟨r, s, rEdge, sEdge, newStep⟩ := originalStep step intactStart
        have after := ih s q sEdge last intact
        have intactR : M.SegmentIntact S (M.portEdge (ports r).val) := by
          rw [rEdge]
          exact intactStart
        have equal : F.incidence.portEdge r = F.incidence.portEdge p :=
          (fiber r p intactR).mpr (rEdge.trans first.symm)
        simpa only [equal] using Relation.ReflTransGen.head newStep after
  change ∀ p q : F.incidence.Port,
    M.SegmentIntact S (M.portEdge (ports p).val) →
    ((Relation.ReflTransGen F.incidence.OSerialNext
        (F.incidence.portEdge p) (F.incidence.portEdge q) ↔
      Relation.ReflTransGen M.OSerialNext
        (M.portEdge (ports p).val) (M.portEdge (ports q).val)) ∧
     (Relation.ReflTransGen F.incidence.OSerialNext
        (F.incidence.portEdge q) (F.incidence.portEdge p) ↔
      Relation.ReflTransGen M.OSerialNext
        (M.portEdge (ports q).val) (M.portEdge (ports p).val)))
  intro p q intact
  constructor
  · constructor
    · intro reach
      exact nativeForward reach p q rfl rfl intact
    · intro reach
      exact originalForward reach p q rfl rfl intact
  · constructor
    · intro reach
      exact nativeBackward reach q p rfl rfl intact
    · intro reach
      exact originalBackward reach q p rfl rfl intact

/-- Visibility from an intact original segment is exactly preserved in the
actual standalone fixed output under its literal atom and port decoders. -/
theorem p1218_stageFour_fixed_state_intact_sees_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wellFormed Sᶜ false
    let atoms := generalCutOutputAtomEquiv data wellFormed Sᶜ false
    let ports := generalCutOutputPortEquiv data wellFormed Sᶜ false
    ∀ (p : F.incidence.Port) (a : F.incidence.Atom),
      M.SegmentIntact S (M.portEdge (ports p).val) →
      (F.incidence.SeesAtom p a ↔
        M.SeesAtom (ports p).val (atoms a).val) := by
  classical
  let M := data.incidence
  let F := generalCutOutputData data wellFormed Sᶜ false
  let atoms := generalCutOutputAtomEquiv data wellFormed Sᶜ false
  let ports := generalCutOutputPortEquiv data wellFormed Sᶜ false
  change ∀ (p : F.incidence.Port) (a : F.incidence.Atom),
    M.SegmentIntact S (M.portEdge (ports p).val) →
    (F.incidence.SeesAtom p a ↔ M.SeesAtom (ports p).val (atoms a).val)
  intro p a intact
  obtain ⟨_, owner, sides, _, _⟩ := fixedIntact_output_decoder data wellFormed S
  have chains := fixedIntact_anchored_chains data wellFormed S p
  constructor
  · intro sees
    rcases sees with ⟨side, low, incident, reach⟩ | ⟨side, high, incident, reach⟩
    · obtain ⟨q, target, qside, qedge⟩ :=
        (F.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
      refine Or.inl ⟨(sides p).symm.trans side, M.portEdge (ports q).val, ?_, ?_⟩
      · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
        exact ⟨(ports q).val,
          (owner q).trans (congrArg (fun b => (atoms b).val) target),
          (sides q).symm.trans qside, rfl⟩
      · apply ((chains q intact).2).mp
        rwa [qedge]
    · obtain ⟨q, target, qside, qedge⟩ :=
        (F.incidence.edgeAtAtomOnSide_iff _ _ _).mp incident
      refine Or.inr ⟨(sides p).symm.trans side, M.portEdge (ports q).val, ?_, ?_⟩
      · apply (M.edgeAtAtomOnSide_iff _ _ _).mpr
        exact ⟨(ports q).val,
          (owner q).trans (congrArg (fun b => (atoms b).val) target),
          (sides q).symm.trans qside, rfl⟩
      · apply ((chains q intact).1).mp
        rwa [qedge]
  · intro sees
    rcases sees with ⟨side, low, incident, reach⟩ | ⟨side, high, incident, reach⟩
    · obtain ⟨q, target, qside, qedge⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp incident
      have retained : decide (M.portAtom q ∈ Sᶜ) = false := by
        rw [target]
        exact (atoms a).property
      let native := ports.symm ⟨q, retained⟩
      have decoded : (ports native).val = q :=
        congrArg Subtype.val (ports.apply_symm_apply ⟨q, retained⟩)
      have nativeOwner : F.incidence.portAtom native = a := by
        apply atoms.injective
        apply Subtype.ext
        calc
          (atoms (F.incidence.portAtom native)).val =
              M.portAtom (ports native).val := (owner native).symm
          _ = M.portAtom q := congrArg M.portAtom decoded
          _ = (atoms a).val := target
      refine Or.inl ⟨(sides p).trans side, F.incidence.portEdge native, ?_, ?_⟩
      · apply (F.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        refine ⟨native, nativeOwner, ?_, rfl⟩
        exact (sides native).trans ((congrArg M.portSide decoded).trans qside)
      · apply ((chains native intact).2).mpr
        rwa [decoded, qedge]
    · obtain ⟨q, target, qside, qedge⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp incident
      have retained : decide (M.portAtom q ∈ Sᶜ) = false := by
        rw [target]
        exact (atoms a).property
      let native := ports.symm ⟨q, retained⟩
      have decoded : (ports native).val = q :=
        congrArg Subtype.val (ports.apply_symm_apply ⟨q, retained⟩)
      have nativeOwner : F.incidence.portAtom native = a := by
        apply atoms.injective
        apply Subtype.ext
        calc
          (atoms (F.incidence.portAtom native)).val =
              M.portAtom (ports native).val := (owner native).symm
          _ = M.portAtom q := congrArg M.portAtom decoded
          _ = (atoms a).val := target
      refine Or.inr ⟨(sides p).trans side, F.incidence.portEdge native, ?_, ?_⟩
      · apply (F.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
        refine ⟨native, nativeOwner, ?_, rfl⟩
        exact (sides native).trans ((congrArg M.portSide decoded).trans qside)
      · apply ((chains native intact).1).mpr
        rwa [decoded, qedge]

end Boltzmann.Molecule.RawIncidence
