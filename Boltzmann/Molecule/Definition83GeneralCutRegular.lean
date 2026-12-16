module

public import Boltzmann.Molecule.Definition812GeneralCutStarCarrier
public import Boltzmann.Molecule.Cutting.CutRegular

/-!
# Lemma 8.5 for the actual endpoint-exact general-cut incidence

Locked source: Definition 8.2 and Definition 8.3, printed page 68;
Lemma 8.5 and its proof, printed pages 69--70; Remark 7.7, page 67.
Regularity means that every fixed end at an O-atom has a serial free end.
The choice of which member of an O-simple-pair is above is not constrained.

Original fixed/free pairs are inherited literally. A new fixed port uses
its ORIGINAL serial partner. If that partner belongs to an original bond,
the exact original atom/side coordinates give the internal free-top case;
the lowest-endpoint fixed-top case cannot have a bottom bond partner. If
the partner is an inherited end, original regularity and the two genuinely
different atoms in the affected class make that end free. This includes
both inherited endpoint directions, without inventing missing bond ports.

The proof uses actual serial-component relining and never identifies the
new edge forms with the endpoint-insensitive legacy `portForm` convention.
No output regularity, local simple-pair, or new incidence premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegular

open Definition812OrderedCut Incidence OriginalPortBridge OriginalCutIncidence
open AffectedSegmentPorts OriginalCutArity GeneralCutRaw GeneralCutLinePath
open GeneralCutStarData

noncomputable section

variable {M : RawIncidence}

/-- If both serial sides are original bond ports, a newly fixed member
has a free partner. The bottom-endpoint exception is excluded by the
partner's actual bottom-port bound, not by an extra endpoint hypothesis. -/
theorem ordered_free_partner_of_fixed {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (first second : OrderedPort q)
    (sameAtom : Incidence.portAtom first = Incidence.portAtom second)
    (opposite : Incidence.portSide first ≠ Incidence.portSide second)
    (fixedForm : EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty first) =
      .nonemptyEnd .fixed) :
    EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty second) = .nonemptyEnd .free := by
  classical
  obtain ⟨fixed, fixedEdge⟩ : ∃ fixed : FixedCopy A,
      Incidence.portEdge A nonempty first = Sum.inr fixed := by
    cases shape : Incidence.portEdge A nonempty first with
    | inl output =>
        exact False.elim (orderedOutput_not_fixed A nonempty output
          (by simpa only [shape] using fixedForm))
    | inr fixed => exact ⟨fixed, rfl⟩
  have firstEq := (portEdge_eq_fixed_iff A nonempty fixed first).mp fixedEdge
  subst first
  rcases second with ⟨⟨atom, side⟩, valid⟩
  by_cases bounded : fixed.val.val < q
  · simp only [fixedCopyPort, dite_eq_left bounded, Incidence.portAtom, bottomPort] at sameAtom
    simp only [fixedCopyPort, dite_eq_left bounded, Incidence.portSide, bottomPort] at opposite
    subst atom
    cases side with
    | bottom => exact False.elim (opposite rfl)
    | top =>
        change 0 < fixed.val.val at valid
        change EdgeFormData.edgeForm A nonempty
          (Incidence.portEdge A nonempty (topPort fixed.val valid)) = _
        rw [portEdge_unselected_internal_top A nonempty fixed.val fixed.property valid bounded]
        rfl
  · simp only [fixedCopyPort, dite_eq_right bounded, Incidence.portAtom, topPort] at sameAtom
    simp only [fixedCopyPort, dite_eq_right bounded, Incidence.portSide, topPort] at opposite
    subst atom
    cases side with
    | bottom => exact False.elim (bounded valid)
    | top => exact False.elim (opposite rfl)

/-- The ordered simple-pair fact holds on the literal original bond-port
carrier because both the atom and the side readers have exact inverses. -/
theorem actual_bond_free_partner_of_fixed
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (segment : M.OvSegment) (hmax : segment.IsMaximal)
    (nonemptyAtoms : (M.segmentAtoms segment.firstEdge).Nonempty)
    (selection : Finset M.Atom)
    (selected : (selection ∩ M.segmentAtoms segment.firstEdge).Nonempty)
    (first second : OriginalBondPort segment)
    (sameAtom : M.portAtom first.val = M.portAtom second.val)
    (opposite : M.portSide first.val ≠ M.portSide second.val)
    (fixedForm : originalBondCutEdgeForm hpath hacyclic segment hmax nonemptyAtoms selection selected
      (originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected first) =
        .nonemptyEnd .fixed) :
    originalBondCutEdgeForm hpath hacyclic segment hmax nonemptyAtoms selection selected
      (originalBondCutPortEdge hpath hacyclic segment hmax nonemptyAtoms selection selected second) =
        .nonemptyEnd .free := by
  let coordinates := orderedOriginalBondPortEquiv hpath segment
  have sameIndex : Incidence.portAtom (coordinates.symm first) = Incidence.portAtom (coordinates.symm second) := by
    apply (atomBondCountIndexEquiv hpath hacyclic segment hmax nonemptyAtoms).injective
    apply Subtype.ext
    exact (orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms first).trans
      (sameAtom.trans
        (orderedOriginalBondPortEquiv_symm_atom hpath hacyclic segment hmax nonemptyAtoms second).symm)
  have differentSide : Incidence.portSide (coordinates.symm first) ≠ Incidence.portSide (coordinates.symm second) := by
    simpa only [Incidence.portSide, coordinates, orderedOriginalBondPortEquiv_symm_side] using opposite
  exact ordered_free_partner_of_fixed _ _ (coordinates.symm first) (coordinates.symm second)
    sameIndex differentSide fixedForm

/-- The original path supplies a serial port in the opposite direction,
including when that port belongs to an inherited end. -/
theorem exists_original_serial_port (hpath : M.LinePathWellFormed) (port : M.Port) :
    ∃ partner : M.Port, M.SerialPortsAt port partner := by
  cases side : M.portSide port with
  | bottom =>
      obtain ⟨upper, serial⟩ := M.exists_serialAt_upper hpath
        ((M.edgeAtAtomOnSide_iff (M.portAtom port) .bottom (M.portEdge port)).mpr
          ⟨port, rfl, side, rfl⟩)
      obtain ⟨partner, atomEq, partnerSide, edgeEq⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
      refine ⟨partner, atomEq.symm, ?_, ?_⟩
      · simp only [side, partnerSide, ne_eq, reduceCtorEq, not_false_eq_true]
      · rw [edgeEq]
        exact serial.2.2
  | top =>
      obtain ⟨lower, serial⟩ := M.exists_serialAt_lower hpath
        ((M.edgeAtAtomOnSide_iff (M.portAtom port) .top (M.portEdge port)).mpr
          ⟨port, rfl, side, rfl⟩)
      obtain ⟨partner, atomEq, partnerSide, edgeEq⟩ :=
        (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
      refine ⟨partner, atomEq.symm, ?_, ?_⟩
      · simp only [side, partnerSide, ne_eq, reduceCtorEq, not_false_eq_true]
      · rw [edgeEq]
        exact serial.2.2.symm

/-- Original regularity supplies the literal free partner of an original
fixed port, without choosing an orientation for the simple pair. -/
theorem original_fixed_port_free_partner (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (port : M.Port) (kind : M.atomKind (M.portAtom port) = .O)
    (fixedForm : M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed) :
    ∃ partner : M.Port, M.SerialPortsAt port partner ∧
      M.edgeForm (M.portEdge partner) = .nonemptyEnd .free := by
  have atAtom : M.IsFixedEndAt (M.portAtom port) (M.portEdge port) :=
    ⟨(M.mem_edgesAtAtom _ _).mpr ⟨port, rfl, rfl⟩, fixedForm⟩
  obtain ⟨freeEdge, _, freeForm, serial | serial⟩ := hreg _ kind _ atAtom
  · obtain ⟨original, _, originalSide, originalEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
    have same := M.nonemptyEnd_unique_port hpath fixedForm originalEdge (rfl : M.portEdge port = _)
    obtain ⟨partner, atomEq, partnerSide, partnerEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
    have portSide : M.portSide port = .bottom := same ▸ originalSide
    refine ⟨partner, ⟨atomEq.symm, ?_, ?_⟩, ?_⟩
    · simp only [portSide, partnerSide, ne_eq, reduceCtorEq, not_false_eq_true]
    · rw [partnerEdge]
      exact serial.2.2
    · rw [partnerEdge]
      exact freeForm
  · obtain ⟨original, _, originalSide, originalEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp serial.2.1
    have same := M.nonemptyEnd_unique_port hpath fixedForm originalEdge (rfl : M.portEdge port = _)
    obtain ⟨partner, atomEq, partnerSide, partnerEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp serial.1
    have portSide : M.portSide port = .top := same ▸ originalSide
    refine ⟨partner, ⟨atomEq.symm, ?_, ?_⟩, ?_⟩
    · simp only [portSide, partnerSide, ne_eq, reduceCtorEq, not_false_eq_true]
    · rw [partnerEdge]
      exact serial.2.2.symm
    · rw [partnerEdge]
      exact freeForm

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- Original serial port pairs remain actual serial pairs after the new
edge incidence and actual serial-component relining. -/
theorem generalCutIncidence_serialPair_of_original_ports (first second : M.Port)
    (serial : M.SerialPortsAt first second) :
    (generalCutIncidence hpath hacyclic selection).SerialPairAt (M.portAtom first)
      ((generalCutIncidence hpath hacyclic selection).portEdge first)
      ((generalCutIncidence hpath hacyclic selection).portEdge second) := by
  cases firstSide : M.portSide first with
  | bottom =>
      have secondSide : M.portSide second = .top := by
        cases side : M.portSide second with
        | bottom => exact False.elim (serial.2.1 (firstSide.trans side.symm))
        | top => rfl
      apply Or.inl
      apply ((generalCutRaw hpath hacyclic selection).toyCutReline_serialAt _ _ _).mpr
      refine ⟨?_, ?_, ?_⟩
      · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨first, rfl, firstSide, rfl⟩
      · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨second, serial.1.symm, secondSide, rfl⟩
      · rw [generalCutRaw_port_oldLine, generalCutRaw_port_oldLine]
        exact serial.2.2
  | top =>
      have secondSide : M.portSide second = .bottom := by
        cases side : M.portSide second with
        | bottom => rfl
        | top => exact False.elim (serial.2.1 (firstSide.trans side.symm))
      apply Or.inr
      apply ((generalCutRaw hpath hacyclic selection).toyCutReline_serialAt _ _ _).mpr
      refine ⟨?_, ?_, ?_⟩
      · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨second, serial.1.symm, secondSide, rfl⟩
      · exact ((generalCutRaw hpath hacyclic selection).edgeAtAtomOnSide_iff _ _ _).mpr
          ⟨first, rfl, firstSide, rfl⟩
      · rw [generalCutRaw_port_oldLine, generalCutRaw_port_oldLine]
        exact serial.2.2.symm

private theorem originalBondPort_sameClass_mem
    (edgeClass : AffectedOriginalClass hpath selection)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val))
    (partner : M.Port)
    (sameClass : M.SameMaximalOvSegment (M.portEdge port.val) (M.portEdge partner)) :
    M.portEdge partner ∈ (canonicalOriginalSegment hpath edgeClass.val).edges := by
  obtain ⟨bond, edgeEq⟩ := port.property
  have member : M.portEdge port.val ∈ (canonicalOriginalSegment hpath edgeClass.val).edges := by
    rw [edgeEq]
    exact (mem_bondsInSegment _ bond.val).mp bond.property
  apply List.mem_toFinset.mp
  rw [(canonicalOriginalSegment_isMaximal hpath edgeClass.val).edges_toFinset_eq_maximalOvSegmentEdges_of_mem
    hpath member]
  exact (M.mem_maximalOvSegmentEdges _ _).mpr sameClass

/-- An inherited nonbond end in an affected original class must be free.
The two distinct source atoms are supplied by the actual mixed selection. -/
theorem affected_inherited_partner_free (hreg : M.IsRegular)
    (edgeClass : AffectedOriginalClass hpath selection)
    (port : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val))
    (partner : M.Port)
    (sameClass : M.SameMaximalOvSegment (M.portEdge port.val) (M.portEdge partner))
    (nonbond : M.edgeForm (M.portEdge partner) ≠ .bond) :
    M.edgeForm (M.portEdge partner) = .nonemptyEnd .free := by
  obtain ⟨chosen, chosenMember, chosenIn⟩ := edgeClass.property.1
  obtain ⟨other, otherMember, otherOut⟩ := edgeClass.property.2
  have distinct : chosen ≠ other := by
    intro same
    exact otherOut (same ▸ chosenIn)
  have partnerMember := originalBondPort_sameClass_mem hpath selection edgeClass port partner sameClass
  have notFixed := M.edgeForm_ne_fixed_of_two_atoms hpath hreg chosenMember otherMember distinct
    ((canonicalOriginalSegment hpath edgeClass.val).sameMaximalOvSegment_firstEdge_of_mem partnerMember)
  cases form : M.edgeForm (M.portEdge partner) with
  | bond => exact False.elim (nonbond form)
  | emptyEnd =>
      have member : partner ∈ M.portsOfEdge (M.portEdge partner) :=
        (M.mem_portsOfEdge _ _).mpr rfl
      rw [M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity form] at member
      exact False.elim (Finset.notMem_empty _ member)
  | nonemptyEnd status =>
      cases status with
      | fixed => exact False.elim (notFixed form)
      | free => rfl

/-- Every new fixed O-port has a free original serial partner in the
actual new incidence, including both possible inherited endpoint directions. -/
theorem generalCutRaw_fixed_port_free_partner (hreg : M.IsRegular)
    (port : M.Port) (kind : M.atomKind (M.portAtom port) = .O)
    (fixedForm : (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge port) = .nonemptyEnd .fixed) :
    ∃ partner : M.Port, M.SerialPortsAt port partner ∧
      (generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge partner) = .nonemptyEnd .free := by
  classical
  by_cases affected : OriginalPortAffected hpath selection port
  · let edgeClass : AffectedOriginalClass hpath selection :=
      ⟨M.maximalOvSegmentOf (M.portEdge port), affected.2⟩
    let localPort : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val) :=
      affectedPortInCanonicalSegment hpath selection port affected
    have localFixed : originalBondCutEdgeForm hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        selection (affectedClass_selected_nonempty hpath selection edgeClass)
        (affectedClassPortEdge hpath hacyclic selection edgeClass localPort) = .nonemptyEnd .fixed := by
      change (generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge localPort.val) = _ at fixedForm
      rw [generalCutRaw_portEdge_affected hpath hacyclic selection ⟨edgeClass, localPort⟩,
        generalCutRaw_edgeForm_named] at fixedForm
      exact fixedForm
    obtain ⟨partner, serial⟩ := exists_original_serial_port hpath port
    have sameClass := M.sameMaximalOvSegment_of_serialPortsAt kind serial
    refine ⟨partner, serial, ?_⟩
    by_cases partnerBond : M.edgeForm (M.portEdge partner) = .bond
    · let bond : M.BondEdge := ⟨M.portEdge partner, partnerBond⟩
      have member : bond ∈ (canonicalOriginalSegment hpath edgeClass.val).bondsInSegment := by
        apply (mem_bondsInSegment _ bond).mpr
        exact originalBondPort_sameClass_mem hpath selection edgeClass localPort partner sameClass
      let localPartner : OriginalBondPort (canonicalOriginalSegment hpath edgeClass.val) :=
        ⟨partner, ⟨⟨bond, member⟩, rfl⟩⟩
      have localFree := actual_bond_free_partner_of_fixed hpath hacyclic
        (canonicalOriginalSegment hpath edgeClass.val)
        (canonicalOriginalSegment_isMaximal hpath edgeClass.val)
        (affectedClass_atoms_nonempty hpath selection edgeClass)
        selection (affectedClass_selected_nonempty hpath selection edgeClass)
        localPort localPartner serial.1 serial.2.1 localFixed
      change (generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge localPartner.val) = _
      rw [generalCutRaw_portEdge_affected hpath hacyclic selection ⟨edgeClass, localPartner⟩,
        generalCutRaw_edgeForm_named]
      exact localFree
    · rw [generalCutRaw_inherited_portForm hpath hacyclic selection partner partnerBond]
      exact affected_inherited_partner_free hpath selection hreg edgeClass localPort partner
        sameClass partnerBond
  · have oldFixed : M.edgeForm (M.portEdge port) = .nonemptyEnd .fixed := by
      rw [generalCutRaw_portEdge_untouched hpath hacyclic selection port affected,
        generalCutRaw_untouched_edgeForm] at fixedForm
      exact fixedForm
    obtain ⟨partner, serial, freeForm⟩ := original_fixed_port_free_partner hpath hreg port kind oldFixed
    refine ⟨partner, serial, ?_⟩
    have nonbond : M.edgeForm (M.portEdge partner) ≠ .bond := by simp only [freeForm, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [generalCutRaw_inherited_portForm hpath hacyclic selection partner nonbond]
    exact freeForm

/-- Lemma 8.5 for the actually constructed endpoint-exact general cut.
The source regularity is the only regularity premise. -/
theorem generalCutIncidence_isRegular (hreg : M.IsRegular) :
    (generalCutIncidence hpath hacyclic selection).IsRegular := by
  intro atom kind edge fixedAt
  obtain ⟨port, atomEq, edgeEq⟩ :=
    ((generalCutIncidence hpath hacyclic selection).mem_edgesAtAtom atom edge).mp fixedAt.1
  change M.portAtom port = atom at atomEq
  change (generalCutRaw hpath hacyclic selection).portEdge port = edge at edgeEq
  have portKind : M.atomKind (M.portAtom port) = .O := by
    change M.atomKind atom = .O at kind
    simpa only [atomEq] using kind
  have fixedForm : (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge port) = .nonemptyEnd .fixed := by
    change (generalCutIncidence hpath hacyclic selection).edgeForm
      ((generalCutIncidence hpath hacyclic selection).portEdge port) = _
    rw [edgeEq]
    exact fixedAt.2
  obtain ⟨partner, serial, freeForm⟩ :=
    generalCutRaw_fixed_port_free_partner hpath hacyclic selection hreg port portKind fixedForm
  refine ⟨(generalCutIncidence hpath hacyclic selection).portEdge partner,
    fixedAt.2, freeForm, ?_⟩
  have paired := generalCutIncidence_serialPair_of_original_ports
    hpath hacyclic selection port partner serial
  simpa only [atomEq, edgeEq] using paired

end
end Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegular
