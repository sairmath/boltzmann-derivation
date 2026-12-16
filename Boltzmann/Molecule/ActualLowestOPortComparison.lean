module

public import Boltzmann.Molecule.Definition83GeneralCutRegular
public import Boltzmann.Molecule.Definition83GeneralCutComponents
public import Boltzmann.Molecule.Cutting.CutComponent

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# (P8.18): the two edge-form conventions at an unselected lowest O endpoint

Locked source: arXiv:2408.07818v3, Definition 8.3(2b), printed page 68:
"if `n⁻ ∈ σ∖A`, draw a top fixed end at `n⁻`".

This file is a CONDITIONAL comparison, on one raw incidence `M`, one cut
selection, and the SAME original ports, of the two conventions present in
the repository for the edge form left at an unselected O-atom `n⁻` that is
the lowest endpoint of a maximal ov-segment broken by a cut:

* (L) the legacy skeleton `RawIncidence.CutComponent.brokenForm` /
  `RawIncidence.portForm` (Cutting/CutComponent.lean, Cutting/Cut.lean): at
  EVERY O-atom port of a broken segment the interior simple-pair rule is
  applied uniformly, bottom port ↦ fixed, top port ↦ free;
* (D) the data side actually consumed by the cut trees: the ordered cut
  model `Definition812OrderedCut.Incidence.portEdge` assembled into
  `GeneralCutRaw.generalCutRaw` / `generalCutIncidence` /
  `MoleculeData.GeneralCutData.generalCutData`, which puts the NEW fixed
  copy on the top bond port of the unselected lowest endpoint
  (`portEdge_unselected_bottom_endpoint_top`, `EdgeFormData.edgeForm`) and
  keeps the inherited bottom end at that atom literally
  (`generalCutRaw_inherited_portForm`).

What is proved: on the serial pair `{p, q}` at `n⁻` (`p` the top bond
port, `q` the bottom port), the legacy side gives `(p ↦ free, q ↦ fixed)`
and the data side gives `(p ↦ fixed, q ↦ inherited end)`, and under the
lowest-endpoint hypothesis the inherited end at `q` is NOT a bond; under
source regularity `M.IsRegular` it is free. So both conventions put exactly
one fixed and one free end on the pair, with the two roles EXCHANGED.

What is NOT claimed: under source regularity this is a canonicalization
difference inside the O-atom simple pair at the lowest endpoint (the legacy
skeleton applies the interior rule bottom-fixed/top-free uniformly; the
paper's (2b) and the data side put the new fixed end on top and keep the
inherited bottom end); without `M.IsRegular` only `pair_exchange` holds,
i.e. the data side keeps whatever inherited end sits at `q`. It is not a
proof of a production bug, not a claim about the paper, and no integral or
measure identity is asserted.

Naming of `n⁻`: the lowest endpoint is expressed here through the ordered
coordinates of the segment (`orderedIndex = Fin.last q`, equivalently
`lowestAtom = portAtom p` by `lowest_iff`), i.e. the last atom of
`OvSegment.atomsHighToLow`, which is the reading of the ordered cut model
and of the paper's text.  The production notion `OvSegment.lowestAtoms`
(Cutting/SegmentOrder.lean, the atom carrying the segment's first edge on
its top side) is EMPTY in exactly this O-atom case, because the segment's
first edge is then the inherited end below `n⁻` (`partner_nonbond`), and
the legacy files classify that atom as interior; this disagreement between
the two production spellings of `n⁻` is part of the convention difference
classified here, not an extra hypothesis. The legacy skeleton is used by the
P8.18 scratch group only as an ordered cutting schedule (atom blocks and
selections); every port form and phase reader there comes from the data
side. Production `brokenForm` is not modified.
-/

namespace Boltzmann.Molecule.ActualProfileCutTree.P818.LowestO

open Boltzmann.Molecule.RawIncidence
open Boltzmann.Molecule.RawIncidence.OvSegment
open Boltzmann.Molecule.RawIncidence.OvSegment.AffectedSegmentPorts
open Boltzmann.Molecule.RawIncidence.OvSegment.OriginalPortBridge
open Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutIncidence
open Boltzmann.Molecule.RawIncidence.OvSegment.OriginalCutArity
open Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRaw
open Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutLinePath
open Boltzmann.Molecule.RawIncidence.OvSegment.GeneralCutRegular
open Boltzmann.Molecule.Definition812OrderedCut
open Boltzmann.Molecule.MoleculeData.GeneralCutData
open Boltzmann.Molecule.MoleculeData.GeneralCutComponents

noncomputable section

variable {M : RawIncidence}

/-! ## 1. The legacy skeleton at an O-atom of a broken segment -/

/-- The remainder of the whole molecule after cutting `A` off as free is
dead on every edge whose maximal ov-segment meets `A`. -/
theorem whole_remainder_dead (A : Finset M.Atom) (e : M.Edge)
    (broken : ∃ a ∈ A, a ∈ M.segmentAtoms e) :
    ((CutComponent.whole M).remainder A).dead e :=
  Or.inr broken

/-- **(L) top port.** The legacy component convention puts a FREE end on the
top port of any O-atom of a broken segment. -/
theorem legacy_top_free (A : Finset M.Atom) (p : M.Port)
    (kind : M.atomKind (M.portAtom p) = .O) (side : M.portSide p = .top)
    (broken : ∃ a ∈ A, a ∈ M.segmentAtoms (M.portEdge p)) :
    ((CutComponent.whole M).remainder A).portForm p = .nonemptyEnd .free := by
  rw [CutComponent.portForm_of_dead _ (whole_remainder_dead A _ broken)]
  simp [CutComponent.brokenForm, kind, side]

/-- The same statement for the legacy `RawIncidence.portForm` with the
surviving set `univ \ A`. -/
theorem legacy_portForm_top_free (A : Finset M.Atom) (p : M.Port)
    (kind : M.atomKind (M.portAtom p) = .O) (side : M.portSide p = .top)
    (broken : ∃ a ∈ A, a ∈ M.segmentAtoms (M.portEdge p)) :
    M.portForm (Finset.univ \ A) p = .nonemptyEnd .free := by
  apply M.portForm_of_broken_oAtom_top _ kind side
  intro intact
  obtain ⟨a, ha, hae⟩ := broken
  have := intact hae
  rw [Finset.mem_sdiff] at this
  exact this.2 ha

/-- **(L) bottom port.** At the same O-atom, the serial bottom port lies on
the same broken maximal ov-segment, so the legacy convention converts
whatever it carried into a FIXED end. -/
theorem legacy_bottom_fixed (A : Finset M.Atom) (p q : M.Port)
    (kind : M.atomKind (M.portAtom p) = .O)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (broken : ∃ a ∈ A, a ∈ M.segmentAtoms (M.portEdge p)) :
    ((CutComponent.whole M).remainder A).portForm q = .nonemptyEnd .fixed := by
  have same := M.sameMaximalOvSegment_of_serialPortsAt kind serial
  have dead : ((CutComponent.whole M).remainder A).dead (M.portEdge q) :=
    ((CutComponent.whole M).remainder A).dead_congr same (whole_remainder_dead A _ broken)
  rw [CutComponent.portForm_of_dead _ dead]
  have qkind : M.atomKind (M.portAtom q) = .O := serial.1 ▸ kind
  simp [CutComponent.brokenForm, qkind, qside]

/-- The same statement for the legacy `RawIncidence.portForm`. -/
theorem legacy_portForm_bottom_fixed (A : Finset M.Atom) (p q : M.Port)
    (kind : M.atomKind (M.portAtom p) = .O)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (broken : ∃ a ∈ A, a ∈ M.segmentAtoms (M.portEdge p)) :
    M.portForm (Finset.univ \ A) q = .nonemptyEnd .fixed := by
  have same := M.sameMaximalOvSegment_of_serialPortsAt kind serial
  have qkind : M.atomKind (M.portAtom q) = .O := serial.1 ▸ kind
  apply M.portForm_of_broken_oAtom_bottom _ qkind qside
  intro intact
  obtain ⟨a, ha, hae⟩ := broken
  rw [M.segmentAtoms_congr same] at hae
  have := intact hae
  rw [Finset.mem_sdiff] at this
  exact this.2 ha

/-! ## 2. Ordered-model facts at the lowest unselected endpoint -/

/-- An ordered bottom port lies strictly above the lowest atom. -/
theorem orderedPort_bottom_lt {q : ℕ} (port : Incidence.OrderedPort q)
    (side : port.val.2 = .bottom) : port.val.1.val < q := by
  rcases port with ⟨⟨atom, s⟩, valid⟩
  cases s with
  | bottom => exact valid
  | top => exact absurd side (by simp)

/-- **(D) ordered model.** The top port of an unselected atom that is the
lowest atom (`¬ index < q`) carries a FIXED copy. -/
theorem ordered_top_unselected_lowest_fixed {q : ℕ}
    (A : Finset (Fin (q + 1))) (nonempty : A.Nonempty)
    (port : Incidence.OrderedPort q) (side : port.val.2 = .top)
    (unselected : port.val.1 ∉ A) (lowest : ¬ port.val.1.val < q) :
    EdgeFormData.edgeForm A nonempty (Incidence.portEdge A nonempty port) =
      .nonemptyEnd .fixed := by
  rcases port with ⟨⟨atom, s⟩, valid⟩
  cases s with
  | bottom => exact absurd side (by simp)
  | top =>
      change 0 < atom.val at valid
      change EdgeFormData.edgeForm A nonempty
        (Incidence.portEdge A nonempty (Incidence.topPort atom valid)) = _
      rw [Incidence.portEdge_unselected_bottom_endpoint_top A nonempty atom unselected valid lowest]
      rfl

/-! ## 3. Coordinates of an affected original port -/

section Coordinates

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- The affected class of an affected original port. -/
def portClass (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    AffectedOriginalClass hpath selection :=
  ⟨M.maximalOvSegmentOf (M.portEdge p), affected.2⟩

/-- The canonical oriented representative of the maximal ov-segment of the
edge at `p`. -/
abbrev segmentOf (p : M.Port) : M.OvSegment :=
  canonicalOriginalSegment hpath (M.maximalOvSegmentOf (M.portEdge p))

/-- `q`: the number of original bonds of that segment; atoms are `Fin (q + 1)`
listed high to low, so the lowest atom `n⁻` has index `q = Fin.last q`. -/
abbrev bondCount (p : M.Port) : ℕ := (bondEdgesHighToLow (segmentOf hpath p)).length

/-- The literal affected port as an original bond port of its segment. -/
abbrev localPort (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    OriginalBondPort (segmentOf hpath p) :=
  affectedPortInCanonicalSegment hpath selection p affected

/-- The ordered index of the atom of an affected original port. -/
def orderedIndex (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    Fin (bondCount hpath p + 1) :=
  ((orderedOriginalBondPortEquiv hpath (segmentOf hpath p)).symm
    (localPort hpath selection p affected)).val.1

/-- The atom-index reader of the segment of an affected port. -/
abbrev atomOfIndex (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    Fin (bondCount hpath p + 1) ≃ OriginalAtom (segmentOf hpath p) :=
  atomBondCountIndexEquiv hpath hacyclic (segmentOf hpath p)
    (canonicalOriginalSegment_isMaximal hpath _)
    (affectedClass_atoms_nonempty hpath selection (portClass hpath selection p affected))

/-- The lowest atom `n⁻` of the segment of an affected port, read at index
`Fin.last q`. -/
abbrev lowestAtom (p : M.Port) (affected : OriginalPortAffected hpath selection p) : M.Atom :=
  (atomOfIndex hpath hacyclic selection p affected (Fin.last (bondCount hpath p))).val

/-- The ordered index decodes to the literal atom of `p`. -/
theorem atomOfIndex_orderedIndex (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    (atomOfIndex hpath hacyclic selection p affected
      (orderedIndex hpath selection p affected)).val = M.portAtom p :=
  orderedOriginalBondPortEquiv_symm_atom hpath hacyclic (segmentOf hpath p)
    (canonicalOriginalSegment_isMaximal hpath _)
    (affectedClass_atoms_nonempty hpath selection (portClass hpath selection p affected))
    (localPort hpath selection p affected)

/-- The two spellings of "the atom of `p` is the lowest atom of its segment"
are equivalent: `¬ orderedIndex < q` versus `lowestAtom = portAtom p`. -/
theorem lowest_iff (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p ↔
      lowestAtom hpath hacyclic selection p affected = M.portAtom p := by
  constructor
  · intro lowest
    have last : orderedIndex hpath selection p affected = Fin.last (bondCount hpath p) := by
      apply Fin.ext
      have := (orderedIndex hpath selection p affected).isLt
      simp only [Fin.val_last]
      omega
    rw [← atomOfIndex_orderedIndex hpath hacyclic selection p affected, last]
  · intro atomEq lt
    have eq : atomOfIndex hpath hacyclic selection p affected (Fin.last (bondCount hpath p)) =
        atomOfIndex hpath hacyclic selection p affected (orderedIndex hpath selection p affected) :=
      Subtype.ext (atomEq.trans (atomOfIndex_orderedIndex hpath hacyclic selection p affected).symm)
    have last := (atomOfIndex hpath hacyclic selection p affected).injective eq
    have := congrArg Fin.val last
    simp only [Fin.val_last] at this
    omega

/-- Unselectedness transports to the pulled-back index selection. -/
theorem orderedIndex_not_mem_selectedIndices (p : M.Port)
    (affected : OriginalPortAffected hpath selection p)
    (unselected : M.portAtom p ∉ selection) :
    orderedIndex hpath selection p affected ∉
      originalSelectedIndices hpath hacyclic (segmentOf hpath p)
        (canonicalOriginalSegment_isMaximal hpath _)
        (affectedClass_atoms_nonempty hpath selection (portClass hpath selection p affected))
        selection := by
  intro mem
  rw [mem_originalSelectedIndices] at mem
  rw [atomOfIndex_orderedIndex hpath hacyclic selection p affected] at mem
  exact unselected mem

/-- The edge of an affected port lies in its canonical segment, so the
original affected class supplies an atom of the segment inside the selection:
the legacy broken-segment witness. -/
theorem broken_of_affected (p : M.Port) (affected : OriginalPortAffected hpath selection p) :
    ∃ a ∈ selection, a ∈ M.segmentAtoms (M.portEdge p) := by
  obtain ⟨a, member, chosen⟩ := affected.2.1
  refine ⟨a, chosen, ?_⟩
  have edgeMember : M.portEdge p ∈ (segmentOf hpath p).edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact M.mem_maximalOvSegmentOf (M.portEdge p)
  have same := (segmentOf hpath p).sameMaximalOvSegment_firstEdge_of_mem edgeMember
  rw [← M.segmentAtoms_congr same]
  exact member

include hacyclic in
/-- Under the lowest-endpoint hypothesis, the serial bottom partner of `p`
cannot carry a bond of the same segment: a bottom bond port of the segment
would have index strictly below `q`. Hence the bottom end at `n⁻` is an
inherited nonbond end. -/
theorem partner_nonbond (p q : M.Port) (affected : OriginalPortAffected hpath selection p)
    (kind : M.atomKind (M.portAtom p) = .O)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    M.edgeForm (M.portEdge q) ≠ .bond := by
  intro qbond
  have sameClass := M.sameMaximalOvSegment_of_serialPortsAt kind serial
  have member : M.portEdge q ∈ (segmentOf hpath p).edges := by
    apply List.mem_toFinset.mp
    rw [canonicalOriginalSegment_edges]
    exact (M.mem_maximalOvSegmentEdges _ _).mpr sameClass
  let bond : M.BondEdge := ⟨M.portEdge q, qbond⟩
  have bondMember : bond ∈ (segmentOf hpath p).bondsInSegment :=
    (mem_bondsInSegment (segmentOf hpath p) bond).mpr member
  let localQ : OriginalBondPort (segmentOf hpath p) := ⟨q, ⟨⟨bond, bondMember⟩, rfl⟩⟩
  have qsideEq : ((orderedOriginalBondPortEquiv hpath (segmentOf hpath p)).symm localQ).val.2 =
      .bottom :=
    (orderedOriginalBondPortEquiv_symm_side hpath (segmentOf hpath p) localQ).trans qside
  have qatom : (atomOfIndex hpath hacyclic selection p affected
      ((orderedOriginalBondPortEquiv hpath (segmentOf hpath p)).symm localQ).val.1).val =
        M.portAtom q :=
    orderedOriginalBondPortEquiv_symm_atom hpath hacyclic (segmentOf hpath p)
      (canonicalOriginalSegment_isMaximal hpath _)
      (affectedClass_atoms_nonempty hpath selection (portClass hpath selection p affected)) localQ
  have idxEq : ((orderedOriginalBondPortEquiv hpath (segmentOf hpath p)).symm localQ).val.1 =
      orderedIndex hpath selection p affected := by
    apply (atomOfIndex hpath hacyclic selection p affected).injective
    apply Subtype.ext
    rw [qatom, atomOfIndex_orderedIndex hpath hacyclic selection p affected]
    exact serial.1.symm
  have lt := orderedPort_bottom_lt _ qsideEq
  rw [idxEq] at lt
  exact lowest lt

end Coordinates

/-! ## 4. The data side at the lowest unselected endpoint -/

section DataSide

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- **(D) top port, raw general cut.** At an unselected O-atom that is the
lowest atom of its mixed maximal ov-segment, the general cut assigns a FIXED
end to the top bond port (the new fixed copy of Definition 8.3(2b)). -/
theorem data_top_fixed_raw (p : M.Port) (affected : OriginalPortAffected hpath selection p)
    (side : M.portSide p = .top) (unselected : M.portAtom p ∉ selection)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge p) = .nonemptyEnd .fixed := by
  change (generalCutRaw hpath hacyclic selection).edgeForm
    ((generalCutRaw hpath hacyclic selection).portEdge (localPort hpath selection p affected).val) = _
  rw [generalCutRaw_portEdge_affected hpath hacyclic selection
    ⟨portClass hpath selection p affected, localPort hpath selection p affected⟩,
    generalCutRaw_edgeForm_named]
  have sideEq : ((orderedOriginalBondPortEquiv hpath (segmentOf hpath p)).symm
      (localPort hpath selection p affected)).val.2 = .top :=
    (orderedOriginalBondPortEquiv_symm_side hpath (segmentOf hpath p) _).trans side
  exact ordered_top_unselected_lowest_fixed _ _
    ((orderedOriginalBondPortEquiv hpath (segmentOf hpath p)).symm
      (localPort hpath selection p affected))
    sideEq (orderedIndex_not_mem_selectedIndices hpath hacyclic selection p affected unselected)
    lowest

/-- The same on the relined `generalCutIncidence`. -/
theorem data_top_fixed_incidence (p : M.Port) (affected : OriginalPortAffected hpath selection p)
    (side : M.portSide p = .top) (unselected : M.portAtom p ∉ selection)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    (generalCutIncidence hpath hacyclic selection).edgeForm
      ((generalCutIncidence hpath hacyclic selection).portEdge p) = .nonemptyEnd .fixed :=
  data_top_fixed_raw hpath hacyclic selection p affected side unselected lowest

/-- The same with the lowest-endpoint hypothesis spelled through the atom
reader: the atom at index `Fin.last q` is the atom of `p`. -/
theorem data_top_fixed_raw_of_lowestAtom (p : M.Port)
    (affected : OriginalPortAffected hpath selection p)
    (side : M.portSide p = .top) (unselected : M.portAtom p ∉ selection)
    (lowest : lowestAtom hpath hacyclic selection p affected = M.portAtom p) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge p) = .nonemptyEnd .fixed :=
  data_top_fixed_raw hpath hacyclic selection p affected side unselected
    ((lowest_iff hpath hacyclic selection p affected).mpr lowest)

/-- **(D) bottom port.** The inherited bottom end at `n⁻` is kept literally
by the general cut. -/
theorem data_bottom_inherited (p q : M.Port) (affected : OriginalPortAffected hpath selection p)
    (kind : M.atomKind (M.portAtom p) = .O)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge q) = M.edgeForm (M.portEdge q) :=
  generalCutRaw_inherited_portForm hpath hacyclic selection q
    (partner_nonbond hpath hacyclic selection p q affected kind serial qside lowest)

/-- **(D) bottom port, regular source.** Under source regularity the
inherited bottom end at `n⁻` is FREE (`affected_inherited_partner_free`). -/
theorem data_bottom_free (hreg : M.IsRegular) (p q : M.Port)
    (affected : OriginalPortAffected hpath selection p)
    (kind : M.atomKind (M.portAtom p) = .O)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    (generalCutRaw hpath hacyclic selection).edgeForm
      ((generalCutRaw hpath hacyclic selection).portEdge q) = .nonemptyEnd .free := by
  rw [data_bottom_inherited hpath hacyclic selection p q affected kind serial qside lowest]
  exact affected_inherited_partner_free hpath selection hreg
    (portClass hpath selection p affected) (localPort hpath selection p affected) q
    (M.sameMaximalOvSegment_of_serialPortsAt kind serial)
    (partner_nonbond hpath hacyclic selection p q affected kind serial qside lowest)

end DataSide

/-! ## 5. On the full molecule data and on the fixed output -/

section MoleculeDataSide

variable (data : MoleculeData) (wellFormed : data.WellFormed)
variable (selection : Finset data.incidence.Atom)

/-- **(D) top port on `generalCutData`.** -/
theorem data_top_fixed (p : data.incidence.Port)
    (affected : OriginalPortAffected wellFormed.linePathWellFormed selection p)
    (side : data.incidence.portSide p = .top) (unselected : data.incidence.portAtom p ∉ selection)
    (lowest : ¬ (orderedIndex wellFormed.linePathWellFormed selection p affected).val <
      bondCount wellFormed.linePathWellFormed p) :
    (generalCutData data wellFormed selection).incidence.edgeForm
      ((generalCutData data wellFormed selection).incidence.portEdge p) = .nonemptyEnd .fixed :=
  data_top_fixed_raw wellFormed.linePathWellFormed wellFormed.parentAcyclic selection p affected
    side unselected lowest

/-- The output port of the FIXED output (`side = false`) named by an
unselected original port. -/
def fixedOutputPort (p : data.incidence.Port) (unselected : data.incidence.portAtom p ∉ selection) :
    (generalCutOutputData data wellFormed selection false).incidence.Port :=
  (generalCutOutputPortEquiv data wellFormed selection false).symm ⟨p, decide_eq_false unselected⟩

/-- **(D) top port on the fixed output.** Transported through the
component-restriction naming: the fixed output carries a FIXED end at the
image of `p`. -/
theorem output_top_fixed (p : data.incidence.Port)
    (affected : OriginalPortAffected wellFormed.linePathWellFormed selection p)
    (side : data.incidence.portSide p = .top) (unselected : data.incidence.portAtom p ∉ selection)
    (lowest : ¬ (orderedIndex wellFormed.linePathWellFormed selection p affected).val <
      bondCount wellFormed.linePathWellFormed p) :
    (generalCutOutputData data wellFormed selection false).incidence.edgeForm
      ((generalCutOutputData data wellFormed selection false).incidence.portEdge
        (fixedOutputPort data wellFormed selection p unselected)) = .nonemptyEnd .fixed := by
  change (componentRestrictionIncidence (generalCutData data wellFormed selection)
      (generalCutData_wellFormed data wellFormed selection)
      (generalCutOutputComponents data wellFormed selection false)).edgeForm
    ((componentRestrictionIncidence (generalCutData data wellFormed selection)
      (generalCutData_wellFormed data wellFormed selection)
      (generalCutOutputComponents data wellFormed selection false)).portEdge
      (componentRestrictionPortNaming (generalCutData data wellFormed selection)
        (generalCutOutputComponents data wellFormed selection false)
        ⟨p, (generalCutOutput_port_mem_iff data wellFormed selection false p).mpr
          (decide_eq_false unselected)⟩)) = _
  rw [ComponentRestrictionConstruction.portEdge_naming,
    ComponentRestrictionConstruction.edgeForm_naming]
  exact data_top_fixed data wellFormed selection p affected side unselected lowest

end MoleculeDataSide

/-! ## 6. The classification: same {fixed, free} pair, roles exchanged -/

section Classification

variable (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
variable (selection : Finset M.Atom)

/-- **Pair exchange (no regularity).** On the serial pair `{p, q}` at an
unselected O-atom `n⁻` that is the lowest atom of its mixed maximal
ov-segment, the legacy skeleton gives `(p ↦ free, q ↦ fixed)`; the data side
gives `p ↦ fixed` and keeps the inherited (nonbond) end at `q` literally. -/
theorem pair_exchange (p q : M.Port) (affected : OriginalPortAffected hpath selection p)
    (kind : M.atomKind (M.portAtom p) = .O) (side : M.portSide p = .top)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (unselected : M.portAtom p ∉ selection)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    (((CutComponent.whole M).remainder selection).portForm p = .nonemptyEnd .free ∧
      ((CutComponent.whole M).remainder selection).portForm q = .nonemptyEnd .fixed) ∧
    ((generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge p) = .nonemptyEnd .fixed ∧
      (generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge q) = M.edgeForm (M.portEdge q) ∧
      M.edgeForm (M.portEdge q) ≠ .bond) := by
  have broken := broken_of_affected hpath selection p affected
  exact ⟨⟨legacy_top_free selection p kind side broken,
      legacy_bottom_fixed selection p q kind serial qside broken⟩,
    data_top_fixed_raw hpath hacyclic selection p affected side unselected lowest,
    data_bottom_inherited hpath hacyclic selection p q affected kind serial qside lowest,
    partner_nonbond hpath hacyclic selection p q affected kind serial qside lowest⟩

/-- **Pair exchange (regular source).** Both conventions put exactly one
fixed and one free end on `{p, q}`, with the roles exchanged: the legacy
form at `p` is the data form at `q` and vice versa, and the two forms differ. -/
theorem pair_exchange_regular (hreg : M.IsRegular) (p q : M.Port)
    (affected : OriginalPortAffected hpath selection p)
    (kind : M.atomKind (M.portAtom p) = .O) (side : M.portSide p = .top)
    (serial : M.SerialPortsAt p q) (qside : M.portSide q = .bottom)
    (unselected : M.portAtom p ∉ selection)
    (lowest : ¬ (orderedIndex hpath selection p affected).val < bondCount hpath p) :
    (((CutComponent.whole M).remainder selection).portForm p = .nonemptyEnd .free ∧
      ((CutComponent.whole M).remainder selection).portForm q = .nonemptyEnd .fixed) ∧
    ((generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge p) = .nonemptyEnd .fixed ∧
      (generalCutRaw hpath hacyclic selection).edgeForm
        ((generalCutRaw hpath hacyclic selection).portEdge q) = .nonemptyEnd .free) ∧
    (((CutComponent.whole M).remainder selection).portForm p =
        (generalCutRaw hpath hacyclic selection).edgeForm
          ((generalCutRaw hpath hacyclic selection).portEdge q) ∧
      ((CutComponent.whole M).remainder selection).portForm q =
        (generalCutRaw hpath hacyclic selection).edgeForm
          ((generalCutRaw hpath hacyclic selection).portEdge p) ∧
      ((CutComponent.whole M).remainder selection).portForm p ≠
        ((CutComponent.whole M).remainder selection).portForm q) := by
  obtain ⟨⟨lp, lq⟩, dp, _, _⟩ :=
    pair_exchange hpath hacyclic selection p q affected kind side serial qside unselected lowest
  have dq := data_bottom_free hpath hacyclic selection hreg p q affected kind serial qside lowest
  refine ⟨⟨lp, lq⟩, ⟨dp, dq⟩, ?_, ?_, ?_⟩
  · rw [lp, dq]
  · rw [lq, dp]
  · rw [lp, lq]
    simp

end Classification

end
end Boltzmann.Molecule.ActualProfileCutTree.P818.LowestO
