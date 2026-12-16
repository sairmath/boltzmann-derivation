module

public import Boltzmann.Molecule.Definition93OrientedTwoAtomFixedEnds
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Original complementary tops of the literal oriented two-atom molecule

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: the original native top-coordinate prerequisite for
(9.26), not a singular cutting identity.

For the explicit two-atom, unique-bond geometry, with the bond at a G top
slot and the original fixed ends F.bottom0 and the other G top, the original
nonfixed tops are precisely the two distinct F top slots. The no-empty
hypothesis is explicit and essential to this exact complement assertion:
otherwise an isolated empty line would add an original complementary top.

The resulting equivalence retains the original ComplementTopLine subtype
and reads the original top edges, rather than replacing it by a cardinality
match. The native complementary phase chart is derived from this literal
equivalence. No original fixed-bottom coordinate is claimed conditioned by
the retained-fixed-TOP law. The F.bottom1 incidence of the unique bond is
not needed for this original-top classification; in particular the result
applies to the explicit oriented j=2 geometry without retagging any end.
No all-C, source-law, output-classification or native cut equality is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrientedOriginalTopComplement

open Classical MeasureTheory
open RetainedFixedTopDisintegration

noncomputable section

private theorem F_top_properties
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot other : Fin 2) (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (index : Fin 2) :
    data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot index) ∧
      (presentations F).topEdgeAtSlot index ∉ data.incidence.fixedEndEdges := by
  let hp := wellFormed.linePathWellFormed
  have nonbond : data.incidence.edgeForm ((presentations F).topEdgeAtSlot index) ≠ .bond := by
    intro form
    have same : (F, index) = (G, slot) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations
        ((uniqueBond _ form).trans secondBond.symm)
    exact different (congrArg Prod.fst same)
  have endMember : (presentations F).topEdgeAtSlot index ∈ data.incidence.endEdges := by
    rw [data.incidence.mem_endEdges]
    cases form : data.incidence.edgeForm ((presentations F).topEdgeAtSlot index) with
    | bond => exact False.elim (nonbond form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => exact False.elim (noEmpty _ form)
  have top : data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot index) :=
    (data.incidence.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations F).topPortAtSlot index,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt F _).mp
          ((presentations F).topPortAtSlot_mem index)).2⟩⟩
  refine ⟨top, ?_⟩
  intro fixed
  rcases (fixed_shape _).mp fixed with first | second
  · have incidence := (presentations F).bottomEdgeAtSlot_incidence (0 : Fin 2)
    rw [← first] at incidence
    exact hp.not_edgeAtAtomOnSide_bottom_of_topEnd top (noEmpty _) F incidence
  · have same : (F, index) = (G, other) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations second
    exact different (congrArg Prod.fst same)

/-- Exact ORIGINAL complementary-top edge characterization. All original
empty edges are excluded by the explicit no-empty hypothesis, not omitted
from a selected carrier. -/
theorem nonfixed_top_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot other : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot slot = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (edge : data.incidence.Edge) :
    (data.incidence.IsTopEnd edge ∧ edge ∉ data.incidence.fixedEndEdges) ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations F).topEdgeAtSlot 1 := by
  constructor
  · rintro ⟨top, nonfixed⟩
    have topData := (data.incidence.isTopEnd_iff edge).mp top
    rcases topData.2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have incident := (data.incidence.mem_portsOfEdge edge port).mp member
      rcases exhaustive (data.incidence.portAtom port) with first | second
      · rcases (presentations F).top_exhaustive port
          ((data.incidence.mem_topPortsAt F port).mpr ⟨first, side⟩) with zero | one
        · exact Or.inl (incident.symm.trans (congrArg data.incidence.portEdge zero))
        · exact Or.inr (incident.symm.trans (congrArg data.incidence.portEdge one))
      · have otherFixed := (fixed_shape ((presentations G).topEdgeAtSlot other)).mpr (Or.inr rfl)
        have distinctSlots : slot ≠ other := by
          intro equal
          have form := (data.incidence.mem_fixedEndEdges _).mp otherFixed
          rw [← equal, secondBond, bondForm] at form
          contradiction
        obtain ⟨index, samePort⟩ : ∃ index : Fin 2, port = (presentations G).topPortAtSlot index := by
          rcases (presentations G).top_exhaustive port
              ((data.incidence.mem_topPortsAt G port).mpr ⟨second, side⟩) with zero | one
          · exact ⟨0, zero⟩
          · exact ⟨1, one⟩
        have indexCases : index = slot ∨ index = other := by omega
        have sameEdge : edge = (presentations G).topEdgeAtSlot index :=
          incident.symm.trans (congrArg data.incidence.portEdge samePort)
        rcases indexCases with isBond | isFixed
        · have form : data.incidence.edgeForm edge = .bond := by
            rw [sameEdge, isBond, secondBond, bondForm]
          have incompatible := (data.incidence.mem_endEdges edge).mp topData.1
          rw [form] at incompatible
          simp at incompatible
        · apply False.elim
          apply nonfixed
          rw [sameEdge, isFixed]
          exact otherFixed
  · rintro (rfl | rfl)
    · exact F_top_properties data wellFormed F G different presentations slot other bond
        uniqueBond secondBond fixed_shape noEmpty 0
    · exact F_top_properties data wellFormed F G different presentations slot other bond
        uniqueBond secondBond fixed_shape noEmpty 1

/-- Every literal original fixed TOP is the supplied G top, not the
original fixed F bottom. This does not condition that fixed bottom. -/
theorem fixedTopEdge_val_eq
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (edge : FixedTopEdge data.incidence) :
    edge.val.val = (presentations G).topEdgeAtSlot other := by
  rcases (fixed_shape edge.val.val).mp edge.property with first | second
  · have form := (data.incidence.mem_fixedEndEdges _).mp edge.property
    have nonempty : data.incidence.edgeForm edge.val.val ≠ .emptyEnd := by
      rw [form]
      simp
    have incidence := (presentations F).bottomEdgeAtSlot_incidence (0 : Fin 2)
    rw [← first] at incidence
    exact False.elim (wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
      edge.val.property nonempty F incidence)
  · exact second

/-- Exact fixed-top membership, including existence of the retained G top.
The original fixed F bottom is not silently added to this parameter block. -/
theorem fixed_top_iff
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (other : Fin 2)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot other)
    (edge : data.incidence.Edge) :
    (data.incidence.IsTopEnd edge ∧ edge ∈ data.incidence.fixedEndEdges) ↔
      edge = (presentations G).topEdgeAtSlot other := by
  constructor
  · rintro ⟨top, fixed⟩
    exact fixedTopEdge_val_eq data wellFormed F G presentations other fixed_shape
      ⟨⟨edge, top⟩, fixed⟩
  · rintro rfl
    have fixed := (fixed_shape ((presentations G).topEdgeAtSlot other)).mpr (Or.inr rfl)
    have form := (data.incidence.mem_fixedEndEdges _).mp fixed
    refine ⟨(data.incidence.isTopEnd_iff _).mpr ?_, fixed⟩
    exact ⟨(data.incidence.mem_endEdges _).mpr (Or.inr (Or.inl form)),
      Or.inr ⟨(presentations G).topPortAtSlot other,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt G _).mp
          ((presentations G).topPortAtSlot_mem other)).2⟩⟩

section Coordinates

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (slot other : Fin 2) (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot slot = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot other)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

/-- The two literal F top slots enumerate the EXISTING original
complementary-line carrier. The inverse is not chosen from a count. -/
def complementTopLineEquiv : Fin 2 ≃ ComplementTopLine wellFormed.linePathWellFormed := by
  let hp := wellFormed.linePathWellFormed
  have properties (index : Fin 2) := F_top_properties data wellFormed F G different
    presentations slot other bond uniqueBond secondBond fixed_shape noEmpty index
  let top (index : Fin 2) : data.incidence.TopEnd :=
    ⟨(presentations F).topEdgeAtSlot index, (properties index).1⟩
  let line (index : Fin 2) : ComplementTopLine hp :=
    ⟨data.incidence.lineOfEdge (top index).val, by
      rw [hp.lineEnds.topEndOf_lineOfEdge (top index)]
      exact (properties index).2⟩
  refine Equiv.ofBijective line ⟨?_, ?_⟩
  · intro first second same
    have sameLine := congrArg Subtype.val same
    have sameTop := congrArg hp.lineEnds.topEndOf sameLine
    change hp.lineEnds.topEndOf (data.incidence.lineOfEdge (top first).val) =
      hp.lineEnds.topEndOf (data.incidence.lineOfEdge (top second).val) at sameTop
    rw [hp.lineEnds.topEndOf_lineOfEdge, hp.lineEnds.topEndOf_lineOfEdge] at sameTop
    exact (presentations F).topEdgeAtSlot_injective hp (congrArg Subtype.val sameTop)
  · intro original
    have shape := (nonfixed_top_iff data wellFormed F G different exhaustive presentations
      slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty
      (hp.lineEnds.topEndOf original.val).val).mp
        ⟨(hp.lineEnds.topEndOf original.val).property, original.property⟩
    rcases shape with first | second
    · refine ⟨0, Subtype.ext ?_⟩
      change data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 0) = original.val
      rw [← first, hp.lineEnds.lineOfEdge_topEndOf]
    · refine ⟨1, Subtype.ext ?_⟩
      change data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1) = original.val
      rw [← second, hp.lineEnds.lineOfEdge_topEndOf]

/-- Literal line identity, not an arbitrary two-element reindexing. -/
theorem complementTopLineEquiv_val (index : Fin 2) :
    (complementTopLineEquiv data wellFormed F G different exhaustive presentations slot other
      bond bondForm uniqueBond secondBond fixed_shape noEmpty index).val =
        data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot index) := rfl

/-- Each enumerated line has precisely the original displayed F top edge. -/
theorem complementTopLineEquiv_top (index : Fin 2) :
    (wellFormed.linePathWellFormed.lineEnds.topEndOf
      (complementTopLineEquiv data wellFormed F G different exhaustive presentations slot other
        bond bondForm uniqueBond secondBond fixed_shape noEmpty index).val).val =
      (presentations F).topEdgeAtSlot index := by
  rw [complementTopLineEquiv_val]
  exact congrArg Subtype.val (wellFormed.linePathWellFormed.lineEnds.topEndOf_lineOfEdge
    ⟨(presentations F).topEdgeAtSlot index,
      (F_top_properties data wellFormed F G different presentations slot other bond
        uniqueBond secondBond fixed_shape noEmpty index).1⟩)

/-- The existing original complementary phase tuple, in literal F slot
order. No fixed coordinate is integrated or inserted by this chart. -/
def complementTopPairChart (d : ℕ) :
    ComplementTopPhase d wellFormed.linePathWellFormed ≃ᵐ PhasePoint d × PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine wellFormed.linePathWellFormed => PhasePoint d)
    (complementTopLineEquiv data wellFormed F G different exhaustive presentations slot other
      bond bondForm uniqueBond secondBond fixed_shape noEmpty)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => PhasePoint d))

/-- Both chart coordinates evaluate the SAME original complementary tuple. -/
theorem complementTopPairChart_apply (d : ℕ)
    (phases : ComplementTopPhase d wellFormed.linePathWellFormed) :
    complementTopPairChart data wellFormed F G different exhaustive presentations slot other
      bond bondForm uniqueBond secondBond fixed_shape noEmpty d phases =
      (phases (complementTopLineEquiv data wellFormed F G different exhaustive presentations
        slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty 0),
       phases (complementTopLineEquiv data wellFormed F G different exhaustive presentations
        slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty 1)) := rfl

/-- Native ORIGINAL complement volume is exactly two phase volumes, with
coefficient one. This concerns ordinary coordinates, not singular kernels. -/
theorem measurePreserving_complementTopPairChart (d : ℕ) :
    MeasurePreserving
      (complementTopPairChart data wellFormed F G different exhaustive presentations slot other
        bond bondForm uniqueBond secondBond fixed_shape noEmpty d)
      (volume : Measure (ComplementTopPhase d wellFormed.linePathWellFormed))
      ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let e := complementTopLineEquiv data wellFormed F G different exhaustive presentations
    slot other bond bondForm uniqueBond secondBond fixed_shape noEmpty
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine wellFormed.linePathWellFormed => PhasePoint d) e).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : ComplementTopLine wellFormed.linePathWellFormed => PhasePoint d) e)
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => PhasePoint d)).comp reindex

end Coordinates

end

end Boltzmann.Molecule.OrientedOriginalTopComplement
