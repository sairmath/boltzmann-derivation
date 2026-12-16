module

public import Boltzmann.Molecule.Core
public import Boltzmann.Molecule.Definition73RetainedFixedBottomDisintegration
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Literal original bottom carriers for the outgoing two-atom orientation

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the oriented source prerequisite for (9.26).

The original fixed ends are F.bottom0 and G.bottom1, and the unique bond
is G.bottom0. The original bottom ends are exactly F.bottom0, F.bottom1
and G.bottom1; hence the existing ComplementBottomEdge carrier consists
of the literal F.bottom1 alone. Its native phase-volume chart has scalar
one, not a probability or Dirac replacement.

In the intended outgoing orientation the bond is also F.top(slot). That
additional incidence and its arbitrary slot are not needed for this
bottom-carrier theorem. No kind restriction, output classification, count,
schedule, source equality or independent-coordinate premise is assumed.
The no-empty hypothesis is explicit: without it an isolated empty edge
would remain in the original complementary bottom carrier. No empty
carrier is silently discarded, and no singular cut formula is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingTwoAtomBottomCarriers

open Classical MeasureTheory
open RetainedFixedBottomDisintegration

noncomputable section

private theorem bottom_edges_ne_of_atoms_ne
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (first second : Fin 2) :
    (presentations F).bottomEdgeAtSlot first ≠
      (presentations G).bottomEdgeAtSlot second := by
  intro same
  have firstPort := (data.incidence.mem_bottomPortsAt F _).mp
    ((presentations F).bottomPortAtSlot_mem first)
  have secondPort := (data.incidence.mem_bottomPortsAt G _).mp
    ((presentations G).bottomPortAtSlot_mem second)
  have ports := wellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
    same firstPort.2 secondPort.2
  exact different (firstPort.1.symm.trans
    ((congrArg data.incidence.portAtom ports).trans secondPort.1))

private theorem bottom_slot_isBottomEnd_of_nonbond
    (data : MoleculeData)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (atom : data.incidence.Atom) (slot : Fin 2)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (nonbond : data.incidence.edgeForm ((presentations atom).bottomEdgeAtSlot slot) ≠ .bond) :
    data.incidence.IsBottomEnd ((presentations atom).bottomEdgeAtSlot slot) := by
  have endMember : (presentations atom).bottomEdgeAtSlot slot ∈ data.incidence.endEdges := by
    rw [data.incidence.mem_endEdges]
    cases form : data.incidence.edgeForm ((presentations atom).bottomEdgeAtSlot slot) with
    | bond => exact False.elim (nonbond form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => exact False.elim (noEmpty _ form)
  exact (data.incidence.isBottomEnd_iff _).mpr
    ⟨endMember, Or.inr ⟨(presentations atom).bottomPortAtSlot slot,
      (data.incidence.mem_portsOfEdge _ _).mpr rfl,
      ((data.incidence.mem_bottomPortsAt atom _).mp
        ((presentations atom).bottomPortAtSlot_mem slot)).2⟩⟩

/-- Every original fixed label is genuinely a bottom end. Thus restricting
the original ALL-fixed tuple to FixedBottomEdge loses no fixed coordinate. -/
theorem fixedEnd_isBottomEnd
    (data : MoleculeData) (F G : data.incidence.Atom)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (edge : data.incidence.Edge) (fixed : edge ∈ data.incidence.fixedEndEdges) :
    data.incidence.IsBottomEnd edge := by
  have form := (data.incidence.mem_fixedEndEdges edge).mp fixed
  have endMember := (data.incidence.mem_endEdges edge).mpr (Or.inr (Or.inl form))
  rcases (fixed_shape edge).mp fixed with first | second
  · rw [first] at endMember ⊢
    exact (data.incidence.isBottomEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations F).bottomPortAtSlot 0,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_bottomPortsAt F _).mp
          ((presentations F).bottomPortAtSlot_mem 0)).2⟩⟩
  · rw [second] at endMember ⊢
    exact (data.incidence.isBottomEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations G).bottomPortAtSlot 1,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_bottomPortsAt G _).mp
          ((presentations G).bottomPortAtSlot_mem 1)).2⟩⟩

section Geometry

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations G).bottomEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

include wellFormed different exhaustive bondForm uniqueBond secondBond fixed_shape noEmpty

/-- Exact ORIGINAL bottom-end classification. The bound on the atom
carrier and the exclusion of empty spectators are used explicitly. -/
theorem bottom_end_iff (edge : data.incidence.Edge) :
    data.incidence.IsBottomEnd edge ↔
      edge = (presentations F).bottomEdgeAtSlot 0 ∨
      edge = (presentations F).bottomEdgeAtSlot 1 ∨
      edge = (presentations G).bottomEdgeAtSlot 1 := by
  constructor
  · intro bottom
    have bottomData := (data.incidence.isBottomEnd_iff edge).mp bottom
    rcases bottomData.2 with empty | ⟨port, member, side⟩
    · exact False.elim (noEmpty edge empty)
    · have incident := (data.incidence.mem_portsOfEdge edge port).mp member
      rcases exhaustive (data.incidence.portAtom port) with first | second
      · rcases (presentations F).bottom_exhaustive port
          ((data.incidence.mem_bottomPortsAt F port).mpr ⟨first, side⟩) with zero | one
        · exact Or.inl (incident.symm.trans (congrArg data.incidence.portEdge zero))
        · exact Or.inr (Or.inl (incident.symm.trans (congrArg data.incidence.portEdge one)))
      · rcases (presentations G).bottom_exhaustive port
          ((data.incidence.mem_bottomPortsAt G port).mpr ⟨second, side⟩) with zero | one
        · have sameEdge : edge = (presentations G).bottomEdgeAtSlot 0 :=
            incident.symm.trans (congrArg data.incidence.portEdge zero)
          have incompatible := (data.incidence.mem_endEdges edge).mp bottomData.1
          rw [sameEdge, secondBond, bondForm] at incompatible
          simp at incompatible
        · exact Or.inr (Or.inr (incident.symm.trans (congrArg data.incidence.portEdge one)))
  · rintro (rfl | rfl | rfl)
    · exact fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))
    · apply bottom_slot_isBottomEnd_of_nonbond data presentations F 1 noEmpty
      intro form
      exact bottom_edges_ne_of_atoms_ne data wellFormed F G different presentations 1 0
        ((uniqueBond _ form).trans secondBond.symm)
    · exact fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))

/-- The one genuinely integrated original bottom label is F.bottom1,
not an abstract singleton chosen from a cardinality equation. -/
theorem nonfixed_bottom_iff (edge : data.incidence.Edge) :
    (data.incidence.IsBottomEnd edge ∧ edge ∉ data.incidence.fixedEndEdges) ↔
      edge = (presentations F).bottomEdgeAtSlot 1 := by
  have shape := bottom_end_iff data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty edge
  constructor
  · rintro ⟨bottom, nonfixed⟩
    rcases shape.mp bottom with first | second | last
    · exact False.elim (nonfixed ((fixed_shape edge).mpr (Or.inl first)))
    · exact second
    · exact False.elim (nonfixed ((fixed_shape edge).mpr (Or.inr last)))
  · rintro rfl
    refine ⟨shape.mpr (Or.inr (Or.inl rfl)), ?_⟩
    intro fixed
    rcases (fixed_shape _).mp fixed with first | last
    · have slots : (1 : Fin 2) = 0 :=
        (presentations F).bottomEdgeAtSlot_injective wellFormed.linePathWellFormed first
      norm_num at slots
    · exact bottom_edges_ne_of_atoms_ne data wellFormed F G different presentations 1 1 last

/-- The literal remaining original bottom edge, with both carrier proofs
derived from the explicit original geometry. -/
def complementBottomEdge : ComplementBottomEdge data.incidence :=
  let properties := (nonfixed_bottom_iff data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
      ((presentations F).bottomEdgeAtSlot 1)).mpr rfl
  ⟨⟨(presentations F).bottomEdgeAtSlot 1, properties.1⟩, properties.2⟩

/-- A constructive singleton instance whose distinguished point is the
same original F.bottom1 subtype, not a new edge carrier. -/
@[reducible] def complementBottomUnique : Unique (ComplementBottomEdge data.incidence) where
  default := complementBottomEdge data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  uniq edge := by
    apply Subtype.ext
    apply Subtype.ext
    exact (nonfixed_bottom_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty edge.val.val).mp
        ⟨edge.val.property, edge.property⟩

/-- Evaluation of the existing native complementary phase tuple at its
literal original F.bottom1 coordinate. -/
def complementBottomPhaseChart (d : ℕ) :
    ComplementBottomPhase d data.incidence ≃ᵐ PhasePoint d := by
  letI := complementBottomUnique data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  exact MeasurableEquiv.funUnique (ComplementBottomEdge data.incidence) (PhasePoint d)

/-- The chart's forward map is the literal original edge evaluation. -/
theorem complementBottomPhaseChart_apply (d : ℕ)
    (phases : ComplementBottomPhase d data.incidence) :
    complementBottomPhaseChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty d phases =
        phases (complementBottomEdge data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond fixed_shape noEmpty) := rfl

/-- The inverse assigns the supplied phase to the sole original
complementary bottom coordinate; no fixed coordinate is modified. -/
theorem complementBottomPhaseChart_symm_apply (d : ℕ) (phase : PhasePoint d) :
    (complementBottomPhaseChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty d).symm phase =
        (fun _ : ComplementBottomEdge data.incidence => phase) := by
  letI := complementBottomUnique data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  change (MeasurableEquiv.funUnique (ComplementBottomEdge data.incidence) (PhasePoint d)).symm
    phase = (fun _ => phase)
  funext edge
  cases Unique.eq_default edge
  rfl

/-- Native original complementary phase volume becomes ordinary
PhasePoint volume with scalar one, in every dimension. -/
theorem measurePreserving_complementBottomPhaseChart (d : ℕ) :
    MeasurePreserving
      (complementBottomPhaseChart data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty d)
      (volume : Measure (ComplementBottomPhase d data.incidence))
      (volume : Measure (PhasePoint d)) := by
  letI : Fintype (ComplementBottomEdge data.incidence) := inferInstance
  letI := complementBottomUnique data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  exact volume_preserving_piUnique (fun _ : ComplementBottomEdge data.incidence => PhasePoint d)

end Geometry

end

end Boltzmann.Molecule.OutgoingTwoAtomBottomCarriers
