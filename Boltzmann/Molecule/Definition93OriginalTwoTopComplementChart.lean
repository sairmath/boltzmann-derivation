module

public import Boltzmann.Molecule.Definition93OrientedOriginalTopComplement

/-!
# Literal complementary top for two original fixed tops

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79: a native original-top coordinate step, not a new
contact estimate or a molecule-level time-reversal assertion.

The original fixed ends are exactly F.top0 and G.top1, while G.top0 is
the unique bond. Exhaustiveness and the explicit no-empty hypothesis
imply that the sole original nonfixed top is F.top1. The chart below
retains the existing complementary-line subtype and its literal edge.
Its native volume is one PhasePoint volume, with coefficient one.

The final formula holds for EVERY supplied original fixed-top tuple and
the SAME measurable nonnegative test of the entire original raw state.
It keeps the actual backward kernel, including all signed atom clocks.
No kind, positive radius, dimension, cardinality, normalization, source
identity, integrability or almost-everywhere premise is imposed. The
F.bottom1 incidence of the bond is unnecessary for this coordinate step.
No two-contact expansion or general Proposition 9.3 conclusion is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopComplementChart

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem F_top_one_properties
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot 1) ∧
      (presentations F).topEdgeAtSlot 1 ∉ data.incidence.fixedEndEdges := by
  let hp := wellFormed.linePathWellFormed
  have nonbond : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 1) ≠ .bond := by
    intro form
    have same : (F, (1 : Fin 2)) = (G, (0 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations
        ((uniqueBond _ form).trans secondBond.symm)
    exact different (congrArg Prod.fst same)
  have endMember : (presentations F).topEdgeAtSlot 1 ∈ data.incidence.endEdges := by
    rw [data.incidence.mem_endEdges]
    cases form : data.incidence.edgeForm ((presentations F).topEdgeAtSlot 1) with
    | bond => exact False.elim (nonbond form)
    | nonemptyEnd status => cases status <;> simp
    | emptyEnd => exact False.elim (noEmpty _ form)
  have top : data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot 1) :=
    (data.incidence.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations F).topPortAtSlot 1,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt F _).mp
          ((presentations F).topPortAtSlot_mem 1)).2⟩⟩
  refine ⟨top, ?_⟩
  intro fixed
  rcases (fixed_shape _).mp fixed with first | second
  · have same : (1 : Fin 2) = 0 := (presentations F).topEdgeAtSlot_injective hp first
    omega
  · have same : (F, (1 : Fin 2)) = (G, (1 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective hp presentations second
    exact different (congrArg Prod.fst same)

section Coordinates

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).topEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)

include wellFormed different exhaustive bondForm uniqueBond secondBond fixed_shape noEmpty

/-- The exact original nonfixed-top carrier has only the literal F.top1.
Empty lines are excluded by the displayed hypothesis, not silently dropped. -/
theorem nonfixed_top_iff (edge : data.incidence.Edge) :
    (data.incidence.IsTopEnd edge ∧ edge ∉ data.incidence.fixedEndEdges) ↔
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
        · have sameEdge : edge = (presentations F).topEdgeAtSlot 0 :=
            incident.symm.trans (congrArg data.incidence.portEdge zero)
          exact False.elim (nonfixed ((fixed_shape edge).mpr (Or.inl sameEdge)))
        · exact incident.symm.trans (congrArg data.incidence.portEdge one)
      · rcases (presentations G).top_exhaustive port
          ((data.incidence.mem_topPortsAt G port).mpr ⟨second, side⟩) with zero | one
        · have sameEdge : edge = (presentations G).topEdgeAtSlot 0 :=
            incident.symm.trans (congrArg data.incidence.portEdge zero)
          have form : data.incidence.edgeForm edge = .bond := by
            rw [sameEdge, secondBond, bondForm]
          have incompatible := (data.incidence.mem_endEdges edge).mp topData.1
          rw [form] at incompatible
          simp at incompatible
        · have sameEdge : edge = (presentations G).topEdgeAtSlot 1 :=
            incident.symm.trans (congrArg data.incidence.portEdge one)
          exact False.elim (nonfixed ((fixed_shape edge).mpr (Or.inr sameEdge)))
  · rintro rfl
    exact F_top_one_properties data wellFormed F G different presentations bond
      uniqueBond secondBond fixed_shape noEmpty

/-- A literal singleton enumeration of the EXISTING complementary top-line
carrier. The image line is the original line of F.top1. -/
def complementTopLineEquiv : Unit ≃ ComplementTopLine wellFormed.linePathWellFormed := by
  let hp := wellFormed.linePathWellFormed
  have properties := F_top_one_properties data wellFormed F G different presentations
    bond uniqueBond secondBond fixed_shape noEmpty
  let top : data.incidence.TopEnd := ⟨(presentations F).topEdgeAtSlot 1, properties.1⟩
  let line : Unit → ComplementTopLine hp := fun _ =>
    ⟨data.incidence.lineOfEdge top.val, by
      rw [hp.lineEnds.topEndOf_lineOfEdge top]
      exact properties.2⟩
  refine Equiv.ofBijective line ⟨?_, ?_⟩
  · intro first second _same
    exact Subsingleton.elim first second
  · intro original
    have shape := (nonfixed_top_iff data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty
      (hp.lineEnds.topEndOf original.val).val).mp
        ⟨(hp.lineEnds.topEndOf original.val).property, original.property⟩
    refine ⟨(), Subtype.ext ?_⟩
    change data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1) = original.val
    rw [← shape, hp.lineEnds.lineOfEdge_topEndOf]

/-- The enumeration records the actual original line, not merely its size. -/
theorem complementTopLineEquiv_val :
    (complementTopLineEquiv data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty ()).val =
      data.incidence.lineOfEdge ((presentations F).topEdgeAtSlot 1) := rfl

/-- The original complementary phase tuple is one native phase coordinate. -/
def complementTopPhaseChart (d : ℕ) :
    ComplementTopPhase d wellFormed.linePathWellFormed ≃ᵐ PhasePoint d :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : ComplementTopLine wellFormed.linePathWellFormed => PhasePoint d)
    (complementTopLineEquiv data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty)).symm.trans
    (MeasurableEquiv.piUnique (fun _ : Unit => PhasePoint d))

/-- The chart reads the literal F.top1 complementary coordinate. -/
theorem complementTopPhaseChart_apply (d : ℕ)
    (phases : ComplementTopPhase d wellFormed.linePathWellFormed) :
    complementTopPhaseChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty d phases =
      phases (complementTopLineEquiv data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty ()) := rfl

/-- The inverse supplies this phase on the proved singleton complement;
it inserts no fixed phase and does not change any original fixed tuple. -/
theorem complementTopPhaseChart_symm_apply (d : ℕ) (phase : PhasePoint d) :
    (complementTopPhaseChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond fixed_shape noEmpty d).symm phase =
      (fun _ => phase) := by
  apply (complementTopPhaseChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty d).injective
  exact (complementTopPhaseChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty d).apply_symm_apply phase

/-- Native complementary volume is exactly one native PhasePoint volume,
with coefficient one, in every dimension. -/
theorem measurePreserving_complementTopPhaseChart (d : ℕ) :
    MeasurePreserving
      (complementTopPhaseChart data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond fixed_shape noEmpty d)
      (volume : Measure (ComplementTopPhase d wellFormed.linePathWellFormed))
      (volume : Measure (PhasePoint d)) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let e := complementTopLineEquiv data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty
  have reindex := (volume_measurePreserving_piCongrLeft
    (fun _ : ComplementTopLine wellFormed.linePathWellFormed => PhasePoint d) e).symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : ComplementTopLine wellFormed.linePathWellFormed => PhasePoint d) e)
  exact (volume_preserving_piUnique (fun _ : Unit => PhasePoint d)).comp reindex

/-- EVERY original fixed-top tuple retains the SAME full raw test and
actual backward kernel; only the literal complementary volume is changed
to one phase volume. Zero and infinite lower integrals are included. -/
theorem lintegral_retainedFixedTopKernel_eq_phase
    {d : ℕ} (schedule : data.incidence.Definition73AtomLinearization) (epsilon : ℝ)
    (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule wellFormed.linePathWellFormed
        presentations epsilon fixed) =
      ∫⁻ phase : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
          presentations epsilon
          ((topSplit wellFormed.linePathWellFormed).symm (fixed, fun _ => phase))
        ∂volume := by
  let hp := wellFormed.linePathWellFormed
  let chart := complementTopPhaseChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  have preserving := measurePreserving_complementTopPhaseChart data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty d
  calc
    _ = ∫⁻ other : ComplementTopPhase d hp, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          ((topSplit hp).symm (fixed, other)) ∂volume :=
      lintegral_retainedFixedTopKernel schedule hp presentations epsilon fixed hQ
    _ = ∫⁻ phase : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          ((topSplit hp).symm (fixed, chart.symm phase)) ∂volume :=
      MeasurePreserving.lintegral_map_equiv
        (fun other : ComplementTopPhase d hp => ∫⁻ state, Q state
          ∂backwardRegularStateKernel schedule hp presentations epsilon
            ((topSplit hp).symm (fixed, other)))
        chart.symm (preserving.symm chart)
    _ = _ := lintegral_congr fun phase => by
      rw [complementTopPhaseChart_symm_apply]

end Coordinates

end

end Boltzmann.Molecule.OriginalTwoTopComplementChart
