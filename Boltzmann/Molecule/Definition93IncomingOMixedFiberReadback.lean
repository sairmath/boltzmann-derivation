module

public import Boltzmann.Molecule.Definition93IncomingOMixedTopChart
public import Boltzmann.Molecule.Definition93IncomingOMixedFixedPairVolume
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# Literal mixed boundary readback inside each constructed backward fiber



Locked arXiv:2408.07818v3, Definition7.3, printed64--65, and complete
Proposition9.3(1), printed78--79. The actual backward recursion supplies
original top readback and all original contact equations at EVERY input.
At G=O those equations preserve the pair, so its original bottom1 equals
the supplied G.top1 phase inside this SAME constructed source. The original
fixed flags are unchanged. The literal ALL-fixed chart then recovers the
entire supplied original boundary, for each free phase.

If the native nonnegative backward density is nonzero, the original Q
support bounds on F.top0 and G.bottom1 bound the supplied fixed phases.
This uses one state with simultaneous actual-source readback, not an
ambient AE restriction, an assumed alignment or a normalization of mass.
No Q measurability, L1 or finite mass is needed. Positive radius is retained
from the existing every-input backward contact theorem; all natural
dimensions are allowed. This does not identify an independently defined
physical conditional fiber, provide analytic gain or construct Delta.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedFiberReadback

open Classical MeasureTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume
open RegularJointBackwardAssembly BackwardRawTopReadback
open scoped ENNReal

noncomputable section

variable {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
  (fixed_shape : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges ↔
      edge = (presentations F).topEdgeAtSlot 0 ∨
      edge = (presentations G).bottomEdgeAtSlot 1)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  (schedule : data.incidence.Definition73AtomLinearization)
  (hO : data.incidence.atomKind G = .O) {epsilon : ℝ} (he : 0 < epsilon)
  (fixed : Definition73FixedPhaseConfiguration d data.incidence)

include hO he

/-- Every actual backward fiber at the original mixed chart reads back
the entire literal ALL-fixed tuple, without transferring an outer null set. -/
theorem backward_ae_original_fixed_readback (free : PhasePoint d) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    ∀ᵐ state ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
      presentations epsilon
      (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2))),
      definition73RestrictFixedPhase d data.incidence state.1 = fixed := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let top := topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2))
  filter_upwards [backwardRegularStateKernel_ae_originalTop schedule
    wellFormed.linePathWellFormed presentations epsilon top,
    FixedTopContactSupport.backwardRegularStateKernel_ae_contact schedule
      wellFormed.linePathWellFormed presentations he top] with state topRead regular
  have coordinates := originalTopTripleChart_originalTopReader data wellFormed F G
    different exhaustive presentations bond bondForm uniqueBond secondBond noEmpty d state
  rw [topRead] at coordinates
  change topChart top = _ at coordinates
  have triple :
      (state.1 ((presentations F).topEdgeAtSlot 0),
       (state.1 ((presentations F).topEdgeAtSlot 1),
        state.1 ((presentations G).topEdgeAtSlot 1))) =
      ((fixedChart fixed).1, (free, (fixedChart fixed).2)) :=
    coordinates.symm.trans (topChart.apply_symm_apply _)
  have output : (presentations G).outgoingPhasePair state.1 =
      (presentations G).incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using (regular G).2.2
  have same : state.1 ((presentations G).topEdgeAtSlot 1) =
      state.1 ((presentations G).bottomEdgeAtSlot 1) := congrArg Prod.snd output
  apply fixedChart.injective
  change (state.1 ((presentations F).topEdgeAtSlot 0),
    state.1 ((presentations G).bottomEdgeAtSlot 1)) = fixedChart fixed
  apply Prod.ext
  · exact congrArg (fun p : PhasePoint d × (PhasePoint d × PhasePoint d) => p.1) triple
  · exact same.symm.trans
      (congrArg (fun p : PhasePoint d × (PhasePoint d × PhasePoint d) => p.2.2) triple)

/-- Nonzero native backward density forces both supplied original fixed
endpoint speeds from the SAME Q support, without measurability or L1. -/
theorem fixed_endpoint_speeds_of_density_ne_zero
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (R : ℝ)
    (support : ∀ state, Q state ≠ 0 →
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ R ∧
        ‖(state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ≤ R) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
    (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
      ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed
        presentations epsilon
        (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2)))
      ∂(volume : Measure (PhasePoint d))) ≠ 0 →
      ‖(fixedChart fixed).1.2‖ ≤ R ∧ ‖(fixedChart fixed).2.2‖ ≤ R := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let kernel := fun free : PhasePoint d => backwardRegularStateKernel schedule
    wellFormed.linePathWellFormed presentations epsilon
      (topChart.symm ((fixedChart fixed).1, (free, (fixedChart fixed).2)))
  change (∫⁻ free : PhasePoint d, ∫⁻ state, Q state ∂kernel free
    ∂(volume : Measure (PhasePoint d))) ≠ 0 → _
  intro nonzero
  have someFree : ∃ free : PhasePoint d, (∫⁻ state, Q state ∂kernel free) ≠ 0 := by
    by_contra absent
    push Not at absent
    exact nonzero (by simp only [absent, lintegral_zero])
  obtain ⟨free, innerNonzero⟩ := someFree
  have reads := backward_ae_original_fixed_readback data wellFormed F G different
    exhaustive presentations bond bondForm uniqueBond secondBond fixed_shape noEmpty
    schedule hO he fixed free
  change ∀ᵐ state ∂kernel free,
    definition73RestrictFixedPhase d data.incidence state.1 = fixed at reads
  have someState : ∃ state, Q state ≠ 0 ∧
      definition73RestrictFixedPhase d data.incidence state.1 = fixed := by
    by_contra absent
    apply innerNonzero
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [reads] with state read
    by_contra qNonzero
    exact absent ⟨state, qNonzero, read⟩
  obtain ⟨state, qNonzero, read⟩ := someState
  have pair := congrArg fixedChart read
  change (state.1 ((presentations F).topEdgeAtSlot 0),
    state.1 ((presentations G).bottomEdgeAtSlot 1)) = fixedChart fixed at pair
  have speeds := support state qNonzero
  have firstRead : state.1 ((presentations F).topEdgeAtSlot 0) =
      (fixedChart fixed).1 := congrArg Prod.fst pair
  have lastRead : state.1 ((presentations G).bottomEdgeAtSlot 1) =
      (fixedChart fixed).2 := congrArg Prod.snd pair
  rw [firstRead, lastRead] at speeds
  exact speeds

end

end Boltzmann.Molecule.IncomingOMixedFiberReadback
