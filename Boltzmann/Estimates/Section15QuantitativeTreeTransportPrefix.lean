module

public import Boltzmann.Estimates.Section15QuantitativeTreeTransportStatement

/-!
# Section 15 tree, file 11: relayering certified deletion prefixes

Locked source: arXiv:2408.07818v3, Definition 3.10 (O-deletion, printed page
28) and Definition 8.10 (deletion prefixes of a legal word, printed page 84).

A certified O-deletion records the finish values only in its law
`finishLayer_map` and in the two well-formedness certificates; every other
field reads the incidence, the initial links, the bounds, the atom layers or
the start layers. Hence a dominating relayering of the source is carried to
a relayering of the target (`relayerODeletion`) by copying every other field
literally, and a whole prefix is relayered step by step (`relayerPrefix`).

The relayered prefix has literally the same state transport, the same
bottom-end and link equivalences and the same line equivalence: these are
proved by `rfl` or by the recursion of the prefix. Targets T1 and T2 are
proved here.

Nonclaims: no word or output is transported here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeTransport

open Classical Boltzmann.Molecule Boltzmann.HardSphere

noncomputable section

/-! ## Well-formedness and domination (targets T1, T2) -/

theorem withFinish_wellFormed (data : MoleculeData)
    (finish : data.incidence.Line → FinishLayer data.layers.bounds)
    (wf : data.WellFormed) (dominates : FinishDominates data finish) :
    (withFinish data finish).WellFormed := by
  refine ⟨wf.linePathWellFormed, wf.atomsHaveTwoTopPorts, wf.atomsHaveTwoBottomPorts,
    wf.parentAcyclic, ⟨wf.layerWellFormed.parentLayersMonotone, ?_⟩,
    ⟨wf.initialLinkWellFormed.linkEnds_injective, wf.initialLinkWellFormed.ellLo_eq_one,
      wf.initialLinkWellFormed.endpoints_start_at_one⟩⟩
  intro atom line on
  have within := wf.layerWellFormed.atomsWithinLifespans on
  exact ⟨within.1, dominates line _ within.2⟩

/-- Target T1. -/
theorem withFinishWellFormed : WithFinishWellFormed := withFinish_wellFormed

theorem contains_cast_iff {first second : LayerBounds} (h : first = second)
    (finish : FinishLayer first) (layer : AtomLayer second) :
    (FinishLayer.cast h finish).Contains layer ↔
      finish.Contains (AtomLayer.cast h.symm layer) := by
  cases h
  rfl

theorem pushFinish_dominates {source target : MoleculeData} (deletion : ODeletion source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) :
    FinishDominates target (pushFinishODeletion deletion finish) := by
  intro line layer contains
  have map := deletion.finishLayer_map (deletion.lineEquiv.symm line)
  rw [Equiv.apply_symm_apply] at map
  rw [map, contains_cast_iff] at contains
  unfold pushFinishODeletion
  rw [contains_cast_iff]
  exact dominates _ _ contains

/-- Target T2. -/
theorem pushFinishDominates : PushFinishDominates := pushFinish_dominates

/-! ## Relayered deletions -/

/-- One certified O-deletion, relayered: every field other than the two
certificates and the finish law is copied literally. -/
def relayerODeletion {source target : MoleculeData} (deletion : ODeletion source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) :
    ODeletion (withFinish source finish) (withFinish target (pushFinishODeletion deletion finish)) :=
  { deletion with
    sourceWellFormed := withFinish_wellFormed source finish deletion.sourceWellFormed dominates
    targetWellFormed := withFinish_wellFormed target _ deletion.targetWellFormed
      (pushFinish_dominates deletion finish dominates)
    finishLayer_map := fun line => by
      change FinishLayer.cast deletion.bounds_eq
          (finish (deletion.lineEquiv.symm (deletion.lineEquiv line))) =
        FinishLayer.cast deletion.bounds_eq (finish line)
      rw [Equiv.symm_apply_apply] }

/-- A whole deletion prefix, relayered step by step. -/
def relayerPrefix : {source target : MoleculeData} → (trace : ODeletionPrefix source target) →
    (finish : source.incidence.Line → FinishLayer source.layers.bounds) →
    FinishDominates source finish →
    ODeletionPrefix (withFinish source finish) (withFinish target (pushFinishPrefix trace finish))
  | _, _, .done data wellFormed, finish, dominates =>
      .done (withFinish data finish) (withFinish_wellFormed data finish wellFormed dominates)
  | _, _, .step first rest, finish, dominates =>
      .step (relayerODeletion first finish dominates)
        (relayerPrefix rest (pushFinishODeletion first finish)
          (pushFinish_dominates first finish dominates))

/-! ## The relayered prefix reads the same data -/

theorem relayerODeletion_stateTransport {d : ℕ} {source target : MoleculeData}
    (deletion : ODeletion source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) :
    (relayerODeletion deletion finish dominates).definition73RealAssociatedStateTransport (d := d) =
      deletion.definition73RealAssociatedStateTransport :=
  rfl

theorem relayerPrefix_stateTransport {d : ℕ} {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) :
    (relayerPrefix trace finish dominates).stateTransport (d := d) = trace.stateTransport := by
  induction trace with
  | done data wellFormed => rfl
  | step first rest ih =>
      funext state
      exact congrFun (ih (pushFinishODeletion first finish)
        (pushFinish_dominates first finish dominates))
        (first.definition73RealAssociatedStateTransport state)

theorem relayerPrefix_bottomEndEquiv {source target : MoleculeData}
    (trace : ODeletionPrefix source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds)
    (dominates : FinishDominates source finish) :
    q1218_actual_prefix_bottomEndEquiv (relayerPrefix trace finish dominates) =
      q1218_actual_prefix_bottomEndEquiv trace := by
  induction trace with
  | done data wellFormed => rfl
  | step first rest ih =>
      exact congrArg (first.bottomEndEquiv.trans ·)
        (ih (pushFinishODeletion first finish) (pushFinish_dominates first finish dominates))

end

end Boltzmann.Estimates.Section15QuantitativeTreeTransport
