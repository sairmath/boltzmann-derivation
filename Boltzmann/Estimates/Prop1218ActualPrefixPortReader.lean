module

public import Boltzmann.Estimates.Prop1218ActualPrefixPhysicalState

/-!
# Literal retained ports of the actual prefix

Compose the genuine inverse port equivalences in the actual deletion order.
Every final port retains its original owner and side, while its target edge
is the actual composite quotient of that same original port edge. Reading a
regular state at a retained port therefore gives the original physical phase.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- The actual inverse port names compose to an embedding in the original
port carrier, just as the existing retained-atom reader does. -/
noncomputable def q1218_actual_prefix_portEmbedding :
    {source target : MoleculeData} → ODeletionPrefix source target →
      target.incidence.Port ↪ source.incidence.Port
  | _, _, .done _ _ => ⟨fun port => port, fun _ _ same => same⟩
  | _, _, .step first rest =>
      { toFun := fun port =>
          (first.portEquiv.symm (q1218_actual_prefix_portEmbedding rest port)).val
        inj' := by
          intro p q same
          apply (q1218_actual_prefix_portEmbedding rest).injective
          exact first.portEquiv.symm.injective (Subtype.ext same) }

/-- Retained port ownership is the SAME original atom embedding. -/
theorem q1218_actual_prefix_portAtom
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ port, source.incidence.portAtom (q1218_actual_prefix_portEmbedding trace port) =
      trace.retainedAtomEmbedding (target.incidence.portAtom port) := by
  induction trace with
  | done _ _ => intro port; rfl
  | step first rest ih =>
      intro port
      have owner := first.portAtom_map
        (first.portEquiv.symm (q1218_actual_prefix_portEmbedding rest port))
      simp only [Equiv.apply_symm_apply] at owner
      have atom := congrArg (fun a => (first.atomEquiv.symm a).val) owner
      simp only [Equiv.symm_apply_apply] at atom
      exact atom.symm.trans
        (congrArg (fun a => (first.atomEquiv.symm a).val) (ih port))

/-- No side flip or new port identity is used by the actual O prefix. -/
theorem q1218_actual_prefix_portSide
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ port, target.incidence.portSide port =
      source.incidence.portSide (q1218_actual_prefix_portEmbedding trace port) := by
  induction trace with
  | done _ _ => intro port; rfl
  | step first rest ih =>
      intro port
      have side := first.portSide_map
        (first.portEquiv.symm (q1218_actual_prefix_portEmbedding rest port))
      simp only [Equiv.apply_symm_apply] at side
      exact (ih port).trans side

/-- Literal port edges commute with the actual composite edge quotient. -/
theorem q1218_actual_prefix_portEdge
    {source target : MoleculeData} (trace : ODeletionPrefix source target) :
    ∀ port, target.incidence.portEdge port =
      trace.edgeMap (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)) := by
  induction trace with
  | done _ _ => intro port; rfl
  | step first rest ih =>
      intro port
      have edge := first.portEdge_map
        (first.portEquiv.symm (q1218_actual_prefix_portEmbedding rest port))
      simp only [Equiv.apply_symm_apply] at edge
      exact (ih port).trans (congrArg rest.edgeMap edge)

/-- Read original physical phase at each actual retained port, including
ports whose original edge was a deleted lower representative. -/
theorem q1218_actual_prefix_portPhase
    {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (port : target.incidence.Port) :
    (trace.stateTransport state).1 (target.incidence.portEdge port) =
      state.1 (source.incidence.portEdge (q1218_actual_prefix_portEmbedding trace port)) := by
  rw [q1218_actual_prefix_portEdge trace port]
  exact q1218_actual_prefix_phase trace presentations epsilon state regular _

end Boltzmann.HardSphere
