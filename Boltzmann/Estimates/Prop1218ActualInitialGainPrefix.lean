module

public import Boltzmann.Molecule.InitialGainWeight
public import Boltzmann.Estimates.Prop1213OriginalBoundaryPrefix

/-!
# Original isolated gain identities on the actual O-deletion prefix

Carry exactly the selected source bottom ends by the already proved actual
bottom-end equivalence. No target isolate set is recomputed. These marks
are the source for the unary branch of the actual Proposition 12.17 cut.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

private theorem startLayer_map {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (line : source.incidence.Line) :
    (target.layers.startLayer (trace.lineEquiv line)).val =
      (source.layers.startLayer line).val := by
  induction trace with
  | done _ _ => rfl
  | @step _ _ target first rest ih =>
      change (target.layers.startLayer (rest.lineEquiv (first.lineEquiv line))).val = _
      rw [ih, first.startLayer_map, AtomLayer.val_cast]

private theorem lineOfEdge_map {source target : MoleculeData}
    (trace : ODeletionPrefix source target) :
    ∀ edge, target.incidence.lineOfEdge (trace.edgeMap edge) =
      trace.lineEquiv (source.incidence.lineOfEdge edge) := by
  induction trace with
  | done _ _ => intro edge; rfl
  | step first rest ih =>
      intro edge
      exact (ih (first.edgeMap edge)).trans (congrArg rest.lineEquiv (first.lineOfEdge_map edge))

/-- The mark's actual bottom line is the original line under the same
surgery equivalence used by retained-line counting. -/
theorem q1218_initialGain_bottom_line {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (ending : source.incidence.BottomEnd) :
    target.incidence.lineOfEdge (q1218_actual_prefix_bottomEndEquiv trace ending).val =
      trace.lineEquiv (source.incidence.lineOfEdge ending.val) := by
  rw [q1218_actual_prefix_bottomEndEdge]
  exact lineOfEdge_map trace ending.val

/-- Every original selected gain survives, including a bottom made empty
by actual surgery; newly isolated bottoms receive no mark. -/
def q1218ActualInitialGain {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (gain : InitialGainSet source) : InitialGainSet target where
  ends := gain.ends.map (q1218_actual_prefix_bottomEndEquiv trace).toEmbedding
  lowestLayer h := by
    obtain ⟨ending, member⟩ := h
    obtain ⟨old, belongs, _⟩ := Finset.mem_map.mp member
    rw [← trace.bounds_eq]
    exact gain.lowestLayer ⟨old, belongs⟩
  startsAtOne ending member := by
    obtain ⟨old, belongs, rfl⟩ := Finset.mem_map.mp member
    change (target.layers.startLayer
      (target.incidence.lineOfEdge (q1218_actual_prefix_bottomEndEquiv trace old).val)).val = 1
    rw [q1218_initialGain_bottom_line, startLayer_map]
    exact gain.startsAtOne old belongs
  unlinked ending member link incident := by
    obtain ⟨old, belongs, rfl⟩ := Finset.mem_map.mp member
    obtain ⟨originalLink, rfl⟩ := (q1218_actual_prefix_linkEquiv trace).surjective link
    change q1218_actual_prefix_bottomEndEquiv trace old ∈
      target.links.linkEnds (q1218_actual_prefix_linkEquiv trace originalLink) at incident
    rw [q1218_actual_prefix_linkEnds] at incident
    obtain ⟨prior, attached, same⟩ := Sym2.mem_map.mp incident
    have equal := (q1218_actual_prefix_bottomEndEquiv trace).injective same
    subst prior
    exact gain.unlinked old belongs originalLink attached

@[simp] theorem q1218_actual_initialGain_mem {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (gain : InitialGainSet source)
    (ending : source.incidence.BottomEnd) :
    q1218_actual_prefix_bottomEndEquiv trace ending ∈ (q1218ActualInitialGain trace gain).ends ↔
      ending ∈ gain.ends := by
  change _ ∈ gain.ends.map (q1218_actual_prefix_bottomEndEquiv trace).toEmbedding ↔ _
  exact Finset.mem_map' _

/-- Read the canonical bottom end through actual surgery, not a chosen
endpoint of another line. -/
theorem q1218_initialGain_bottomOf {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (sourceWF : source.WellFormed)
    (targetWF : target.WellFormed) (line : source.incidence.Line) :
    targetWF.lineEndWellFormed.bottomEndOf (trace.lineEquiv line) =
      q1218_actual_prefix_bottomEndEquiv trace (sourceWF.lineEndWellFormed.bottomEndOf line) := by
  apply targetWF.lineEndWellFormed.lineEquivBottomEnd.symm.injective
  change target.incidence.lineOfEdge (targetWF.lineEndWellFormed.bottomEndOf (trace.lineEquiv line)).val =
    target.incidence.lineOfEdge (q1218_actual_prefix_bottomEndEquiv trace
      (sourceWF.lineEndWellFormed.bottomEndOf line)).val
  rw [targetWF.lineEndWellFormed.lineOfEdge_bottomEndOf,
    q1218_initialGain_bottom_line, sourceWF.lineEndWellFormed.lineOfEdge_bottomEndOf]

@[simp] theorem q1218_actual_initialGain_line_iff {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (gain : InitialGainSet source)
    (sourceWF : source.WellFormed) (targetWF : target.WellFormed) (line : source.incidence.Line) :
    (q1218ActualInitialGain trace gain).LineHasGain targetWF (trace.lineEquiv line) ↔
      gain.LineHasGain sourceWF line := by
  unfold InitialGainSet.LineHasGain
  rw [q1218_initialGain_bottomOf trace sourceWF targetWF, q1218_actual_initialGain_mem]

/-- This is the same original scalar on the same actual physical prefix. -/
theorem q1218_actual_initialGain_factor {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (gain : InitialGainSet source) (d : ℕ) (epsilon : ℝ) :
    (q1218ActualInitialGain trace gain).factor d epsilon = gain.factor d epsilon := by
  simp [InitialGainSet.factor, q1218ActualInitialGain]

/-- Actual phase and mark identity survive together on the very same
inherited endpoint. This uses the existing physical phase reader. -/
theorem q1218_actual_initialGain_phase {source target : MoleculeData}
    (trace : ODeletionPrefix source target) (gain : InitialGainSet source)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (ending : source.incidence.BottomEnd) (member : ending ∈ gain.ends) :
    q1218_actual_prefix_bottomEndEquiv trace ending ∈ (q1218ActualInitialGain trace gain).ends ∧
      (trace.stateTransport state).1 (q1218_actual_prefix_bottomEndEquiv trace ending).val =
        state.1 ending.val :=
  ⟨(q1218_actual_initialGain_mem trace gain ending).mpr member,
    q1218_actual_prefix_bottomEndPhase trace presentations epsilon state regular ending⟩

end
end Boltzmann.HardSphere
