module

public import Boltzmann.Molecule.Definition73OneCollisionReductionPhases
public import Boltzmann.Molecule.Definition73RegularClockCoordinates

/-!
# Exact normalized bottom phases of the constructed single-C reduction

Locked source: arXiv:2408.07818v3, Definitions 3.6 and 3.8,
Definition 7.3 and Remark 7.4, printed pages 27--28 and 64.

The new full single-C molecule has its actual normalized line labels given
by the underlying Fin 2 coordinate. Its bottom ends are exactly edges zero
and two, as proved from the existing bottom-end predicate. The inverse of
the existing bottom-to-normalized measurable equivalence therefore reads
the literal incoming two-particle configuration.

The local reduction bottom equals that inverse tuple. Its absolute-clock
bottom is the existing inverse free-transport clock map applied to the
same tuple, with origin (layer - 1) * tau. No endpoint, phase, label or
clock alignment premise is supplied. This is a result for the explicitly
constructed example only; it does not resolve general reduction-label
alignment, prescribed dynamics or a physical-indicator equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped NNReal

noncomputable section

/-- The literal particle labels of the full two-line construction. -/
def definition73OneCollisionNormalizedLineLabeling (layer : ℕ) :
    NormalizedLineLabeling (definition73OneCollisionFullMoleculeData layer).incidence :=
  Identity.equivFin

private theorem normalizedBottomEquiv_symm_apply {M : RawIncidence} {d : ℕ}
    (ends : M.LineEndWellFormed) (labels : NormalizedLineLabeling M)
    (initial : Configuration d M.lineCount) (edge : M.BottomEnd) :
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends labels d).symm
        initial edge = initial (labels (M.lineOfEdge edge.1)) := by
  have hreader := definition73BottomEndToNormalizedConfigurationMeasurableEquiv_apply
    ends labels d
    ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv ends labels d).symm initial)
    (M.lineOfEdge edge.1)
  simpa only [MeasurableEquiv.apply_symm_apply, ends.bottomEndOf_lineOfEdge] using hreader.symm

private theorem oneCollisionFullBottom_index (layer : ℕ)
    (edge : (definition73OneCollisionFullMoleculeData layer).incidence.BottomEnd) :
    edge.1.val.val = 0 ∨ edge.1.val.val = 2 := by
  rcases edge with ⟨⟨index⟩, hbottom⟩
  fin_cases index
  · exact Or.inl rfl
  · exact False.elim ((by
      change ¬ (definition73OneCollisionFullMoleculeData 0).incidence.IsBottomEnd
        ⟨⟨1, of_decide_eq_true rfl⟩⟩
      unfold RawIncidence.IsBottomEnd
      decide :
      ¬ (definition73OneCollisionFullMoleculeData layer).incidence.IsBottomEnd
        ⟨⟨1, of_decide_eq_true rfl⟩⟩) hbottom)
  · exact Or.inr rfl
  · exact False.elim ((by
      change ¬ (definition73OneCollisionFullMoleculeData 0).incidence.IsBottomEnd
        ⟨⟨3, of_decide_eq_true rfl⟩⟩
      unfold RawIncidence.IsBottomEnd
      decide :
      ¬ (definition73OneCollisionFullMoleculeData layer).incidence.IsBottomEnd
        ⟨⟨3, of_decide_eq_true rfl⟩⟩) hbottom)

variable {d : ℕ} {epsilon : ℝ} (hepsilon : 0 < epsilon)
  (incoming : PhasePoint d × PhasePoint d) (time : ℝ≥0)
  (hstrict : (time : ℝ) ∈ definition73IncomingTimes
    (incoming.1.1 - incoming.2.1) (incoming.1.2 - incoming.2.2))
  (hradius : ‖incoming.1.1 - incoming.2.1 +
    (time : ℝ) • (incoming.1.2 - incoming.2.2)‖ = epsilon)
  (hd : 2 ≤ d) (layer : ℕ) (hlayer : 1 ≤ layer)
  (tau : ℝ≥0) (htau : 0 < tau) (htime : time ≤ tau)

/-- The actual local-clock bottom is the inverse existing normalized
coordinate map applied to the literal ordered incoming configuration. -/
theorem definition73OneCollisionFullReduction_localBottomPhases :
    definition73BottomEndPhaseRestriction
      (definition73OneCollisionFullReduction hepsilon incoming time hstrict hradius
        hd layer hlayer tau htau htime).localClockEdgePhase =
      (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
        (definition73OneCollisionFullMoleculeData_spec layer).2.1.lineEndWellFormed
        (definition73OneCollisionNormalizedLineLabeling layer) d).symm
          (fun particle : Fin 2 ↦ if particle = 0 then incoming.1 else incoming.2) := by
  funext edge
  rw [definition73BottomEndPhaseRestriction_apply,
    definition73OneCollisionFullReduction_localClockEdgePhase,
    normalizedBottomEquiv_symm_apply]
  have heven : edge.1.val.val % 2 = 0 := by
    rcases oneCollisionFullBottom_index layer edge with hzero | htwo
    · rw [hzero]
    · rw [htwo]
  rw [ite_eq_left heven]
  change (if edge.1.val.val / 2 = 0 then incoming.1 else incoming.2) =
    (if ((definition73OneCollisionFullMoleculeData layer).incidence.lineOfEdge edge.1).val = (0 : Fin 2)
      then incoming.1 else incoming.2)
  have hline :
      ((definition73OneCollisionFullMoleculeData layer).incidence.lineOfEdge edge.1).val.val =
        edge.1.val.val / 2 := rfl
  simp only [Fin.ext_iff, hline]
  rfl

/-- Absolute paper-time zero is exactly the bottom clock-origin map of
the same normalized incoming tuple, at every positive physical layer. -/
theorem definition73OneCollisionFullReduction_absoluteBottomPhases :
    definition73BottomEndPhaseRestriction
      (definition73OneCollisionFullReduction hepsilon incoming time hstrict hradius
        hd layer hlayer tau htau htime).absoluteClockEdgePhase =
      definition73BottomClockOriginMeasurableEquiv (((layer : ℝ) - 1) * (tau : ℝ))
        ((definition73BottomEndToNormalizedConfigurationMeasurableEquiv
          (definition73OneCollisionFullMoleculeData_spec layer).2.1.lineEndWellFormed
          (definition73OneCollisionNormalizedLineLabeling layer) d).symm
            (fun particle : Fin 2 ↦ if particle = 0 then incoming.1 else incoming.2)) := by
  funext edge
  have hlocal := congrFun (definition73OneCollisionFullReduction_localBottomPhases
    hepsilon incoming time hstrict hradius hd layer hlayer tau htau htime) edge
  change Kinetic.freeTransport (-(((layer : ℝ) - 1) * (tau : ℝ)))
      (definition73BottomEndPhaseRestriction
        (definition73OneCollisionFullReduction hepsilon incoming time hstrict hradius
          hd layer hlayer tau htau htime).localClockEdgePhase edge) = _
  exact congrArg (Kinetic.freeTransport (-(((layer : ℝ) - 1) * (tau : ℝ)))) hlocal

end

end Boltzmann.Molecule
