module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Exact linear history coordinates and actual incoming derivatives

Locked source: arXiv:2408.07818v3, Definition 7.3 and the local coordinate
construction of Proposition 7.5, printed pages 64--67. The actual all-edge
and real-atom-time chart is a continuous real-linear equivalence onto all
literal bottom phases and the output-pair/time history at every atom.

The underlying equivalence is exactly the existing measurable chart. Its
forward function remains the actual bottom and atom-output readers, and
its inverse remains the original bottom/top-slot reconstruction. Continuity
of that inverse follows from coordinate selections at fixed edge addresses;
there is no choice of incoming phases independent of the shared history.

Every actual incoming pair is then an explicitly constructed continuous
linear map of the full history. Its Frechet derivative at every history
is that same map. No schedule, contact condition, radius, positive dimension,
norm choice, differentiability assumption, or supplementary structure on the
finite carriers is needed. Every original bottom end, including empty ends,
and every real atom time is retained. This is a coordinate and derivative
bridge only: there is no nonlinear residual Jacobian, determinant, volume
transport, regular-fiber existence, or global Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The existing exact all-edge/history measurable chart, equipped with its
derived real linearity and continuity in the native product topologies. -/
def definition73AtomOutputHistoryContinuousLinearEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    Definition73AllEdgeRealAssociatedVariables d M ≃L[ℝ]
      Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) where
  toLinearEquiv :=
    { toEquiv := (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).toEquiv
      map_add' := by
        intro first second
        rfl
      map_smul' := by
        intro scalar state
        rfl }
  continuous_toFun := by
    change Continuous (fun state : Definition73AllEdgeRealAssociatedVariables d M ↦
      (definition73BottomEndPhaseRestriction state.1,
        fun atom ↦ (presentations atom).kernelOutputCoordinates state))
    unfold definition73BottomEndPhaseRestriction
      RawIncidence.Definition73AtomBranchPresentation.kernelOutputCoordinates
      RawIncidence.Definition73AtomBranchPresentation.outgoingPhasePair
    fun_prop
  continuous_invFun := by
    change Continuous (fun history : Definition73BottomEndPhaseConfiguration d M ×
        (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history)
    simp_rw [definition73AtomOutputHistoryMeasurableEquiv_symm_apply]
    apply Continuous.prodMk
    · apply continuous_pi
      intro edge
      cases (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
          hpath presentations).symm edge with
      | inl bottom => fun_prop
      | inr atomSlot =>
        by_cases hslot : atomSlot.2 = 0
        · simp only [ite_eq_left hslot]
          fun_prop
        · simp only [ite_eq_right hslot]
          fun_prop
    · fun_prop

/-- The full underlying equivalence, including its inverse reconstruction,
is exactly the previously proved measurable history chart. -/
theorem definition73AtomOutputHistoryContinuousLinearEquiv_toEquiv
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    (definition73AtomOutputHistoryContinuousLinearEquiv (d := d)
      hpath presentations).toLinearEquiv.toEquiv =
      (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).toEquiv := rfl

/-- The two literal incoming-edge evaluations, composed with the exact
inverse history chart. This is the derivative map, not an independent input. -/
def definition73HistoryIncomingContinuousLinearMap
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom) :
    (Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) →L[ℝ]
        PhasePoint d × PhasePoint d :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M.Edge ↦ PhasePoint d)
      (M.portEdge (presentations atom).bottomFirst)).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : M.Edge ↦ PhasePoint d)
      (M.portEdge (presentations atom).bottomSecond))).comp
    ((ContinuousLinearMap.fst ℝ (Definition73AllEdgePhaseConfiguration d M)
      (Definition73RealAtomTimes M)).comp
        (definition73AtomOutputHistoryContinuousLinearEquiv hpath presentations).symm.toContinuousLinearMap)

/-- The derived linear map reads precisely the original presentation's
incoming pair from the inverse-chart shared state, at every full history. -/
theorem definition73HistoryIncomingContinuousLinearMap_apply
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    definition73HistoryIncomingContinuousLinearMap hpath presentations atom history =
      (presentations atom).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1 := rfl

/-- The actual full-history incoming reader has its explicitly derived
linear coordinate reader as Frechet derivative at every history. -/
theorem hasFDerivAt_definition73HistoryIncoming
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    HasFDerivAt
      (fun original : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        (presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm original).1)
      (definition73HistoryIncomingContinuousLinearMap hpath presentations atom) history :=
  (definition73HistoryIncomingContinuousLinearMap hpath presentations atom).hasFDerivAt

/-- Joint differentiability in every original bottom, atom-output and time
coordinate follows from the actual linear reader, without strictness assumptions. -/
theorem differentiable_definition73HistoryIncoming
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom) :
    Differentiable ℝ
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        (presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1) :=
  (definition73HistoryIncomingContinuousLinearMap hpath presentations atom).differentiable

/-- The actual incoming reader is continuous in the native full-history
product topology, not merely measurable for a substituted topology. -/
theorem continuous_definition73HistoryIncoming
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (atom : M.Atom) :
    Continuous
      (fun history : Definition73BottomEndPhaseConfiguration d M ×
          (M.Atom → Definition73LocalPhaseTimeOutput d) ↦
        (presentations atom).incomingPhasePair
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1) :=
  (definition73HistoryIncomingContinuousLinearMap hpath presentations atom).continuous

end

end Boltzmann.Molecule
