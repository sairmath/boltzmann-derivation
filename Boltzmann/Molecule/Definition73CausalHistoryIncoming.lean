module

public import Boltzmann.Molecule.Definition73AtomOutputHistoryKernel
public import Boltzmann.Molecule.Definition73ScheduledPrefixAgreement

/-!
# Exact causal incoming readers on reduced output histories

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67. At a literal child-before-parent schedule index, each
incoming edge is either an actual bottom end or the unique top-output slot
of a strictly earlier atom. The inverse edge address and actual parent
order derive this fact; it is not a causal-kernel hypothesis.

The reduced prefix contains all bottom phases and the ordered output phase
pairs at earlier indices. It contains no stored atom times. Incoming phases
are read directly from those actual shared coordinates, without default
future values or independent atom-local incoming copies. An exact bridge to
the inverse all-edge/history chart proves factorization of the actual local
output kernel through this reduced prefix, for every real radius parameter.

This does not equate whole history-update fibers with different untouched
coordinates. It supplies neither time restrictions nor a complete dependent
history-product assembly, ambient/singular measure identification, physical
indicator, or global Delta assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory

noncomputable section

/-- All actual bottom phases and precisely the ordered phase pairs in a
finite earlier prefix. Stored times are intentionally absent. -/
abbrev Definition73CausalHistoryPrefix (d : ℕ) (M : RawIncidence) (count : ℕ) :=
  Definition73BottomEndPhaseConfiguration d M ×
    (Fin count → PhasePoint d × PhasePoint d)

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

/-- Literal restriction of the full atom history to its earlier phase pairs,
retaining every bottom phase, including fixed and empty bottom ends. -/
def definition73CausalHistoryPrefixProjection
    (schedule : M.Definition73AtomLinearization) (index : Fin M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    Definition73CausalHistoryPrefix d M index.val :=
  (history.1, fun earlier ↦
    (history.2 (schedule.atomAt
      ⟨earlier.val, Nat.lt_trans earlier.isLt index.isLt⟩)).1)

/-- The reduced prefix is an actual measurable coordinate projection. -/
theorem measurable_definition73CausalHistoryPrefixProjection
    (schedule : M.Definition73AtomLinearization) (index : Fin M.atomCount) :
    Measurable (schedule.definition73CausalHistoryPrefixProjection (d := d) index) := by
  unfold definition73CausalHistoryPrefixProjection
  fun_prop

private theorem historyInputAddress_before
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) {port : M.Port}
    (hbottom : port ∈ M.bottomPortsAt (schedule.atomAt index))
    (atomSlot : M.Atom × Fin 2)
    (haddress : (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
      hpath presentations).symm (M.portEdge port) = .inr atomSlot) :
    (schedule.indexOf atomSlot.1).val < index.val := by
  have hshared : (presentations atomSlot.1).topEdgeAtSlot atomSlot.2 =
      M.portEdge port := by
    have h := congrArg
      (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots hpath presentations)
      haddress
    simpa only [Equiv.apply_symm_apply,
      RawIncidence.definition73EdgeEquivBottomEndSumTopSlots_apply_inr] using h.symm
  have hbefore := schedule.indexOf_lt_of_topSlot_eq_bottomPort
    hpath presentations hbottom hshared
  change (schedule.indexOf atomSlot.1).val <
    (schedule.indexOf (schedule.atomAt index)).val at hbefore
  simpa only [indexOf_atomAt] using hbefore

private def causalHistoryPortPhase
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (port : M.Port)
    (hbottom : port ∈ M.bottomPortsAt (schedule.atomAt index))
    (earlierData : Definition73CausalHistoryPrefix d M index.val) : PhasePoint d :=
  match haddress : (RawIncidence.definition73EdgeEquivBottomEndSumTopSlots
      hpath presentations).symm (M.portEdge port) with
  | .inl bottom => earlierData.1 bottom
  | .inr atomSlot =>
    let earlier : Fin index.val := ⟨(schedule.indexOf atomSlot.1).val,
      historyInputAddress_before schedule hpath presentations index hbottom atomSlot haddress⟩
    if atomSlot.2 = 0 then (earlierData.2 earlier).1 else (earlierData.2 earlier).2

private theorem measurable_causalHistoryPortPhase
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (port : M.Port)
    (hbottom : port ∈ M.bottomPortsAt (schedule.atomAt index)) :
    Measurable (causalHistoryPortPhase (d := d)
      schedule hpath presentations index port hbottom) := by
  unfold causalHistoryPortPhase
  split
  · fun_prop
  · split_ifs <;> fun_prop

private theorem decodedPhase_eq_causalHistoryPortPhase
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (port : M.Port)
    (hbottom : port ∈ M.bottomPortsAt (schedule.atomAt index))
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1
        (M.portEdge port) =
      causalHistoryPortPhase schedule hpath presentations index port hbottom
        (schedule.definition73CausalHistoryPrefixProjection index history) := by
  symm
  unfold causalHistoryPortPhase
  split
  · rename_i bottom haddress
    rw [definition73AtomOutputHistoryMeasurableEquiv_symm_apply]
    simp [haddress, definition73CausalHistoryPrefixProjection]
  · rename_i atomSlot haddress
    rw [definition73AtomOutputHistoryMeasurableEquiv_symm_apply]
    simp [haddress, definition73CausalHistoryPrefixProjection]

/-- The current atom's two ordered incoming phases, read directly from the
exact bottom or earlier top-slot addresses in the reduced prefix. -/
def definition73CausalHistoryIncomingPhasePair
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    (earlierData : Definition73CausalHistoryPrefix d M index.val) :
    PhasePoint d × PhasePoint d :=
  (causalHistoryPortPhase schedule hpath presentations index
      (presentations (schedule.atomAt index)).bottomFirst
      (presentations (schedule.atomAt index)).bottomFirst_mem earlierData,
    causalHistoryPortPhase schedule hpath presentations index
      (presentations (schedule.atomAt index)).bottomSecond
      (presentations (schedule.atomAt index)).bottomSecond_mem earlierData)

/-- The direct causal incoming reader is measurable on the actual prefix
carrier; no measurable selection of compatible incoming data is required. -/
theorem measurable_definition73CausalHistoryIncomingPhasePair
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) :
    Measurable
      (schedule.definition73CausalHistoryIncomingPhasePair (d := d)
        hpath presentations index) := by
  exact (measurable_causalHistoryPortPhase schedule hpath presentations index _
    (presentations (schedule.atomAt index)).bottomFirst_mem).prodMk
      (measurable_causalHistoryPortPhase schedule hpath presentations index _
        (presentations (schedule.atomAt index)).bottomSecond_mem)

/-- Exact original-source input factorization. Current and future phases,
and every stored atom time, are unrestricted on both sides. -/
theorem incomingPhasePair_historyEquiv_symm_eq_causalPrefix
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount)
    (history : Definition73BottomEndPhaseConfiguration d M ×
      (M.Atom → Definition73LocalPhaseTimeOutput d)) :
    (presentations (schedule.atomAt index)).incomingPhasePair
        ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm history).1 =
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index
        (schedule.definition73CausalHistoryPrefixProjection index history) := by
  apply Prod.ext
  · exact decodedPhase_eq_causalHistoryPortPhase schedule hpath presentations index _
      (presentations (schedule.atomAt index)).bottomFirst_mem history
  · exact decodedPhase_eq_causalHistoryPortPhase schedule hpath presentations index _
      (presentations (schedule.atomAt index)).bottomSecond_mem history

/-- The genuine next local-output law on the reduced prefix, retaining the
original atom kind, real radius parameter, ordered phase pair, and time output. -/
def definition73CausalHistoryPrefixKernel
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    Kernel (Definition73CausalHistoryPrefix d M index.val)
      (Definition73LocalPhaseTimeOutput d) :=
  (definition73PhaseTimeRegularContactKernel d (M.atomKind (schedule.atomAt index))).comap
    (fun earlierData ↦ (epsilon,
      schedule.definition73CausalHistoryIncomingPhasePair hpath presentations index earlierData))
    (measurable_const.prodMk
      (schedule.measurable_definition73CausalHistoryIncomingPhasePair hpath presentations index))

/-- The actual raw local-output kernel pulled to full history coordinates
is exactly the reduced-prefix kernel pulled back by the literal projection. -/
theorem rawAtomPhaseTimeKernel_comap_history_eq_causalPrefix
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (epsilon : ℝ) :
    ((presentations (schedule.atomAt index)).definition73RawAtomPhaseTimeKernel
        (d := d) epsilon).comap
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
        (definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm.measurable =
      (schedule.definition73CausalHistoryPrefixKernel hpath presentations index epsilon).comap
        (schedule.definition73CausalHistoryPrefixProjection index)
        (schedule.measurable_definition73CausalHistoryPrefixProjection index) := by
  apply Kernel.ext
  intro history
  simp only [Kernel.comap_apply,
    Definition73AtomBranchPresentation.definition73RawAtomPhaseTimeKernel_apply,
    definition73CausalHistoryPrefixKernel,
    schedule.incomingPhasePair_historyEquiv_symm_eq_causalPrefix
      hpath presentations index history]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
