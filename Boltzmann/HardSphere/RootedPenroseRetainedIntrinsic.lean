module

public import Boltzmann.HardSphere.RootedPenroseRetainedCarrier

/-!
# Intrinsic retained-component carrier

For a certified Definition 5.10 creation trace, the retained complete
components were originally defined by transport back to the rooted auxiliary
graph.  This file proves that the resulting finite carrier has an intrinsic
description on the literal target molecule: a component is retained exactly
when it owns a particle line whose physical label lies in `[1,s]`.

Consequently, two certified traces with the same literal target molecule and
the same external-root cutoff induce identical retained and discarded
complete-component carriers.  This is only trace-independence of the target
component partition: it does not identify the schedule or trace data
themselves, and it does not assert choice independence for any finer pair
class, restriction realization, or operator carrier.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
  {G : Finset (Definition510PossibleOverlap base)}
  {schedule : Definition510OverlapSchedule base G}
  {target : LabeledMolecule}

/-- Intrinsic target-molecule characterization of the retained complete
component carrier.  The right-hand side mentions only exact target component
ownership, physical line labels, and the literal interval `[1,s]`. -/
theorem mem_targetRetainedComponents_iff_exists_line_label_mem_Icc
    (trace : Definition510CreationTrace base G schedule target)
    (s_le_N : s ≤ N) (component : Definition57ExactComponent target) :
    component ∈ trace.targetRetainedComponents s_le_N ↔
      ∃ line : target.data.incidence.Line,
        definition57ExactComponentOfLine target line = component ∧
          target.labels line ∈ Finset.Icc 1 s := by
  constructor
  · exact trace.exists_line_label_mem_Icc_of_mem_targetRetainedComponents
      s_le_N component
  · rintro ⟨line, hcomponent, hlabel⟩
    let root : Definition510Root s := ⟨target.labels line, hlabel⟩
    have hline : line = trace.targetExternalRootLine s_le_N root := by
      apply target.labels.injective
      exact (trace.targetExternalRootLine_label s_le_N root).symm
    rw [trace.mem_targetRetainedComponents_iff]
    refine ⟨root, ?_⟩
    rw [((definition510RootedTruncatedPenroseData base s_le_N).graphAt G)
      |>.mem_componentVertices_iff]
    rw [← hcomponent, hline,
      trace.targetComponentEquiv_componentOf_targetExternalRootLine]

variable {N₁ ell₁ N₂ ell₂ : ℕ}
  {base₁ : Definition55FullOneLayerCMolecule N₁ ell₁}
  {base₂ : Definition55FullOneLayerCMolecule N₂ ell₂}
  {G₁ : Finset (Definition510PossibleOverlap base₁)}
  {G₂ : Finset (Definition510PossibleOverlap base₂)}
  {schedule₁ : Definition510OverlapSchedule base₁ G₁}
  {schedule₂ : Definition510OverlapSchedule base₂ G₂}

/-- Certified traces ending at the same literal target molecule and using the
same external-root cutoff induce the same retained complete-component
carrier.  Their base molecules, selected overlap sets, and schedules may
differ. -/
theorem targetRetainedComponents_eq_of_sameTarget
    (trace₁ : Definition510CreationTrace base₁ G₁ schedule₁ target)
    (trace₂ : Definition510CreationTrace base₂ G₂ schedule₂ target)
    (s_le_N₁ : s ≤ N₁) (s_le_N₂ : s ≤ N₂) :
    trace₁.targetRetainedComponents s_le_N₁ =
      trace₂.targetRetainedComponents s_le_N₂ := by
  ext component
  rw [trace₁.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc,
    trace₂.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc]

/-- Certified traces ending at the same literal target molecule and using the
same external-root cutoff induce the same discarded complete-component
carrier. -/
theorem targetDiscardedComponents_eq_of_sameTarget
    (trace₁ : Definition510CreationTrace base₁ G₁ schedule₁ target)
    (trace₂ : Definition510CreationTrace base₂ G₂ schedule₂ target)
    (s_le_N₁ : s ≤ N₁) (s_le_N₂ : s ≤ N₂) :
    trace₁.targetDiscardedComponents s_le_N₁ =
      trace₂.targetDiscardedComponents s_le_N₂ := by
  rw [targetDiscardedComponents, targetDiscardedComponents,
    trace₁.targetRetainedComponents_eq_of_sameTarget trace₂
      s_le_N₁ s_le_N₂]

end Definition510CreationTrace

end

end Boltzmann.HardSphere
