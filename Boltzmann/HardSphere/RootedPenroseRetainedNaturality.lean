module

public import Boltzmann.HardSphere.RootedPenroseRetainedIntrinsic
public import Boltzmann.HardSphere.ExactPenrosePhysicalIsoTransport

/-!
# Physical naturality of the retained-component partition

The retained complete components of a certified Definition 5.10 creation
trace are characterized intrinsically by ownership of a line whose physical
label lies in `[1,s]`.  Physical labeled-molecule isomorphisms preserve both
line ownership and every physical label.  The retained/discarded partition
therefore commutes exactly with the induced equivalence of complete
components.

This file proves naturality of the component partition only.  Lifting the
result to complete-component restriction molecules requires a separate
restriction-isomorphism construction.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

namespace Definition510CreationTrace

variable {s : ℕ}
  {N₁ ell₁ N₂ ell₂ : ℕ}
  {base₁ : Definition55FullOneLayerCMolecule N₁ ell₁}
  {base₂ : Definition55FullOneLayerCMolecule N₂ ell₂}
  {G₁ : Finset (Definition510PossibleOverlap base₁)}
  {G₂ : Finset (Definition510PossibleOverlap base₂)}
  {schedule₁ : Definition510OverlapSchedule base₁ G₁}
  {schedule₂ : Definition510OverlapSchedule base₂ G₂}
  {target₁ target₂ : LabeledMolecule}

/-- Membership in the retained component carrier commutes with a physical
isomorphism between the two literal creation targets. -/
theorem mem_targetRetainedComponents_map_iff
    (trace₁ : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (trace₂ : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (s_le_N₁ : s ≤ N₁) (s_le_N₂ : s ≤ N₂)
    (iso : PhysicalLabeledMoleculeIso target₁ target₂)
    (component : Definition57ExactComponent target₁) :
    iso.exactComponentEquiv component ∈
        trace₂.targetRetainedComponents s_le_N₂ ↔
      component ∈ trace₁.targetRetainedComponents s_le_N₁ := by
  rw [trace₂.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc,
    trace₁.mem_targetRetainedComponents_iff_exists_line_label_mem_Icc]
  constructor
  · rintro ⟨targetLine, hcomponent, hlabel⟩
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    refine ⟨sourceLine, ?_, ?_⟩
    · apply iso.exactComponentEquiv.injective
      rw [iso.exactComponentEquiv_componentOfLine sourceLine]
      simpa [sourceLine] using hcomponent
    · have hmap := iso.label_map sourceLine
      have hline : iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
        iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
      rw [hline] at hmap
      simpa [hmap] using hlabel
  · rintro ⟨sourceLine, hcomponent, hlabel⟩
    refine ⟨iso.dataIso.incidenceIso.lineEquiv sourceLine, ?_, ?_⟩
    · rw [← iso.exactComponentEquiv_componentOfLine sourceLine, hcomponent]
    · simpa [iso.label_map sourceLine] using hlabel

/-- Membership in the discarded component carrier commutes with the same
physical target isomorphism. -/
theorem mem_targetDiscardedComponents_map_iff
    (trace₁ : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (trace₂ : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (s_le_N₁ : s ≤ N₁) (s_le_N₂ : s ≤ N₂)
    (iso : PhysicalLabeledMoleculeIso target₁ target₂)
    (component : Definition57ExactComponent target₁) :
    iso.exactComponentEquiv component ∈
        trace₂.targetDiscardedComponents s_le_N₂ ↔
      component ∈ trace₁.targetDiscardedComponents s_le_N₁ := by
  simp only [targetDiscardedComponents, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  rw [trace₁.mem_targetRetainedComponents_map_iff trace₂
    s_le_N₁ s_le_N₂ iso]

/-- Mapping the complete retained-component finset along a physical target
isomorphism gives the retained-component finset of the second trace. -/
theorem targetRetainedComponents_map_eq
    (trace₁ : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (trace₂ : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (s_le_N₁ : s ≤ N₁) (s_le_N₂ : s ≤ N₂)
    (iso : PhysicalLabeledMoleculeIso target₁ target₂) :
    (trace₁.targetRetainedComponents s_le_N₁).map
        iso.exactComponentEquiv.toEmbedding =
      trace₂.targetRetainedComponents s_le_N₂ := by
  ext targetComponent
  constructor
  · intro htarget
    obtain ⟨sourceComponent, hsource, hmap⟩ := Finset.mem_map.mp htarget
    subst targetComponent
    exact (trace₁.mem_targetRetainedComponents_map_iff trace₂
      s_le_N₁ s_le_N₂ iso sourceComponent).mpr hsource
  · intro htarget
    let sourceComponent := iso.exactComponentEquiv.symm targetComponent
    apply Finset.mem_map.mpr
    refine ⟨sourceComponent, ?_, ?_⟩
    · apply (trace₁.mem_targetRetainedComponents_map_iff trace₂
        s_le_N₁ s_le_N₂ iso sourceComponent).mp
      simpa [sourceComponent] using htarget
    · simp [sourceComponent]

/-- Mapping the complete discarded-component finset along a physical target
isomorphism gives the discarded-component finset of the second trace. -/
theorem targetDiscardedComponents_map_eq
    (trace₁ : Definition510CreationTrace base₁ G₁ schedule₁ target₁)
    (trace₂ : Definition510CreationTrace base₂ G₂ schedule₂ target₂)
    (s_le_N₁ : s ≤ N₁) (s_le_N₂ : s ≤ N₂)
    (iso : PhysicalLabeledMoleculeIso target₁ target₂) :
    (trace₁.targetDiscardedComponents s_le_N₁).map
        iso.exactComponentEquiv.toEmbedding =
      trace₂.targetDiscardedComponents s_le_N₂ := by
  ext targetComponent
  constructor
  · intro htarget
    obtain ⟨sourceComponent, hsource, hmap⟩ := Finset.mem_map.mp htarget
    subst targetComponent
    exact (trace₁.mem_targetDiscardedComponents_map_iff trace₂
      s_le_N₁ s_le_N₂ iso sourceComponent).mpr hsource
  · intro htarget
    let sourceComponent := iso.exactComponentEquiv.symm targetComponent
    apply Finset.mem_map.mpr
    refine ⟨sourceComponent, ?_, ?_⟩
    · apply (trace₁.mem_targetDiscardedComponents_map_iff trace₂
        s_le_N₁ s_le_N₂ iso sourceComponent).mp
      simpa [sourceComponent] using htarget
    · simp [sourceComponent]

end Definition510CreationTrace

end

end Boltzmann.HardSphere
