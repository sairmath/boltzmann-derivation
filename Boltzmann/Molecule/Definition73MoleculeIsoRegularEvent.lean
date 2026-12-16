module

public import Boltzmann.Molecule.Definition73IncidenceIsoRegularState
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass
public import Boltzmann.Molecule.Definition75ChronologicalTimeSector

/-!
# Exact whole-domain regular events under molecule isomorphism

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.7 and 3.22,
printed pages 25--27 and 32--33; Definition 7.3 and equations (7.5)--(7.8),
printed pages 64--67. These are explicit bridges for the existing carriers,
not a replacement definition or a termwise inference from total mass.
Actual physical labels, initial-link boundary choices, signed atom clocks,
whole strict D, original minus shifts and the E-star normalization remain.
The associated-integral conclusions are regular-only and integrate all
bottom ends. No unrestricted Delta, physical-prescription or full
Proposition 7.5 closure is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set

noncomputable section

namespace RawIncidenceIso

variable {source target : RawIncidence} {d : ℕ}

/-- Literal endpoint-coordinate renaming, retaining every original empty end. -/
def definition73BottomPhaseMeasurableEquiv (iso : RawIncidenceIso source target) (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d source ≃ᵐ
      Definition73BottomEndPhaseConfiguration d target :=
  MeasurableEquiv.piCongrLeft (fun _ : target.BottomEnd => Boltzmann.PhasePoint d)
    iso.bottomEndEquiv

/-- The exact endpoint renaming preserves ordinary finite-product volume. -/
theorem measurePreserving_definition73BottomPhaseMeasurableEquiv
    (iso : RawIncidenceIso source target) (d : ℕ) :
    MeasurePreserving (iso.definition73BottomPhaseMeasurableEquiv d)
      (volume : Measure (Definition73BottomEndPhaseConfiguration d source))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d target)) :=
  volume_measurePreserving_piCongrLeft
    (fun _ : target.BottomEnd => Boltzmann.PhasePoint d) iso.bottomEndEquiv

/-- The actual complete-state and bottom readers commute, without any
regularity or support assumption. -/
theorem definition73BottomPhaseRestriction_realStateMeasurableEquiv
    (iso : RawIncidenceIso source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source) :
    definition73BottomEndPhaseRestriction (iso.definition73RealStateMeasurableEquiv d state).1 =
      iso.definition73BottomPhaseMeasurableEquiv d (definition73BottomEndPhaseRestriction state.1) := by
  funext edge
  obtain ⟨original, rfl⟩ := iso.bottomEndEquiv.surjective edge
  change (iso.definition73RealStateMeasurableEquiv d state).1 (iso.edgeEquiv original.1) = _
  rw [iso.definition73RealStateMeasurableEquiv_phase]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : target.BottomEnd => Boltzmann.PhasePoint d)
    iso.bottomEndEquiv (definition73BottomEndPhaseRestriction state.1) original).symm

end RawIncidenceIso

namespace MoleculeDataIso

variable {source target : MoleculeData} {d : ℕ}

/-- The WHOLE original strict layer/parent domain transports in both
directions, with actual layer indices and no total chronological sector. -/
theorem definition73RealStateMeasurableEquiv_mem_timeDomain_iff
    (iso : MoleculeDataIso source target) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    (iso.incidenceIso.definition73RealStateMeasurableEquiv d state).2 ∈
        definition73RealAssociatedTimeDomain target.layers tau ↔
      state.2 ∈ definition73RealAssociatedTimeDomain source.layers tau := by
  constructor
  · rintro ⟨layers, parents⟩
    constructor
    · intro atom
      simpa only [iso.atomLayer_map,
        iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        layers (iso.incidenceIso.atomEquiv atom)
    · intro parent child related
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        parents (iso.incidenceIso.atomEquiv parent) (iso.incidenceIso.atomEquiv child)
          (iso.incidenceIso.parent related)
  · rintro ⟨layers, parents⟩
    constructor
    · intro atom
      obtain ⟨original, rfl⟩ := iso.incidenceIso.atomEquiv.surjective atom
      simpa only [iso.atomLayer_map,
        iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using layers original
    · intro parent child related
      obtain ⟨originalParent, rfl⟩ := iso.incidenceIso.atomEquiv.surjective parent
      obtain ⟨originalChild, rfl⟩ := iso.incidenceIso.atomEquiv.surjective child
      simpa only [iso.incidenceIso.definition73RealStateMeasurableEquiv_time] using
        parents originalParent originalChild
          ((iso.incidenceIso.parent_iff originalParent originalChild).mp related)

/-- Actual existential regular extensions correspond bijectively under
exact molecule isomorphism. All original fixed and empty ends remain. -/
theorem definition73RegularTimeExtensionBottomSet_transport_iff
    (iso : MoleculeDataIso source target) (hpath : source.incidence.LinePathWellFormed)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth)
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence) :
    iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d bottom ∈
        definition73RegularTimeExtensionBottomSet targetPresentations epsilon
          (definition73RealAssociatedTimeDomain target.layers tau) ↔
      bottom ∈ definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain source.layers tau) := by
  constructor
  · rintro ⟨state, reader, regular, times⟩
    obtain ⟨original, rfl⟩ := (iso.incidenceIso.definition73RealStateMeasurableEquiv d).surjective state
    refine ⟨original, ?_, ?_, ?_⟩
    · apply (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d).injective
      exact (iso.incidenceIso.definition73BottomPhaseRestriction_realStateMeasurableEquiv original).symm.trans reader
    · exact (iso.incidenceIso.all_mem_definition73RegularContactStateSet_transport_iff hpath
        sourcePresentations targetPresentations epsilon original).mp regular
    · exact (iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau original).mp times
  · rintro ⟨state, reader, regular, times⟩
    refine ⟨iso.incidenceIso.definition73RealStateMeasurableEquiv d state, ?_, ?_, ?_⟩
    · rw [iso.incidenceIso.definition73BottomPhaseRestriction_realStateMeasurableEquiv, reader]
    · exact (iso.incidenceIso.all_mem_definition73RegularContactStateSet_transport_iff hpath
        sourcePresentations targetPresentations epsilon state).mpr regular
    · exact (iso.definition73RealStateMeasurableEquiv_mem_timeDomain_iff tau state).mpr times

/-- The literal ordinary volumes restricted to the genuine extension
events are exactly equal under the derived bottom chart, not merely bounded. -/
theorem definition73RegularBottomEventVolume_map_eq
    (iso : MoleculeDataIso source target) (hpath : source.incidence.LinePathWellFormed)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (tau : PositiveLayerWidth) :
    ((volume : Measure (Definition73BottomEndPhaseConfiguration d source.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
        (definition73RealAssociatedTimeDomain source.layers tau))).map
      (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d) =
    (volume : Measure (Definition73BottomEndPhaseConfiguration d target.incidence)).restrict
      (definition73RegularTimeExtensionBottomSet targetPresentations epsilon
        (definition73RealAssociatedTimeDomain target.layers tau)) := by
  have events : definition73RegularTimeExtensionBottomSet sourcePresentations epsilon
      (definition73RealAssociatedTimeDomain source.layers tau) =
    iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d ⁻¹'
      definition73RegularTimeExtensionBottomSet targetPresentations epsilon
        (definition73RealAssociatedTimeDomain target.layers tau) := by
    ext bottom
    exact (iso.definition73RegularTimeExtensionBottomSet_transport_iff hpath
      sourcePresentations targetPresentations epsilon tau bottom).symm
  rw [events, ← (iso.incidenceIso.definition73BottomPhaseMeasurableEquiv d).restrict_map,
    (iso.incidenceIso.measurePreserving_definition73BottomPhaseMeasurableEquiv d).map_eq]

end MoleculeDataIso

end

end Boltzmann.Molecule
