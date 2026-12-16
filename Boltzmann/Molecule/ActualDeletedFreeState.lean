module

public import Boltzmann.Molecule.ActualDeletedFreeEdgeEquiv
public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume

/-!
# Complete actual free-output states after deleting an unselected O

The real atom bijection transports every retained signed clock. The proved
edge bijection transports all old phases and both possible new empty phases.
Their measurable product chart preserves the literal port/edge decoders,
not just dimensions. It is the state map for the two-direction regular
extension proof and raw zero/Dirac comparison; it asserts no source equality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedFreeState

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeEdgeEquiv

noncomputable section

private theorem free_atom_retained {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (atom : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom) :
    (generalCutOutputAtomEquiv source deletion.sourceWellFormed selection true atom).val ≠
      deletion.site.atom := by
  intro same
  have selected := of_decide_eq_true
    (generalCutOutputAtomEquiv source deletion.sourceWellFormed selection true atom).property
  exact outside (same ▸ selected)

/-- Every free-output atom survives the actual original deletion, with no
supplied retention or owner matching premise. -/
def freeCutAtomEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) :
    (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom ≃
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence.Atom where
  toFun atom := cutRetainedAtomEquiv deletion selection true
    ⟨atom, free_atom_retained deletion selection outside atom⟩
  invFun atom := ((cutRetainedAtomEquiv deletion selection true).symm atom).val
  left_inv atom := congrArg Subtype.val
    ((cutRetainedAtomEquiv deletion selection true).symm_apply_apply
      ⟨atom, free_atom_retained deletion selection outside atom⟩)
  right_inv atom := (cutRetainedAtomEquiv deletion selection true).apply_symm_apply atom

/-- The actual inverse original-atom decoder, for dependent presentation
transport through the same deletion/cut square. -/
theorem freeCutAtomEquiv_original {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (atom : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom) :
    (deletion.atomEquiv.symm
      (generalCutOutputAtomEquiv target deletion.targetWellFormed
        (targetSelection deletion selection) true
        (freeCutAtomEquiv deletion selection outside atom)).val).val =
      (generalCutOutputAtomEquiv source deletion.sourceWellFormed selection true atom).val := by
  have decoded := cutRetainedAtomEquiv_decode deletion selection true
    ⟨atom, free_atom_retained deletion selection outside atom⟩
  change (generalCutOutputAtomEquiv target deletion.targetWellFormed
    (targetSelection deletion selection) true
      (freeCutAtomEquiv deletion selection outside atom)).val = _ at decoded
  rw [decoded, Equiv.symm_apply_apply]

/-- Literal independent old/new phases, reindexed by the actual C2167 edge
map. New empty edges are coordinates, not discarded zero-dimensional fibers. -/
def deletedFreePhaseEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) (d : ℕ) :
    (Definition73AllEdgePhaseConfiguration d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence ×
      ({edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)) ≃ᵐ
    Definition73AllEdgePhaseConfiguration d
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ => PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
      (deletedFreeCutEdgeEquiv deletion selection outside))

/-- The complete real-clock state chart, retaining the SAME old edge tuple
and literal new empty phases. No regularity or kernel equality is assumed. -/
def deletedFreeStateEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) (d : ℕ) :
    (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence ×
      ({edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)) ≃ᵐ
    Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm).trans
      (MeasurableEquiv.prodAssoc.symm.trans
        (MeasurableEquiv.prodCongr (deletedFreePhaseEquiv deletion selection outside d)
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
            (freeCutAtomEquiv deletion selection outside)))))

/-- Actual old-edge coordinate readback, without any contact support premise. -/
theorem deletedFreeStateEquiv_phase_old {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)
    (edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Edge) :
    (deletedFreeStateEquiv deletion selection outside d (state, extra)).1
        (deletedFreeCutEdgeEquiv deletion selection outside (Sum.inl edge)) = state.1 edge := by
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => PhasePoint d)
    (deletedFreeCutEdgeEquiv deletion selection outside)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => PhasePoint d)).symm (state.1, extra))
    (Sum.inl edge)

/-- Actual new empty phase readback for either literal replacement. -/
theorem deletedFreeStateEquiv_phase_extra {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)
    (edge : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd}) :
    (deletedFreeStateEquiv deletion selection outside d (state, extra)).1
        (deletedFreeCutEdgeEquiv deletion selection outside (Sum.inr edge)) = extra edge := by
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => PhasePoint d)
    (deletedFreeCutEdgeEquiv deletion selection outside)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => PhasePoint d)).symm (state.1, extra))
    (Sum.inr edge)

/-- Every original selected atom keeps its exact signed clock. -/
theorem deletedFreeStateEquiv_time {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)
    (atom : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Atom) :
    (deletedFreeStateEquiv deletion selection outside d (state, extra)).2
        (freeCutAtomEquiv deletion selection outside atom) = state.2 atom := by
  exact MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => ℝ)
    (freeCutAtomEquiv deletion selection outside) state.2 atom

end

end Boltzmann.Molecule.ActualDeletedFreeState
