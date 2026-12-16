module

public import Boltzmann.Molecule.ActualDeletedFreePresentation
public import Boltzmann.Molecule.ActualDeletedFreeBottom
public import Boltzmann.Molecule.Definition73RegularExtensionMeasurability

/-!
# Actual free-output regular extensions across deletion

The actual old-plus-empty state chart transports all atom equations and
the actual bottom sum simultaneously. Its inverse recovers the SAME extra
empty phases from the bottom data, yielding both directions of constrained
regular-extension existence for arbitrary complete-state events.
No source law, normalization, linked isomorphism or singleton-empty premise
is supplied. This is the concrete existence input for the raw zero/Dirac law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDeletedRegularExtensions

open Classical MeasureTheory Set
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedCutAtomPortEquiv ActualDeletedFreeEdgeEquiv
open ActualDeletedFreeState ActualDeletedFreeBottom ActualDeletedFreePresentation

noncomputable section

/-- Every actual retained atom is covered, including arbitrary mixtures
of O and C; the genuine atom bijection supplies both quantifier directions. -/
theorem all_regularContact_deletedFreeState_iff {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (pA : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Definition73AtomBranchPresentationFamily)
    (pB : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d) :
    (∀ atom, deletedFreeStateEquiv deletion selection outside d (state, extra) ∈
      (pB atom).definition73RegularContactStateSet epsilon) ↔
    (∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) := by
  constructor
  · intro regular atom
    exact (mem_regularContact_deletedFreeState_iff deletion selection outside
      (pA atom) (pB (freeCutAtomEquiv deletion selection outside atom))
      epsilon state extra).mp (regular (freeCutAtomEquiv deletion selection outside atom))
  · intro regular atom
    obtain ⟨original, rfl⟩ := (freeCutAtomEquiv deletion selection outside).surjective atom
    exact (mem_regularContact_deletedFreeState_iff deletion selection outside
      (pA original) (pB (freeCutAtomEquiv deletion selection outside original))
      epsilon state extra).mpr (regular original)

/-- The actual bottom sum, as a measurable phase-coordinate equivalence.
Both literal replacement-empty possibilities and every old bottom remain. -/
def deletedFreeBottomPhaseEquiv {source target : MoleculeData}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection) (d : ℕ) :
    (Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence ×
      ({edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)) ≃ᵐ
    Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ => PhasePoint d)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => PhasePoint d)
      (deletedFreeBottomEquiv deletion selection outside))

private theorem bottom_phase_apply {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)
    (edge : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.BottomEnd ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd}) :
    deletedFreeBottomPhaseEquiv deletion selection outside d (bottom, extra)
      (deletedFreeBottomEquiv deletion selection outside edge) = Sum.elim bottom extra edge :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => PhasePoint d)
    (deletedFreeBottomEquiv deletion selection outside)
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => PhasePoint d)).symm (bottom, extra)) edge

/-- The complete state chart and the true bottom chart commute pointwise;
neither regularity nor a source support hypothesis is used. -/
theorem deletedFreeStateEquiv_bottom {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d) :
    definition73BottomEndPhaseRestriction
        (deletedFreeStateEquiv deletion selection outside d (state, extra)).1 =
      deletedFreeBottomPhaseEquiv deletion selection outside d
        (definition73BottomEndPhaseRestriction state.1, extra) := by
  funext edge
  obtain ⟨original, rfl⟩ := (deletedFreeBottomEquiv deletion selection outside).surjective edge
  rw [bottom_phase_apply]
  cases original with
  | inl old =>
      change (deletedFreeStateEquiv deletion selection outside d (state, extra)).1
        (deletedFreeCutEdgeEquiv deletion selection outside (Sum.inl old.val)) = state.1 old.val
      exact deletedFreeStateEquiv_phase_old deletion selection outside state extra old.val
  | inr added =>
      change (deletedFreeStateEquiv deletion selection outside d (state, extra)).1
        (deletedFreeCutEdgeEquiv deletion selection outside (Sum.inr added)) = extra added
      exact deletedFreeStateEquiv_phase_extra deletion selection outside state extra added

/-- Exact constrained regular-extension correspondence. The inverse actual
state chart and bottom injectivity recover the specified extra phases rather
than assuming them. The complete event can retain every original clock/link
dependency; no event descent or source identity is required. -/
theorem regularExtensionBottomSet_deletedFreeState_iff {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (pA : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Definition73AtomBranchPresentationFamily)
    (pB : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d)
    (states : Set (Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData target deletion.targetWellFormed
        (targetSelection deletion selection) true).incidence)) :
    deletedFreeBottomPhaseEquiv deletion selection outside d (bottom, extra) ∈
      definition73RegularExtensionBottomSet pB epsilon states ↔
    bottom ∈ definition73RegularExtensionBottomSet pA epsilon
      {state | deletedFreeStateEquiv deletion selection outside d (state, extra) ∈ states} := by
  constructor
  · rintro ⟨state, reader, regular, member⟩
    obtain ⟨⟨original, other⟩, rfl⟩ :=
      (deletedFreeStateEquiv deletion selection outside d).surjective state
    have pairEqual : (definition73BottomEndPhaseRestriction original.1, other) =
        (bottom, extra) :=
      (deletedFreeBottomPhaseEquiv deletion selection outside d).injective
        ((deletedFreeStateEquiv_bottom deletion selection outside original other).symm.trans reader)
    have extraEqual : other = extra := congrArg Prod.snd pairEqual
    subst other
    exact ⟨original, congrArg Prod.fst pairEqual,
      (all_regularContact_deletedFreeState_iff deletion selection outside pA pB
        epsilon original extra).mp regular, member⟩
  · rintro ⟨state, reader, regular, member⟩
    refine ⟨deletedFreeStateEquiv deletion selection outside d (state, extra), ?_,
      (all_regularContact_deletedFreeState_iff deletion selection outside pA pB
        epsilon state extra).mpr regular, member⟩
    rw [deletedFreeStateEquiv_bottom, reader]

/-- The actual existence input for the raw zero/Dirac dichotomy, with the
same prescribed old bottom and all prescribed replacement-empty phases. -/
theorem exists_regularExtension_deletedFreeState_iff {source target : MoleculeData} {d : ℕ}
    (deletion : ODeletion source target) (selection : Finset source.incidence.Atom)
    (outside : deletion.site.atom ∉ selection)
    (pA : (generalCutOutputData source deletion.sourceWellFormed selection true).incidence.Definition73AtomBranchPresentationFamily)
    (pB : (generalCutOutputData target deletion.targetWellFormed
      (targetSelection deletion selection) true).incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d
      (generalCutOutputData source deletion.sourceWellFormed selection true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d) :
    (∃ state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData target deletion.targetWellFormed
          (targetSelection deletion selection) true).incidence,
      definition73BottomEndPhaseRestriction state.1 =
          deletedFreeBottomPhaseEquiv deletion selection outside d (bottom, extra) ∧
        ∀ atom, state ∈ (pB atom).definition73RegularContactStateSet epsilon) ↔
    (∃ state : Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData source deletion.sourceWellFormed selection true).incidence,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (pA atom).definition73RegularContactStateSet epsilon) := by
  simpa only [definition73RegularExtensionBottomSet, mem_ofPred_eq, mem_univ,
    and_true] using regularExtensionBottomSet_deletedFreeState_iff deletion selection outside
      pA pB epsilon bottom extra Set.univ

end

end Boltzmann.Molecule.ActualDeletedRegularExtensions
