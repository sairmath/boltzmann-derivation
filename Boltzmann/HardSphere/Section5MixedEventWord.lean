module

public import Boltzmann.HardSphere.Section5ActualMixedChronology
public import Boltzmann.HardSphere.Section5ChronologicalMixedWord
public import Mathlib.Data.Fintype.Sort

/-!
# Literal physical word of the original merged C/O event catalog

The catalog consists of the original scheduled C atoms and the original
selected possible overlaps. Sorting its injective actual times constructs
the physical pair list with exact event readers. Repeated particle pairs
remain distinct events. The full mixed-word incidence and actual complete
O deletion are supplied by the existing word construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ChronologicalMixedWord
open Classical Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (G : Finset (Definition510PossibleOverlap base))

/-- Exact ordered physical pair for each original C or selected O event. -/
def originalEventPair
    (schedule : base.1.data.incidence.Definition73AtomLinearization) :
    (Fin base.1.data.incidence.atomCount ⊕ G) →
      {pair : Fin base.1.data.incidence.lineCount × Fin base.1.data.incidence.lineCount // pair.1 ≠ pair.2}
  | .inl atom => by
      let presentation := base.1.wellFormed.definition73AtomBranchPresentationFamily (schedule.atomAt atom)
      let pair : base.1.data.incidence.BottomPortPair (schedule.atomAt atom) :=
        ⟨presentation.bottomFirst, presentation.bottomSecond,
          presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
      exact ⟨(Identity.equivFin (base.1.data.incidence.lineOfEdge (base.1.data.incidence.portEdge presentation.bottomFirst)),
        Identity.equivFin (base.1.data.incidence.lineOfEdge (base.1.data.incidence.portEdge presentation.bottomSecond))),
        Identity.equivFin.injective.ne (pair.lineOfPortEdge_ne base.1.wellFormed.linePathWellFormed)⟩
  | .inr overlap =>
      ⟨(Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.firstEdge),
        Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.1.secondEdge)),
        Identity.equivFin.injective.ne overlap.1.firstLine_ne_secondLine⟩

variable (times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0)
  (injective : Function.Injective times)

/-- Increasing enumeration of the SAME original finite C/O event carrier. -/
def originalEventEnumeration :
    Fin (Fintype.card (Fin base.1.data.incidence.atomCount ⊕ G)) ≃
      (Fin base.1.data.incidence.atomCount ⊕ G) :=
  Classical.choose (Section5ActualAE.Topological.exists_increasingContactEnumeration times injective)

theorem originalEventEnumeration_strictMono :
    StrictMono (times ∘ originalEventEnumeration base G times injective) :=
  Classical.choose_spec (Section5ActualAE.Topological.exists_increasingContactEnumeration times injective)

variable (schedule : base.1.data.incidence.Definition73AtomLinearization)

/-- Chronological physical pair list retaining all original C/O events. -/
def originalEventWord :
    List {pair : Fin base.1.data.incidence.lineCount × Fin base.1.data.incidence.lineCount // pair.1 ≠ pair.2} :=
  List.ofFn (fun index => originalEventPair base G schedule
    (originalEventEnumeration base G times injective index))

/-- Every word position decodes bijectively to its SAME original event. -/
def originalWordEventEquiv : Fin (originalEventWord base G times injective schedule).length ≃
    (Fin base.1.data.incidence.atomCount ⊕ G) :=
  (finCongr (by simp only [originalEventWord, List.length_ofFn])).trans
    (originalEventEnumeration base G times injective)

/-- The physical pair at a position is that of its exact original event. -/
theorem originalEventWord_get (index : Fin (originalEventWord base G times injective schedule).length) :
    (originalEventWord base G times injective schedule).get index =
      originalEventPair base G schedule (originalWordEventEquiv base G times injective schedule index) := by
  unfold originalEventWord
  rw [List.get_ofFn]
  rfl

/-- Sorting keeps the original clocks, strictly increasing in word order. -/
theorem originalWordEventEquiv_time_strictMono :
    StrictMono (times ∘ originalWordEventEquiv base G times injective schedule) := by
  intro first second before
  apply originalEventEnumeration_strictMono base G times injective
  exact before

/-- Original C indices occur in their original order inside the mixed word. -/
theorem originalWordEventEquiv_C_strictMono
    (cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom))) :
    StrictMono (fun atom : Fin base.1.data.incidence.atomCount =>
      (originalWordEventEquiv base G times injective schedule).symm (Sum.inl atom)) := by
  intro first second before
  apply (originalWordEventEquiv_time_strictMono base G times injective schedule).lt_iff_lt.mp
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using cOrdered before

/-- The mark belongs to the original decoded event, with no inferred kind. -/
def originalWordKinds : Fin (originalEventWord base G times injective schedule).length → AtomKind :=
  fun index => Sum.elim (fun _ => .C) (fun _ => .O)
    (originalWordEventEquiv base G times injective schedule index)

end
end Boltzmann.HardSphere.Section5ChronologicalMixedWord
