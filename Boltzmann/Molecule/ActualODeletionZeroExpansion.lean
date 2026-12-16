module

public import Boltzmann.Molecule.Definition73ODeletionRegularJointDomination

/-!
# Literal inverse expansion of one actual O deletion with a reference clock

Definition 8.12(1), printed pp.71--72, identifies both original serial edges
with their actual replacement. Here every original phase is restored by
that certified edge map; the deleted clock is assigned the reference value
zero and every retained clock is unchanged. This is the complete reader
needed to compare a reduced-prefix law with the actual deleted molecule.

Zero is only the reduced source's reference clock, not a physical contact
time. No regularity, source law, time ordering, fullness or normalization is
inferred. The genuine deleted radial/flux law must subsequently be restored
by the existing clock-block theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualODeletionZeroExpansion

open Classical MeasureTheory

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The actual replacement phase on every original edge, with the literal
retained clocks and a zero reference at the one removed atom. -/
def zeroExpansion (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    Definition73AllEdgeRealAssociatedVariables d source.incidence :=
  (fun edge => state.1 (deletion.edgeMap edge),
    fun atom => if h : atom = deletion.site.atom then 0
      else state.2 (deletion.atomEquiv ⟨atom, h⟩))

theorem measurable_zeroExpansion (deletion : ODeletion source target) :
    Measurable (zeroExpansion (d := d) deletion) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun edge =>
      (measurable_pi_apply (deletion.edgeMap edge)).comp measurable_fst
  · apply Measurable.of_eval
    intro atom
    by_cases h : atom = deletion.site.atom
    · simpa only [dite_eq_left h] using
        (measurable_const : Measurable (fun _ :
          Definition73AllEdgeRealAssociatedVariables d target.incidence => (0 : ℝ)))
    · simp only [dite_eq_right h]
      fun_prop

/-- Erasing the literal expansion recovers the complete actual target,
including every fixed/empty edge and every retained signed clock. -/
theorem stateTransport_zeroExpansion (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence) :
    deletion.definition73RealAssociatedStateTransport (zeroExpansion deletion state) = state := by
  apply Prod.ext
  · funext edge
    obtain ⟨representative, rfl⟩ := deletion.upperRepresentativeEdgeEquiv.surjective edge
    change deletion.upperRepresentativePhaseTransport
      (fun edge => state.1 (deletion.edgeMap edge))
        (deletion.edgeMap representative.val) = _
    rw [deletion.upperRepresentativePhaseTransport_apply_edgeMap]
    rfl
  · funext atom
    have retained := (deletion.atomEquiv.symm atom).property
    change (if h : (deletion.atomEquiv.symm atom).val = deletion.site.atom then 0
      else state.2 (deletion.atomEquiv ⟨(deletion.atomEquiv.symm atom).val, h⟩)) = state.2 atom
    rw [dite_eq_right retained]
    change state.2 (deletion.atomEquiv (deletion.atomEquiv.symm atom)) = state.2 atom
    rw [Equiv.apply_symm_apply]

/-- Conversely the expansion restores every source coordinate on the exact
reference-clock copy locus. Only the deleted atom's two copies are needed;
no equations at other O atoms or any radial contact are assumed. -/
theorem zeroExpansion_stateTransport_of_copies (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (firstCopy : state.1 deletion.site.first.lower = state.1 deletion.site.first.upper)
    (secondCopy : state.1 deletion.site.second.lower = state.1 deletion.site.second.upper)
    (zeroClock : state.2 deletion.site.atom = 0) :
    zeroExpansion deletion (deletion.definition73RealAssociatedStateTransport state) = state := by
  apply Prod.ext
  · funext edge
    change deletion.upperRepresentativePhaseTransport state.1 (deletion.edgeMap edge) = state.1 edge
    by_cases first : edge = deletion.site.first.lower
    · subst edge
      rw [deletion.edgeMap_first_lower,
        deletion.upperRepresentativePhaseTransport_firstReplacement]
      exact firstCopy.symm
    · by_cases second : edge = deletion.site.second.lower
      · subst edge
        rw [deletion.edgeMap_second_lower,
          deletion.upperRepresentativePhaseTransport_secondReplacement]
        exact secondCopy.symm
      · exact deletion.upperRepresentativePhaseTransport_apply_edgeMap state.1
          ⟨edge, first, second⟩
  · funext atom
    change (if h : atom = deletion.site.atom then 0
      else deletion.definition73RealAtomTimesTransport state.2
        (deletion.atomEquiv ⟨atom, h⟩)) = state.2 atom
    by_cases h : atom = deletion.site.atom
    · rw [dite_eq_left h, h, zeroClock]
    · rw [dite_eq_right h, deletion.definition73RealAtomTimesTransport_atomEquiv]

/-- The bottom value in the inverse expansion is the corresponding actual
target bottom value, also for isolated empty lines. -/
theorem zeroExpansion_bottom (deletion : ODeletion source target)
    (state : Definition73AllEdgeRealAssociatedVariables d target.incidence)
    (edge : source.incidence.BottomEnd) :
    (zeroExpansion deletion state).1 edge.val = state.1 (deletion.bottomEndEquiv edge).val := by
  change state.1 (deletion.edgeMap edge.val) = _
  rw [deletion.bottomEndEquiv_edge]

end

end Boltzmann.Molecule.ActualODeletionZeroExpansion
