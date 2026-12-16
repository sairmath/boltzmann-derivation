module

public import Boltzmann.Molecule.Definition75HeadBoundaryInvariance
public import Boltzmann.Molecule.Definition73InputSignIsolation

/-!
# Proposition 7.5: the exact target bottom boundary after the head

Locked source: arXiv:2408.07818v3, Proposition 7.5 proof part 3,
printed pages 65--67, especially the outgoing boundary in (7.14).

The target bottom phases depend only on the original bottom phases and the
two original head upper phases. The certified bottom-end equivalence sends
the two original lower ends to the replacement ends; those replacements
read the upper phases, while every other bottom phase is unchanged. Empty
replacement ends remain literal bottom coordinates and are not discarded.

The original removed atom may be C or O. Only the structural deletion uses
the explicitly retagged O source; the original phase and bottom carriers
are retained exactly. No removed-atom kernel equality is asserted. These
are deterministic measurable coordinate identities, not a head-transition
factorization, time-window identity, or physical-indicator recursion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- The certified bottom-end equivalence on the original source carrier.
Kind-only retagging does not change this carrier or its predicate. -/
def originalBottomEndEquiv :
    source.incidence.BottomEnd ≃ input.deletionTarget.incidence.BottomEnd :=
  input.deletion.bottomEndEquiv

/-- The equivalence uses the actual deletion edge map at every bottom end. -/
@[simp] theorem originalBottomEndEquiv_edge
    (edge : source.incidence.BottomEnd) :
    (input.originalBottomEndEquiv edge).1 = input.deletion.edgeMap edge.1 :=
  input.deletion.bottomEndEquiv_edge edge

/-- The exact reduced bottom datum, with the two spliced bottom coordinates
replaced by the original head's ordered upper phases. -/
def headTargetBottomBoundary {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (upper : PhasePoint d × PhasePoint d) :
    Definition73BottomEndPhaseConfiguration d input.deletionTarget.incidence :=
  fun targetEnd ↦
    let sourceEnd := input.originalBottomEndEquiv.symm targetEnd
    if sourceEnd.1 = input.deletion.site.first.lower then upper.1
    else if sourceEnd.1 = input.deletion.site.second.lower then upper.2
    else bottom sourceEnd

/-- Exact coordinate formula along the original-source bottom equivalence. -/
theorem headTargetBottomBoundary_apply_originalBottomEndEquiv {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (upper : PhasePoint d × PhasePoint d)
    (edge : source.incidence.BottomEnd) :
    input.headTargetBottomBoundary bottom upper (input.originalBottomEndEquiv edge) =
      if edge.1 = input.deletion.site.first.lower then upper.1
      else if edge.1 = input.deletion.site.second.lower then upper.2
      else bottom edge := by
  simp only [headTargetBottomBoundary, Equiv.symm_apply_apply]

/-- The first actual replacement bottom end reads the first upper phase.
The statement also covers an empty replacement end. -/
theorem headTargetBottomBoundary_firstReplacement {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (upper : PhasePoint d × PhasePoint d) :
    input.headTargetBottomBoundary bottom upper
        ⟨input.deletion.firstReplacement,
          input.toRetaggedSmallestOAtomRemovalInput.firstReplacement_isBottomEnd⟩ =
      upper.1 := by
  let firstEnd : source.incidence.BottomEnd :=
    input.toRetaggedSmallestOAtomRemovalInput.firstSourceBottomEnd
  have hfirst : firstEnd.1 = input.deletion.site.first.lower := by
    exact congrArg (fun site ↦ site.first.lower) input.deletionResult_site.symm
  have hend : input.originalBottomEndEquiv firstEnd =
      ⟨input.deletion.firstReplacement,
        input.toRetaggedSmallestOAtomRemovalInput.firstReplacement_isBottomEnd⟩ := by
    apply Subtype.ext
    exact input.toRetaggedSmallestOAtomRemovalInput.bottomEndEquiv_firstSourceBottomEnd
  rw [← hend, input.headTargetBottomBoundary_apply_originalBottomEndEquiv]
  exact ite_eq_left hfirst

/-- The second actual replacement bottom end reads the second upper phase,
including the case where the spliced end is empty. -/
theorem headTargetBottomBoundary_secondReplacement {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (upper : PhasePoint d × PhasePoint d) :
    input.headTargetBottomBoundary bottom upper
        ⟨input.deletion.secondReplacement,
          input.toRetaggedSmallestOAtomRemovalInput.secondReplacement_isBottomEnd⟩ =
      upper.2 := by
  let secondEnd : source.incidence.BottomEnd :=
    input.toRetaggedSmallestOAtomRemovalInput.secondSourceBottomEnd
  have hsecond : secondEnd.1 = input.deletion.site.second.lower := by
    exact congrArg (fun site ↦ site.second.lower) input.deletionResult_site.symm
  have hend : input.originalBottomEndEquiv secondEnd =
      ⟨input.deletion.secondReplacement,
        input.toRetaggedSmallestOAtomRemovalInput.secondReplacement_isBottomEnd⟩ := by
    apply Subtype.ext
    exact input.toRetaggedSmallestOAtomRemovalInput.bottomEndEquiv_secondSourceBottomEnd
  rw [← hend, input.headTargetBottomBoundary_apply_originalBottomEndEquiv]
  have hfirst : secondEnd.1 ≠ input.deletion.site.first.lower := by
    intro heq
    exact input.deletion.site.first_lower_ne_second_lower (heq.symm.trans hsecond)
  rw [ite_eq_right hfirst, ite_eq_left hsecond]

/-- Every other original bottom phase is unchanged under the actual map.
No nonempty-end premise excludes original empty bottom coordinates. -/
theorem headTargetBottomBoundary_unchanged {d : ℕ}
    (bottom : Definition73BottomEndPhaseConfiguration d source.incidence)
    (upper : PhasePoint d × PhasePoint d)
    (edge : source.incidence.BottomEnd)
    (hfirst : edge.1 ≠ input.deletion.site.first.lower)
    (hsecond : edge.1 ≠ input.deletion.site.second.lower) :
    input.headTargetBottomBoundary bottom upper (input.originalBottomEndEquiv edge) =
      bottom edge := by
  rw [input.headTargetBottomBoundary_apply_originalBottomEndEquiv]
  simp only [hfirst, hsecond, ite_false]

/-- Joint measurability in the original boundary and the two upper phases. -/
theorem measurable_headTargetBottomBoundary (d : ℕ) :
    Measurable (fun pair :
      Definition73BottomEndPhaseConfiguration d source.incidence ×
        (PhasePoint d × PhasePoint d) ↦
      input.headTargetBottomBoundary pair.1 pair.2) := by
  apply Measurable.of_eval
  intro targetEnd
  by_cases hfirst : (input.originalBottomEndEquiv.symm targetEnd).1 =
      input.deletion.site.first.lower
  · simp only [headTargetBottomBoundary, ite_eq_left hfirst]
    fun_prop
  · by_cases hsecond : (input.originalBottomEndEquiv.symm targetEnd).1 =
        input.deletion.site.second.lower
    · simp only [headTargetBottomBoundary, ite_eq_right hfirst, ite_eq_left hsecond]
      fun_prop
    · simp only [headTargetBottomBoundary, ite_eq_right hfirst, ite_eq_right hsecond]
      fun_prop

/-- Restricting the actual upper-representative transport to target bottom
ends gives exactly the constructed boundary, for every original phase tuple. -/
theorem bottomEndPhaseRestriction_upperRepresentativePhaseTransport {d : ℕ}
    (phases : Definition73AllEdgePhaseConfiguration d source.incidence) :
    definition73BottomEndPhaseRestriction
        (input.deletion.upperRepresentativePhaseTransport phases) =
      input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction phases)
        (phases input.firstUpperIntegrationEdge.1,
          phases input.secondUpperIntegrationEdge.1) := by
  funext targetEnd
  obtain ⟨edge, rfl⟩ := input.originalBottomEndEquiv.surjective targetEnd
  rw [input.headTargetBottomBoundary_apply_originalBottomEndEquiv]
  change input.deletion.upperRepresentativePhaseTransport phases
      (input.originalBottomEndEquiv edge).1 = _
  rw [input.originalBottomEndEquiv_edge]
  by_cases hfirst : edge.1 = input.deletion.site.first.lower
  · rw [ite_eq_left hfirst, hfirst, input.deletion.edgeMap_first_lower,
      input.deletion.upperRepresentativePhaseTransport_firstReplacement,
      input.firstUpperIntegrationEdge_val]
  · rw [ite_eq_right hfirst]
    by_cases hsecond : edge.1 = input.deletion.site.second.lower
    · rw [ite_eq_left hsecond, hsecond, input.deletion.edgeMap_second_lower,
        input.deletion.upperRepresentativePhaseTransport_secondReplacement,
        input.secondUpperIntegrationEdge_val]
    · rw [ite_eq_right hsecond]
      exact input.deletion.upperRepresentativePhaseTransport_apply_edgeMap phases
        ⟨edge.1, hfirst, hsecond⟩

/-- The target state used by the actual retained kernels has a bottom datum
depending only on the original bottom phases and actual head upper phases.
No arbitrary target time or nonbottom initial coordinate remains in it. -/
theorem bottomEndPhaseRestriction_retainedAssociatedVariablesTransport {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence) :
    definition73BottomEndPhaseRestriction
        (input.retainedAssociatedVariablesTransport state).1 =
      input.headTargetBottomBoundary (definition73BottomEndPhaseRestriction state.1)
        (input.headBoundary state).2 :=
  input.bottomEndPhaseRestriction_upperRepresentativePhaseTransport state.1

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
