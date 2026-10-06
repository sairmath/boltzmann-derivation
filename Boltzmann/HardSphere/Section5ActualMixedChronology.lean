module

public import Boltzmann.HardSphere.Section5ActualOverlapSchedule
public import Boltzmann.HardSphere.Section5MixedContactTimeSeparation

/-!
# Complete actual C/O chronology on the original selected overlap set

Actual component BODY witnesses and positive selected interactions produce
one actual ambient C history, genuine O events and injective combined C/O
clocks. The original overlap schedule is ordered by those same times. All
conclusions are on one input conull set before every witness and selection.
This supplies the event data for the literal mixed word; it does not yet
assert realization by a mixed molecule or its original creation trace.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The complete original C/O event catalog is derived from actual support.
Every selected original edge pair is realized as a genuine ambient overlap,
and the combined clocks have no C/C, C/O or O/O ties. Original C clocks,
original overlap identities and all closed component readers are retained. -/
theorem ae_exists_actualMixedChronology
    {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base)),
        (∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) →
        ∃ (gamma : RawTrajectory d base.1.data.incidence.lineCount)
          (reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau.1)
          (times : Definition510PossibleOverlap base → ℝ≥0)
          (schedule : Definition510OverlapSchedule base G),
          AdmissibleTrajectory epsilon gamma ∧
          reduction.lineParticleEquiv = Identity.equivFin ∧
          reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain base.1.data.layers tau ∧
          (∀ query ≤ tau.1, HasNoGrazingContact epsilon (gamma query) ∧ HasUniqueContactPair epsilon (gamma query)) ∧
          (∀ index, (definition55Canonical_componentRestriction base index).pullbackAllEdgeRealAssociatedState
            (reduction.absoluteClockEdgePhase, reduction.absoluteClockAtomTimes) =
              ((witnesses index).reduction.absoluteClockEdgePhase,
                (witnesses index).reduction.absoluteClockAtomTimes)) ∧
          (∀ (edge : base.1.data.incidence.Edge) query, query ≤ tau.1 →
            gamma query (Identity.equivFin (base.1.data.incidence.lineOfEdge edge)) =
              moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge) initial
                query (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge
                  (componentEdge base edge)))) ∧
          (∀ overlap ∈ G,
            EdgePrecollisionAt (canonicalOverlapContext base witnesses overlap)
              (componentEdge base overlap.firstEdge) (componentEdge base overlap.secondEdge) (times overlap) ∧
            times overlap ∈ Set.Ioo 0 tau.1 ∧
            ∃ normal : Velocity d,
              OverlapAtPair epsilon gamma (times overlap)
                (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.firstEdge))
                (Identity.equivFin (base.1.data.incidence.lineOfEdge overlap.secondEdge)) normal) ∧
          schedule.orderedOverlaps.Pairwise (fun first second => times first < times second) ∧
          Function.Injective (Sum.elim reduction.events.eventTime (fun overlap : G => times overlap.1)) := by
  let family := definition55CanonicalIndexedComponentFamily base
  let restrictions := definition55Canonical_componentRestriction base
  have labels (index : Definition55ComponentLabel (definition55AmbientComponentCount base))
      (line : (family.component index).data.incidence.Line) :
      (family.component index).particleLabel line =
        base.1.particleLabel ((restrictions index).lineEquiv.symm line).1 := by
    simpa only [restrictions, family, Equiv.apply_symm_apply] using
      definition55Canonical_componentLineLabel base index ((restrictions index).lineEquiv.symm line)
  filter_upwards [ae_componentWitnesses_contactRegularAmbientHistory_with_coordinates hd positive Lambda Gamma tau
      family restrictions labels,
    ae_exists_actualOverlapSchedule base hd positive Lambda Gamma tau,
    ae_possibleOverlap_contact_time_injective base hd positive Lambda Gamma tau]
    with initial assembled scheduled noTies
  intro witnesses G interactions
  obtain ⟨gamma, reduction, admissible, named, domain, regular, coordinates, reads⟩ := assembled witnesses
  obtain ⟨times, schedule, contacts, ordered, _independent⟩ := scheduled witnesses G interactions
  have edgeRead (edge : base.1.data.incidence.Edge) (query : ℝ≥0) (bounded : query ≤ tau.1) :
      gamma query (Identity.equivFin (base.1.data.incidence.lineOfEdge edge)) =
        moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge) initial
          query (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge
            (componentEdge base edge))) := by
    let index := definition510Equation527ComponentIndexOfEdge family edge
    let line := (componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge)
    have lineRead : ((restrictions index).lineEquiv.symm line).1 =
        base.1.data.incidence.lineOfEdge edge :=
      base.1.lineLabelEquiv.injective (Subtype.ext
        ((labels index line).symm.trans (componentEdge_particleLabel base edge)))
    have result := reads index query bounded line
    rw [lineRead] at result
    exact result
  have native (overlap : Definition510PossibleOverlap base) (member : overlap ∈ G) :=
    possibleOverlap_nativeContact base edgeRead (contacts overlap member).1
  refine ⟨gamma, reduction, times, schedule, admissible, named, domain, regular, coordinates, edgeRead, ?_, ordered, ?_⟩
  · intro overlap member
    exact ⟨(contacts overlap member).1, (contacts overlap member).2,
      possibleOverlap_nativeContact_isOverlap base reduction named overlap (native overlap member)
        (regular (times overlap) (contacts overlap member).2.2.le).2
        (contacts overlap member).2.2.le⟩
  · intro first second sameTime
    cases first with
    | inl first =>
        cases second with
        | inl second =>
            exact congrArg Sum.inl (reduction.eventTime_injective_of_isCMolecule base.1.isCMolecule sameTime)
        | inr second =>
            exact False.elim ((possibleOverlap_nativeContact_time_ne_CAtom base reduction named
              second.1 (native second.1 second.2)
              (regular (times second.1) (contacts second.1 second.2).2.2.le).2 first) sameTime.symm)
    | inr first =>
        cases second with
        | inl second =>
            exact False.elim ((possibleOverlap_nativeContact_time_ne_CAtom base reduction named
              first.1 (native first.1 first.2)
              (regular (times first.1) (contacts first.1 first.2).2.2.le).2 second) sameTime)
        | inr second =>
            apply congrArg Sum.inr
            apply Subtype.ext
            exact noTies witnesses first.1 second.1
              (canonicalOverlapContext base witnesses first.1) (canonicalOverlapContext base witnesses second.1)
              (times first.1) (times second.1)
              (contacts first.1 first.2).1 (contacts second.1 second.2).1 sameTime

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
