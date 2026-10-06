module

public import Boltzmann.HardSphere.Section5MixedWordCreationTrace
public import Boltzmann.Molecule.Definition75AllScheduleTimePartition

/-!
# Actual chronological creation from component and overlap support

One input conull set precedes every component witness and finite selected
set. The complete mixed history, regular state, original clock domain and
original creation trace are constructed together. Neither a creation trace
nor an alignment of particles, phases or edge pairs is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Section5ChronologicalMixedWord
open scoped NNReal
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)

/-- A genuine original creation trace, retaining its actual physical mixed
history, all original C clocks and selected O contacts. -/
structure ActualChronologicalCreation (initial : Definition51FullConfiguration d N)
    (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
      ActualMoleculeWitness hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial)
    (G : Finset (Definition510PossibleOverlap base)) where
  gamma : RawTrajectory d base.1.data.incidence.lineCount
  reduction : AssociatedTopologicalReduction base.1.data epsilon gamma tau.1
  admissible : AdmissibleTrajectory epsilon gamma
  named : reduction.lineParticleEquiv = Identity.equivFin
  baseDomain : reduction.absoluteClockAtomTimes ∈ definition73RealAssociatedTimeDomain base.1.data.layers tau
  componentRead : ∀ (edge : base.1.data.incidence.Edge) query, query ≤ tau.1 →
    gamma query (Identity.equivFin (base.1.data.incidence.lineOfEdge edge)) =
      moleculePartialTrajectory hd positive Lambda Gamma (componentMolecule base edge) initial
        query (Identity.equivFin ((componentMolecule base edge).data.incidence.lineOfEdge (componentEdge base edge)))
  cSchedule : base.1.data.incidence.Definition73AtomLinearization
  times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0
  injective : Function.Injective times
  cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom))
  cTimes : ∀ atom : Fin base.1.data.incidence.atomCount,
    times (Sum.inl atom) = reduction.events.eventTime (cSchedule.atomAt atom)
  interior : ∀ event, times event ∈ Set.Ioo 0 tau.1
  oContacts : ∀ overlap : G,
    EdgePrecollisionAt (canonicalOverlapContext base witnesses overlap.1)
      (componentEdge base overlap.1.firstEdge) (componentEdge base overlap.1.secondEdge) (times (Sum.inr overlap))
  oCells : ∀ overlap : G,
    times (Sum.inr overlap) ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.1.firstEdge ∧
      times (Sum.inr overlap) ∈ definition73EdgeTimeCell
        (fun atom => (reduction.events.eventTime atom : ℝ)) overlap.1.secondEdge
  regular : ∀ atom, originalWordAssociatedState base G reduction cSchedule times injective ∈
    (originalWordPresentations base G cSchedule times injective atom).definition73RegularContactStateSet epsilon
  domain : (originalWordAssociatedState base G reduction cSchedule times injective).2 ∈
    definition73RealAssociatedTimeDomain
      (data (originalEventWord base G times injective cSchedule)
        (originalWordKinds base G times injective cSchedule) ell).layers tau
  history : Set.EqOn (originalWordLocalAssembly base G reduction cSchedule times injective) gamma
    (associatedReductionTimeWindow base.1.data tau.1)
  target : LabeledMolecule
  targetIso : PhysicalLabeledMoleculeIso
    (molecule (originalEventWord base G times injective cSchedule)
      (originalWordKinds base G times injective cSchedule) ell (originalPhysicalLabels base)) target
  overlapSchedule : Definition510OverlapSchedule base G
  trace : Definition510CreationTrace base G overlapSchedule target
  oReadback : ∀ overlap : G, trace.canonicalTargetOAtomEquivSet
    (targetIso.dataIso.incidenceIso.oAtomEquiv
      (originalWordOverlapAtom base G cSchedule times injective overlap)) = overlap

/-- Actual component BODY support and positive original interactions
construct the complete chronological creation on ONE physical input conull
set. Fullness, absent links and all-root marking are the actual normalized
C-class carrier conditions, not new dynamical premises. -/
theorem ae_exists_actualChronologicalCreation
    (fullBase : base.1.data.IsFull) (noLinks : base.1.data.incidence.linkCount = 0)
    (roots : ∀ line, base.1.data.layers.IsRootLine line) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
        ActualMoleculeWitness hd positive Lambda Gamma tau.1
          ((definition55CanonicalIndexedComponentFamily base).component index) initial)
        (G : Finset (Definition510PossibleOverlap base)),
        (∀ overlap ∈ G, PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) →
        Nonempty (ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G) := by
  filter_upwards [ae_exists_actualMixedChronology base hd positive Lambda Gamma tau]
    with initial chronology
  intro witnesses G interactions
  obtain ⟨gamma, reduction, overlapTimes, _oldSchedule, admissible, named, baseDomain, contactRegular,
    coordinates, componentRead, contacts, _oldOrder, noTies⟩ := chronology witnesses G interactions
  let cInjective := reduction.absoluteClockAtomTimes_injective_of_isCMolecule base.1.isCMolecule
  let cPrecedes := fun (child parent : base.1.data.incidence.Atom)
    (before : base.1.data.incidence.Precedes child parent) =>
      definition73RealAssociatedTimeDomain_time_lt_of_precedes baseDomain before
  let cSchedule := RawIncidence.definition75TimeInducedAtomLinearization
    reduction.absoluteClockAtomTimes cInjective cPrecedes
  let times : (Fin base.1.data.incidence.atomCount ⊕ G) → ℝ≥0 :=
    Sum.elim (fun atom => reduction.events.eventTime (cSchedule.atomAt atom))
      (fun overlap => overlapTimes overlap.1)
  have injective : Function.Injective times := by
    intro first second same
    have equal : Sum.map cSchedule.atomAt (id : G → G) first =
        Sum.map cSchedule.atomAt (id : G → G) second := by
      apply noTies
      cases first <;> cases second <;> exact same
    exact (Equiv.sumCongr cSchedule.atomAt (Equiv.refl G)).injective equal
  have cTimes (atom : Fin base.1.data.incidence.atomCount) :
      times (Sum.inl atom) = reduction.events.eventTime (cSchedule.atomAt atom) := rfl
  have cOrdered : StrictMono (fun atom : Fin base.1.data.incidence.atomCount => times (Sum.inl atom)) := by
    intro first second before
    have ordered := RawIncidence.definition75TimeInducedAtomLinearization_strictMono
      reduction.absoluteClockAtomTimes cInjective cPrecedes before
    apply NNReal.coe_lt_coe.mp
    exact (add_lt_add_iff_right reduction.realClockOrigin).mp ordered
  have interior : ∀ event, times event ∈ Set.Ioo 0 tau.1 := by
    intro event
    cases event with
    | inr overlap => exact (contacts overlap.1 overlap.2).2.1
    | inl atom =>
        have lower := (base.1.data.layers.atomLayer (cSchedule.atomAt atom)).lower_le
        have upper := (base.1.data.layers.atomLayer (cSchedule.atomAt atom)).le_upper
        simp only [base.1.lowestLayer_eq] at lower
        simp only [base.1.highestLayer_eq] at upper
        have layer : (base.1.data.layers.atomLayer (cSchedule.atomAt atom)).1 = ell := by omega
        have bound := baseDomain.1 (cSchedule.atomAt atom)
        simp only [layer, AssociatedTopologicalReduction.absoluteClockAtomTimes,
          AssociatedTopologicalReduction.realClockOrigin, base.1.lowestLayer_eq] at bound
        change 0 < reduction.events.eventTime (cSchedule.atomAt atom) ∧
          reduction.events.eventTime (cSchedule.atomAt atom) < tau.1
        constructor
        · apply NNReal.coe_lt_coe.mp
          simp only [NNReal.coe_zero]
          linarith [bound.1]
        · apply NNReal.coe_lt_coe.mp
          nlinarith [bound.2]
  have native (overlap : G) := possibleOverlap_nativeContact base componentRead (contacts overlap.1 overlap.2).1
  have nongrazing (overlap : G) : HasNoGrazingContact epsilon (gamma (times (Sum.inr overlap))) :=
    (contactRegular (overlapTimes overlap.1) (contacts overlap.1 overlap.2).2.1.2.le).1
  obtain ⟨iso, physical, clocks⟩ := originalWordTerminal_dataIso base G tau reduction cSchedule times injective
    fullBase noLinks roots baseDomain cOrdered cTimes named native nongrazing interior
  have originalCells (overlap : G) := possibleOverlap_originalEdge_cells base witnesses reduction coordinates
    overlap.1 (overlapTimes overlap.1) (contacts overlap.1 overlap.2).1
  obtain ⟨target, targetIso, overlapSchedule, trace, oReadback⟩ := exists_originalWord_creationTrace base G reduction
    cSchedule times injective iso physical clocks originalCells
  exact ⟨{
    gamma := gamma, reduction := reduction, admissible := admissible, named := named,
    baseDomain := baseDomain, componentRead := componentRead,
    cSchedule := cSchedule, times := times, injective := injective, cOrdered := cOrdered, cTimes := cTimes,
    interior := interior, oContacts := fun overlap => (contacts overlap.1 overlap.2).1,
    oCells := originalCells,
    regular := originalWordAssociatedState_regular base G reduction cSchedule times injective
      cOrdered cTimes named native nongrazing (fun overlap => (interior (Sum.inr overlap)).2.le),
    domain := originalWordAssociatedState_timeDomain base G tau reduction cSchedule times injective interior,
    history := originalWordLocalAssembly_eqOn base G reduction cSchedule times injective cOrdered cTimes named,
    target := target, targetIso := targetIso, overlapSchedule := overlapSchedule, trace := trace, oReadback := oReadback }⟩

namespace ActualChronologicalCreation

variable {base hd positive Lambda Gamma tau}
  {initial : Definition51FullConfiguration d N}
  {witnesses : (index : Definition55ComponentLabel (definition55AmbientComponentCount base)) →
    ActualMoleculeWitness hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).component index) initial}
  {G : Finset (Definition510PossibleOverlap base)}
  (created : ActualChronologicalCreation base hd positive Lambda Gamma tau initial witnesses G)

/-- The created target on the existing exact one-layer paper carrier. -/
def oneLayer : Definition57OneLayerMolecule ell where
  molecule := created.target
  layer_positive := base.1.layer_positive
  lowestLayer_eq := created.trace.target_isSingleLayerAt.1
  highestLayer_eq := created.trace.target_isSingleLayerAt.2

/-- All target event clocks read the same physical chronological word. -/
def targetAtomTime (atom : created.target.data.incidence.Atom) : ℝ≥0 :=
  created.times (originalWordEventEquiv base G created.times created.injective created.cSchedule
    ((physicalCollisionWordAtomEquivIdentity
      (originalEventWord base G created.times created.injective created.cSchedule)).symm
        (created.targetIso.dataIso.incidenceIso.atomEquiv.symm atom)))

/-- Actual word chronology gives strict order on every original target
precedence relation, including all C/O combinations. -/
theorem targetAtomTime_lt_of_precedes
    {first second : created.target.data.incidence.Atom}
    (before : created.target.data.incidence.Precedes first second) :
    created.targetAtomTime first < created.targetAtomTime second := by
  induction before using Relation.TransGen.trans_induction_on with
  | single parent =>
      apply originalWordEventEquiv_time_strictMono base G created.times created.injective created.cSchedule
      exact physicalCollisionWordRawIncidence_eventIndex_lt_of_parent _ _ _
        (created.targetIso.dataIso.incidenceIso.symm.parent parent)
  | trans _ _ firstIH secondIH => exact secondIH.trans firstIH

/-- The original trace's O-atom tag reads precisely the actual selected
contact time, with no new time choice or assumed tagging alignment. -/
theorem targetAtomTime_oAtom (atom : created.target.data.incidence.OAtom) :
    created.targetAtomTime atom.1 = created.times (Sum.inr (created.trace.canonicalTargetOAtomEquivSet atom)) := by
  obtain ⟨wordAtom, rfl⟩ := created.targetIso.dataIso.incidenceIso.oAtomEquiv.surjective atom
  obtain ⟨overlap, rfl⟩ := (originalWordOverlapAtom_bijective base G created.cSchedule
    created.times created.injective).2 wordAtom
  rw [created.oReadback]
  change created.times (originalWordEventEquiv base G created.times created.injective created.cSchedule
    ((physicalCollisionWordAtomEquivIdentity _).symm
      (created.targetIso.dataIso.incidenceIso.atomEquiv.symm
        (created.targetIso.dataIso.incidenceIso.atomEquiv
          (physicalCollisionWordAtomEquivIdentity _
            ((originalWordEventEquiv base G created.times created.injective created.cSchedule).symm
              (Sum.inr overlap))))))) = _
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The actual created target satisfies the literal paper factor 1_prec
at its original selected contact times. -/
theorem overlapOrder : Definition57OverlapOrderEvent created.oneLayer
    (fun atom => created.times (Sum.inr (created.trace.canonicalTargetOAtomEquivSet atom.1))) := by
  intro first second before _shared
  dsimp only
  erw [← created.targetAtomTime_oAtom first.1, ← created.targetAtomTime_oAtom second.1]
  exact created.targetAtomTime_lt_of_precedes before

end ActualChronologicalCreation

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
