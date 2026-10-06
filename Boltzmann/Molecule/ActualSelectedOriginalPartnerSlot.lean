module

public import Boltzmann.Molecule.ActualSelectedSpineParameterReader
public import Boltzmann.Molecule.ActualNormalThreeIncomingPair
public import Boltzmann.Molecule.Definition73ODeletionPhaseDescent

/-!
# The SAME selected partner slot on arbitrary original regular states

The universal head clause of the existing IncomingWitness fixes its Bool
geometrically: one dimension, zero old phases, zero time and zero radius,
with a nonzero partner velocity, distinguish the two actual incoming slots.
The local same-side port opposite a cut-fixed port has the unique empty
replacement label. Original regular phase descent therefore identifies its
phase with the SAME witness's original incoming partner phase.

This is a pointwise LOCAL original-port theorem, not Mask induction or a
terminal/component reader theorem. The tested restoration is used only to
identify a finite edge label, never as an inverse for the eventual state.
All dimensions, real radii, original clocks and spectator empty components
are retained. No source-AE, new matching, inverse-restoration or positivity
premise is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedOriginalPartnerSlot

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutRaw RawIncidence.OvSegment.GeneralCutLinePath
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualNormalThreeAngularChart ActualSelectedSpineParameterReader
open ActualDeletedComplementSource ActualODeletionZeroExpansion

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "S" => Finset.univ.erase deletion.site.atom
local notation "A" => MoleculeData.incidence
  (generalCutOutputData source deletion.sourceWellFormed S true)
local notation "P" => canonicalFamily deletion.sourceWellFormed deletion.site.atom

/-- Exactly the existing selected-head clause, isolated only for the local
finite-label proof. Public endpoints consume the existing IncomingWitness. -/
private abbrev HeadIncomingWitness (old : (A).Edge) (swapped : Bool) : Prop :=
  ∀ (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d A)
    (theta : AngularVariables d),
    let phase : PhasePoint d :=
      ((state.1 old).1 + theta.1 • ((state.1 old).2 - theta.2.2) -
        epsilon • (theta.2.1 : Velocity d), theta.2.2)
    (P).incomingPhasePair (restore deletion old epsilon state theta).1 =
      if swapped then (phase, state.1 old) else (state.1 old, phase)

private theorem fixed_port_original_not_free (port : source.incidence.Port)
    (fixed : (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S).edgeForm
        ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S).portEdge port) = .nonemptyEnd .fixed) :
    source.incidence.edgeForm (source.incidence.portEdge port) ≠ .nonemptyEnd .free := by
  intro free
  rw [generalCutRaw_inherited_portForm _ _ _ _ (by rw [free]; decide), free] at fixed
  cases fixed

private theorem sameSide_partner_edgeMap_empty
    (shape : (generalCutOutputData source deletion.sourceWellFormed S false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (side : Side) (port0 port1 : source.incidence.Port)
    (at0 : source.incidence.portAtom port0 = deletion.site.atom)
    (at1 : source.incidence.portAtom port1 = deletion.site.atom)
    (side0 : source.incidence.portSide port0 = side)
    (side1 : source.incidence.portSide port1 = side)
    (different : port0 ≠ port1)
    (fixed : (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S).edgeForm
        ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S).portEdge port0) = .nonemptyEnd .fixed) :
    (deletion.edgeMap (source.incidence.portEdge port1) = deletion.firstReplacement ∨
      deletion.edgeMap (source.incidence.portEdge port1) = deletion.secondReplacement) ∧
      target.incidence.edgeForm
        (deletion.edgeMap (source.incidence.portEdge port1)) = .emptyEnd := by
  have incident0 : source.incidence.EdgeAtAtomOnSide deletion.site.atom side
      (source.incidence.portEdge port0) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port0, at0, side0, rfl⟩
  have incident1 : source.incidence.EdgeAtAtomOnSide deletion.site.atom side
      (source.incidence.portEdge port1) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port1, at1, side1, rfl⟩
  have edgeDifferent : source.incidence.portEdge port0 ≠ source.incidence.portEdge port1 := by
    intro equal
    exact different (deletion.sourceWellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
      equal side0 side1)
  have notFree := fixed_port_original_not_free deletion port0 fixed
  rcases ActualSingletonComplementEmpty.replacement_empty_exclusive deletion shape with
    ⟨firstEmpty, _secondNonempty⟩ | ⟨secondEmpty, _firstNonempty⟩
  · have forms := deletion.firstReplacement_isEmptyEnd_iff.mp firstEmpty
    have mapped : deletion.edgeMap (source.incidence.portEdge port1) =
        deletion.firstReplacement := by
      cases side with
      | bottom =>
          have port0Second : source.incidence.portEdge port0 = deletion.site.second.lower := by
            rcases (deletion.site.bottom_edges _).mp incident0 with first | second
            · exact False.elim (notFree (first.symm ▸ forms.1))
            · exact second
          rcases (deletion.site.bottom_edges _).mp incident1 with first | second
          · rw [first, deletion.edgeMap_first_lower]
          · exact False.elim (edgeDifferent (port0Second.trans second.symm))
      | top =>
          have port0Second : source.incidence.portEdge port0 = deletion.site.second.upper := by
            rcases (deletion.site.top_edges _).mp incident0 with first | second
            · exact False.elim (notFree (first.symm ▸ forms.2))
            · exact second
          rcases (deletion.site.top_edges _).mp incident1 with first | second
          · rw [first, deletion.edgeMap_first_upper]
          · exact False.elim (edgeDifferent (port0Second.trans second.symm))
    exact ⟨Or.inl mapped, by rw [mapped]; exact firstEmpty⟩
  · have forms := deletion.secondReplacement_isEmptyEnd_iff.mp secondEmpty
    have mapped : deletion.edgeMap (source.incidence.portEdge port1) =
        deletion.secondReplacement := by
      cases side with
      | bottom =>
          have port0First : source.incidence.portEdge port0 = deletion.site.first.lower := by
            rcases (deletion.site.bottom_edges _).mp incident0 with first | second
            · exact first
            · exact False.elim (notFree (second.symm ▸ forms.1))
          rcases (deletion.site.bottom_edges _).mp incident1 with first | second
          · exact False.elim (edgeDifferent (port0First.trans first.symm))
          · rw [second, deletion.edgeMap_second_lower]
      | top =>
          have port0First : source.incidence.portEdge port0 = deletion.site.first.upper := by
            rcases (deletion.site.top_edges _).mp incident0 with first | second
            · exact first
            · exact False.elim (notFree (second.symm ▸ forms.2))
          rcases (deletion.site.top_edges _).mp incident1 with first | second
          · exact False.elim (edgeDifferent (port0First.trans first.symm))
          · rw [second, deletion.edgeMap_second_upper]
    exact ⟨Or.inr mapped, by rw [mapped]; exact secondEmpty⟩

private theorem incoming_partner_edgeMap_empty
    (shape : (generalCutOutputData source deletion.sourceWellFormed S false).incidence.PieceIsThree
      Finset.univ Finset.univ)
    (old : (A).Edge) (swapped : Bool)
    (incoming : HeadIncomingWitness deletion old swapped) :
    ∃ partner : target.incidence.Edge,
      (partner = deletion.firstReplacement ∨ partner = deletion.secondReplacement) ∧
      target.incidence.edgeForm partner = .emptyEnd ∧
      deletion.edgeMap (source.incidence.portEdge
        (if swapped then (P).bottomFirst else (P).bottomSecond)) = partner := by
  obtain ⟨anchor, partner, chartOld, replacements, empty, _anchorNonempty, _oldRead, order⟩ :=
    ActualNormalThreeIncomingPair.exists_incoming_pair deletion shape P
  have replacement : partner = deletion.firstReplacement ∨
      partner = deletion.secondReplacement := by
    rcases replacements with ⟨_, second⟩ | ⟨_, first⟩
    · exact Or.inr second
    · exact Or.inl first
  let v : Velocity 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have unit : ‖v‖ = 1 := by
    simp only [v, PiLp.norm_single, norm_one]
  have nonzero : v ≠ 0 := by
    intro zero
    have impossible : (0 : ℝ) = 1 := by simpa only [zero, norm_zero] using unit
    exact zero_ne_one impossible
  let omega : HardSphere.CollisionNormal 1 :=
    ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using unit⟩
  let zeroState : Definition73AllEdgeRealAssociatedVariables 1 A :=
    (fun _ => (0, 0), fun _ => 0)
  let theta : AngularVariables 1 := (0, (omega, v))
  have test : (P).incomingPhasePair (restore deletion old 0 zeroState theta).1 =
      if swapped then ((0, v), (0, 0)) else ((0, 0), (0, v)) := by
    simpa only [zeroState, theta, zero_smul, add_zero, sub_zero] using
      incoming 1 0 zeroState theta
  refine ⟨partner, replacement, empty, ?_⟩
  rcases order with ⟨_firstMap, secondMap, read⟩ | ⟨firstMap, _secondMap, read⟩
  · have geometric : (P).incomingPhasePair (restore deletion old 0 zeroState theta).1 =
        ((0, 0), (0, v)) := by
      simpa only [restore, zeroState, theta, zero_smul, add_zero, sub_zero] using
        read 1 zeroState (0, v)
    cases swapped with
    | false => exact secondMap
    | true =>
        have equal := congrArg (fun pair : PhasePoint 1 × PhasePoint 1 => pair.1.2)
          (geometric.symm.trans test)
        exact False.elim (nonzero (by simpa using equal.symm))
  · have geometric : (P).incomingPhasePair (restore deletion old 0 zeroState theta).1 =
        ((0, v), (0, 0)) := by
      simpa only [restore, zeroState, theta, zero_smul, add_zero, sub_zero] using
        read 1 zeroState (0, v)
    cases swapped with
    | false =>
        have equal := congrArg (fun pair : PhasePoint 1 × PhasePoint 1 => pair.1.2)
          (geometric.symm.trans test)
        exact False.elim (nonzero (by simpa using equal))
    | true => exact firstMap

section SelectedHead

variable (shape : (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
    Finset.univ Finset.univ)
  (free : CutTree (generalCutOutputData source deletion.sourceWellFormed
    (Finset.univ.erase deletion.site.atom) true)
    (generalCutOutputData_wellFormed source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true))
  (rest : FreeSpine free) (next : Mask rest)
  (choices : Choices (.normalSelect deletion shape free rest next))
  (orientations : Orientations (.normalSelect deletion shape free rest next))
  (witness : IncomingWitness (.normalSelect deletion shape free rest next) choices orientations)

include choices witness

/-- Literal finite-label alignment with the SAME existing witness, without
choosing another Bool, requiring a phase state, or discarding empty components. -/
theorem sameSide_partner_edgeMap
    (side : Side) (port0 port1 : source.incidence.Port)
    (at0 : source.incidence.portAtom port0 = deletion.site.atom)
    (at1 : source.incidence.portAtom port1 = deletion.site.atom)
    (side0 : source.incidence.portSide port0 = side)
    (side1 : source.incidence.portSide port1 = side)
    (different : port0 ≠ port1)
    (fixed : (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S).edgeForm
        ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S).portEdge port0) = .nonemptyEnd .fixed) :
    deletion.edgeMap (source.incidence.portEdge port1) =
      deletion.edgeMap (source.incidence.portEdge
        (if orientations.1 then (P).bottomFirst else (P).bottomSecond)) := by
  obtain ⟨partner, replacement, empty, incomingMap⟩ :=
    incoming_partner_edgeMap_empty deletion shape choices.1 orientations.1 witness.1
  have localEmpty := sameSide_partner_edgeMap_empty deletion shape side port0 port1
    at0 at1 side0 side1 different fixed
  obtain ⟨unique, _uniqueEmpty, uniqueAt⟩ :=
    ActualSingletonComplementEmpty.exists_unique_empty_replacement deletion shape
  have localMap := uniqueAt (deletion.edgeMap (source.incidence.portEdge port1)) localEmpty
  have partnerMap := uniqueAt partner ⟨replacement, empty⟩
  exact (localMap.trans partnerMap.symm).trans incomingMap.symm

/-- On EVERY genuine original regular state, the opposite same-side port
reads the canonical incoming partner PHASE selected by the SAME witness.
The original epsilon, clocks and dimension are unrestricted. -/
theorem sameSide_partner_original_phase_of_regular
    (side : Side) (port0 port1 : source.incidence.Port)
    (at0 : source.incidence.portAtom port0 = deletion.site.atom)
    (at1 : source.incidence.portAtom port1 = deletion.site.atom)
    (side0 : source.incidence.portSide port0 = side)
    (side1 : source.incidence.portSide port1 = side)
    (different : port0 ≠ port1)
    (fixed : (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S).edgeForm
        ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S).portEdge port0) = .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    state.1 (source.incidence.portEdge port1) =
      if orientations.1 then ((P).incomingPhasePair state.1).1 else
        ((P).incomingPhasePair state.1).2 := by
  have labels := sameSide_partner_edgeMap deletion shape free rest next choices orientations
    witness side port0 port1 at0 at1 side0 side1 different fixed
  have left := deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
    presentations epsilon state regular (source.incidence.portEdge port1)
  have right := deletion.upperRepresentativePhaseTransport_apply_edgeMap_of_regular
    presentations epsilon state regular (source.incidence.portEdge
      (if orientations.1 then (P).bottomFirst else (P).bottomSecond))
  have equal := left.symm.trans
    ((congrArg (deletion.upperRepresentativePhaseTransport state.1) labels).trans right)
  cases swapped : orientations.1 <;>
    simpa [swapped,
      RawIncidence.Definition73AtomBranchPresentation.incomingPhasePair] using equal

/-- The pointwise LOCAL velocity endpoint needed by the actual selected F
reader. No restoration, new alignment, source law or source-AE premise occurs. -/
theorem sameSide_partner_original_velocity_of_regular
    (side : Side) (port0 port1 : source.incidence.Port)
    (at0 : source.incidence.portAtom port0 = deletion.site.atom)
    (at1 : source.incidence.portAtom port1 = deletion.site.atom)
    (side0 : source.incidence.portSide port0 = side)
    (side1 : source.incidence.portSide port1 = side)
    (different : port0 ≠ port1)
    (fixed : (generalCutRaw deletion.sourceWellFormed.linePathWellFormed
      deletion.sourceWellFormed.parentAcyclic S).edgeForm
        ((generalCutRaw deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S).portEdge port0) = .nonemptyEnd .fixed)
    {d : ℕ} (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ original, state ∈
      (presentations original).definition73RegularContactStateSet epsilon) :
    (state.1 (source.incidence.portEdge port1)).2 =
      (headParameterReader source deletion.sourceWellFormed deletion.site.atom
        orientations.1 d state).2 := by
  exact congrArg Prod.snd (sameSide_partner_original_phase_of_regular deletion shape
    free rest next choices orientations witness side port0 port1 at0 at1 side0 side1
      different fixed epsilon state presentations regular)

end SelectedHead

end

end Boltzmann.Molecule.ActualSelectedOriginalPartnerSlot
