module

public import Boltzmann.Molecule.ActualSingletonComplementEmpty
public import Boltzmann.Molecule.ActualComplementPartnerReadback

/-!
# The actual normal-three deleted site's incoming pair

The normal-three premise concerns THIS singleton-complement fixed output.
Its unique empty replacement supplies the literal partner phase. The other
replacement lies in the old summand of the SAME complete edge chart, so its
phase is a fixed old-edge evaluation, independent of the partner variable.
An arbitrary genuine original site presentation is retained: its two actual
bottom ports determine the displayed ordering, before any phase is supplied.
This is a pointwise reader theorem, not a source or angular-measure identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeIncomingPair

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualDeletedFullSelection ActualDeletedComplementSource
open ActualODeletionZeroExpansion ActualComplementPartnerReadback
open ActualSingletonComplementEmpty

noncomputable section

private theorem nonempty_old_preimage {source target : MoleculeData}
    (deletion : ODeletion source target) (edge : target.incidence.Edge)
    (nonempty : target.incidence.edgeForm edge ≠ .emptyEnd) :
    ∃ old : (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge,
      deletedFullFreeEdgeEquiv deletion (Sum.inl old) = edge := by
  obtain ⟨coordinate, same⟩ := (deletedFullFreeEdgeEquiv deletion).surjective edge
  cases coordinate with
  | inl old => exact ⟨old, same⟩
  | inr extra =>
      have literal := deletedFullFreeEdgeEquiv_extra deletion extra
      have equal : extra.val = edge := literal.symm.trans same
      exact False.elim (nonempty (equal ▸ extra.property.2))

private theorem bottom_strand_order {source target : MoleculeData}
    (deletion : ODeletion source target)
    (p : source.incidence.Definition73AtomBranchPresentation deletion.site.atom) :
    (source.incidence.portEdge p.bottomFirst = deletion.site.first.lower ∧
      source.incidence.portEdge p.bottomSecond = deletion.site.second.lower) ∨
    (source.incidence.portEdge p.bottomFirst = deletion.site.second.lower ∧
      source.incidence.portEdge p.bottomSecond = deletion.site.first.lower) := by
  have firstMem := (source.incidence.mem_bottomPortsAt _ _).mp p.bottomFirst_mem
  have secondMem := (source.incidence.mem_bottomPortsAt _ _).mp p.bottomSecond_mem
  have firstIncident : source.incidence.EdgeAtAtomOnSide deletion.site.atom .bottom
      (source.incidence.portEdge p.bottomFirst) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p.bottomFirst, firstMem.1, firstMem.2, rfl⟩
  have secondIncident : source.incidence.EdgeAtAtomOnSide deletion.site.atom .bottom
      (source.incidence.portEdge p.bottomSecond) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p.bottomSecond, secondMem.1, secondMem.2, rfl⟩
  have different : source.incidence.portEdge p.bottomFirst ≠
      source.incidence.portEdge p.bottomSecond := by
    intro equal
    exact p.bottomFirst_ne_second
      (deletion.sourceWellFormed.linePathWellFormed.eq_port_of_same_edge_on_side
        equal firstMem.2 secondMem.2)
  rcases (deletion.site.bottom_edges _).mp firstIncident with first | first
  · rcases (deletion.site.bottom_edges _).mp secondIncident with second | second
    · exact False.elim (different (first.trans second.symm))
    · exact Or.inl ⟨first, second⟩
  · rcases (deletion.site.bottom_edges _).mp secondIncident with second | second
    · exact Or.inr ⟨first, second⟩
    · exact False.elim (different (first.trans second.symm))

private theorem incoming_chart_readback {source target : MoleculeData}
    (deletion : ODeletion source target)
    (p : source.incidence.Definition73AtomBranchPresentation deletion.site.atom)
    (first second :
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence.Edge ⊕
      {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd})
    (firstRead : deletion.edgeMap (source.incidence.portEdge p.bottomFirst) =
      deletedFullFreeEdgeEquiv deletion first)
    (secondRead : deletion.edgeMap (source.incidence.portEdge p.bottomSecond) =
      deletedFullFreeEdgeEquiv deletion second)
    {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) true).incidence)
    (extra : {edge : target.incidence.Edge //
      (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
        target.incidence.edgeForm edge = .emptyEnd} → PhasePoint d) :
    p.incomingPhasePair (zeroExpansion deletion
        (deletedWholeStateEquiv deletion d (state, extra))).1 =
      (Sum.elim state.1 extra first, Sum.elim state.1 extra second) := by
  apply Prod.ext
  · change (deletedWholeStateEquiv deletion d (state, extra)).1
      (deletion.edgeMap (source.incidence.portEdge p.bottomFirst)) = _
    rw [firstRead]
    exact deletedWholeStateEquiv_phase deletion state extra first
  · change (deletedWholeStateEquiv deletion d (state, extra)).1
      (deletion.edgeMap (source.incidence.portEdge p.bottomSecond)) = _
    rw [secondRead]
    exact deletedWholeStateEquiv_phase deletion state extra second

/-- For any genuine site presentation, the actual incoming pair is either
old-anchor/partner or partner/old-anchor. The literal replacement identities,
old-edge coordinate and ordering are chosen before dimension, complete old
state and partner phase. No alignment or regular-contact premise is supplied. -/
theorem exists_incoming_pair {source target : MoleculeData}
    (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (p : source.incidence.Definition73AtomBranchPresentation deletion.site.atom) :
    let A := (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence
    ∃ (anchor partner : target.incidence.Edge) (old : A.Edge),
      ((anchor = deletion.firstReplacement ∧ partner = deletion.secondReplacement) ∨
        (anchor = deletion.secondReplacement ∧ partner = deletion.firstReplacement)) ∧
      target.incidence.edgeForm partner = .emptyEnd ∧
      target.incidence.edgeForm anchor ≠ .emptyEnd ∧
      deletedFullFreeEdgeEquiv deletion (Sum.inl old) = anchor ∧
      ((deletion.edgeMap (source.incidence.portEdge p.bottomFirst) = anchor ∧
        deletion.edgeMap (source.incidence.portEdge p.bottomSecond) = partner ∧
        ∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A)
          (phase : PhasePoint d),
          p.incomingPhasePair (zeroExpansion deletion
            (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1 =
              (state.1 old, phase)) ∨
       (deletion.edgeMap (source.incidence.portEdge p.bottomFirst) = partner ∧
        deletion.edgeMap (source.incidence.portEdge p.bottomSecond) = anchor ∧
        ∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A)
          (phase : PhasePoint d),
          p.incomingPhasePair (zeroExpansion deletion
            (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1 =
              (phase, state.1 old))) := by
  intro A
  rcases replacement_empty_exclusive deletion shape with
    ⟨firstEmpty, secondNonempty⟩ | ⟨secondEmpty, firstNonempty⟩
  · obtain ⟨old, oldRead⟩ := nonempty_old_preimage deletion
      deletion.secondReplacement secondNonempty
    let extra : {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} :=
      ⟨deletion.firstReplacement, Or.inl rfl, firstEmpty⟩
    have extraRead := deletedFullFreeEdgeEquiv_extra deletion extra
    refine ⟨deletion.secondReplacement, deletion.firstReplacement, old,
      Or.inr ⟨rfl, rfl⟩, firstEmpty, secondNonempty, oldRead, ?_⟩
    rcases bottom_strand_order deletion p with ⟨first, second⟩ | ⟨first, second⟩
    · have firstMap : deletion.edgeMap (source.incidence.portEdge p.bottomFirst) =
          deletion.firstReplacement := by rw [first, deletion.edgeMap_first_lower]
      have secondMap : deletion.edgeMap (source.incidence.portEdge p.bottomSecond) =
          deletion.secondReplacement := by rw [second, deletion.edgeMap_second_lower]
      refine Or.inr ⟨firstMap, secondMap, ?_⟩
      intro d state phase
      exact incoming_chart_readback deletion p (Sum.inr extra) (Sum.inl old)
        (firstMap.trans extraRead.symm) (secondMap.trans oldRead.symm)
        state (fun _ => phase)
    · have firstMap : deletion.edgeMap (source.incidence.portEdge p.bottomFirst) =
          deletion.secondReplacement := by rw [first, deletion.edgeMap_second_lower]
      have secondMap : deletion.edgeMap (source.incidence.portEdge p.bottomSecond) =
          deletion.firstReplacement := by rw [second, deletion.edgeMap_first_lower]
      refine Or.inl ⟨firstMap, secondMap, ?_⟩
      intro d state phase
      exact incoming_chart_readback deletion p (Sum.inl old) (Sum.inr extra)
        (firstMap.trans oldRead.symm) (secondMap.trans extraRead.symm)
        state (fun _ => phase)
  · obtain ⟨old, oldRead⟩ := nonempty_old_preimage deletion
      deletion.firstReplacement firstNonempty
    let extra : {edge : target.incidence.Edge //
        (edge = deletion.firstReplacement ∨ edge = deletion.secondReplacement) ∧
          target.incidence.edgeForm edge = .emptyEnd} :=
      ⟨deletion.secondReplacement, Or.inr rfl, secondEmpty⟩
    have extraRead := deletedFullFreeEdgeEquiv_extra deletion extra
    refine ⟨deletion.firstReplacement, deletion.secondReplacement, old,
      Or.inl ⟨rfl, rfl⟩, secondEmpty, firstNonempty, oldRead, ?_⟩
    rcases bottom_strand_order deletion p with ⟨first, second⟩ | ⟨first, second⟩
    · have firstMap : deletion.edgeMap (source.incidence.portEdge p.bottomFirst) =
          deletion.firstReplacement := by rw [first, deletion.edgeMap_first_lower]
      have secondMap : deletion.edgeMap (source.incidence.portEdge p.bottomSecond) =
          deletion.secondReplacement := by rw [second, deletion.edgeMap_second_lower]
      refine Or.inl ⟨firstMap, secondMap, ?_⟩
      intro d state phase
      exact incoming_chart_readback deletion p (Sum.inl old) (Sum.inr extra)
        (firstMap.trans oldRead.symm) (secondMap.trans extraRead.symm)
        state (fun _ => phase)
    · have firstMap : deletion.edgeMap (source.incidence.portEdge p.bottomFirst) =
          deletion.secondReplacement := by rw [first, deletion.edgeMap_second_lower]
      have secondMap : deletion.edgeMap (source.incidence.portEdge p.bottomSecond) =
          deletion.firstReplacement := by rw [second, deletion.edgeMap_first_lower]
      refine Or.inr ⟨firstMap, secondMap, ?_⟩
      intro d state phase
      exact incoming_chart_readback deletion p (Sum.inr extra) (Sum.inl old)
        (firstMap.trans extraRead.symm) (secondMap.trans oldRead.symm)
        state (fun _ => phase)

end

end Boltzmann.Molecule.ActualNormalThreeIncomingPair
