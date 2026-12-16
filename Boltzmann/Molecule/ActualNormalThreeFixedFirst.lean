module

public import Boltzmann.Molecule.ActualNormalThreeIncomingPair
public import Boltzmann.Molecule.Definition812GeneralCutOutputFactors
public import Boltzmann.Molecule.Definition814GeneralCutOriginalFactors

/-!
# The actual fixed-first normal-O strand is the old-anchor strand

Use the SAME genuine fixed-child presentation and its actual original
family lift. If its slot0 at either original side is fixed, the original
slot0 strand cannot yield the empty replacement: such a replacement has
two originally free ends, whose port forms remain free in the actual cut.
The existing actual incoming-pair alternative therefore has the exact
old-anchor/partner order, with its old edge chosen before all phase inputs.

The local geometric inputs are exactly the fixed-slot witness constructed
by C2202 and the genuine family lift, not a phase/source alignment oracle.
No family is reselected, no top/bottom reversal is used, and no measure or
remaining native-word identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNormalThreeFixedFirst

open Classical
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutRaw
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualDeletedFullSelection ActualDeletedComplementSource
open ActualODeletionZeroExpansion ActualComplementPartnerReadback

noncomputable section

private theorem empty_first_strand_has_free_ends
    {source target : MoleculeData} (deletion : ODeletion source target)
    (p : source.incidence.Definition73AtomBranchPresentation deletion.site.atom)
    (empty : target.incidence.edgeForm
      (deletion.edgeMap (source.incidence.portEdge p.bottomFirst)) = .emptyEnd) :
    source.incidence.edgeForm (source.incidence.portEdge p.bottomFirst) = .nonemptyEnd .free ∧
      source.incidence.edgeForm (source.incidence.portEdge p.topFirst) = .nonemptyEnd .free := by
  have bottomData := (source.incidence.mem_bottomPortsAt _ _).mp p.bottomFirst_mem
  have topData := (source.incidence.mem_topPortsAt _ _).mp p.topFirst_mem
  have bottomIncident : source.incidence.EdgeAtAtomOnSide deletion.site.atom .bottom
      (source.incidence.portEdge p.bottomFirst) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p.bottomFirst, bottomData.1, bottomData.2, rfl⟩
  have topIncident : source.incidence.EdgeAtAtomOnSide deletion.site.atom .top
      (source.incidence.portEdge p.topFirst) :=
    (source.incidence.edgeAtAtomOnSide_iff _ _ _).mpr
      ⟨p.topFirst, topData.1, topData.2, rfl⟩
  have serial := p.first_serial.2.2
  rcases (deletion.site.bottom_edges _).mp bottomIncident with bottom | bottom
  · rw [bottom, deletion.edgeMap_first_lower] at empty
    have forms := deletion.firstReplacement_isEmptyEnd_iff.mp empty
    rcases (deletion.site.top_edges _).mp topIncident with top | top
    · exact ⟨bottom.symm ▸ forms.1, top.symm ▸ forms.2⟩
    · rw [bottom, top] at serial
      exact False.elim (deletion.site.distinct_lines
        (serial.trans deletion.site.second.lineOfEdge_upper_eq_lower))
  · rw [bottom, deletion.edgeMap_second_lower] at empty
    have forms := deletion.secondReplacement_isEmptyEnd_iff.mp empty
    rcases (deletion.site.top_edges _).mp topIncident with top | top
    · rw [bottom, top] at serial
      exact False.elim (deletion.site.distinct_lines
        (serial.trans deletion.site.first.lineOfEdge_upper_eq_lower).symm)
    · exact ⟨bottom.symm ▸ forms.1, top.symm ▸ forms.2⟩

private theorem fixed_output_port_not_original_free
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (port : (generalCutOutputData data wf selection false).incidence.Port)
    (fixed : (generalCutOutputData data wf selection false).incidence.edgeForm
      ((generalCutOutputData data wf selection false).incidence.portEdge port) =
        .nonemptyEnd .fixed) :
    data.incidence.edgeForm (data.incidence.portEdge
      ((generalCutOutputRealization data wf selection false).portEquiv.symm port).val) ≠
        .nonemptyEnd .free := by
  intro free
  let restriction := generalCutOutputRealization data wf selection false
  have read := restriction.portEdge_map (restriction.portEquiv.symm port)
  rw [restriction.portEquiv.apply_symm_apply] at read
  rw [read, restriction.edgeForm_map] at fixed
  change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).edgeForm
    ((generalCutRaw wf.linePathWellFormed wf.parentAcyclic selection).portEdge
      (restriction.portEquiv.symm port).val) = .nonemptyEnd .fixed at fixed
  rw [generalCutRaw_inherited_portForm _ _ _ _ (by rw [free]; decide), free] at fixed
  cases fixed

/-- A fixed slot0 on either native side excludes the empty-replacement
branch for slot0 of the SAME lifted original presentation. -/
theorem first_replacement_not_empty
    {source target : MoleculeData} (deletion : ODeletion source target)
    (atom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pB : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentation atom)
    (pSource : source.incidence.Definition73AtomBranchPresentationFamily)
    (lift : generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false
      (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic (Finset.univ.erase deletion.site.atom) pSource) atom = pB)
    (fixedFirst :
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm (pB.bottomEdgeAtSlot 0) =
          .nonemptyEnd .fixed ∨
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm (pB.topEdgeAtSlot 0) =
          .nonemptyEnd .fixed) :
    target.incidence.edgeForm
      (deletion.edgeMap (source.incidence.portEdge (pSource deletion.site.atom).bottomFirst)) ≠
        .emptyEnd := by
  let S := Finset.univ.erase deletion.site.atom
  let restriction := generalCutOutputRealization source deletion.sourceWellFormed S false
  let decoded := generalCutOutputAtomEquiv source deletion.sourceWellFormed S false atom
  have original : decoded.val = deletion.site.atom := by
    have outside := of_decide_eq_false decoded.property
    by_contra different
    exact outside (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩)
  let cutP := generalCutOriginalBranchPresentation
    deletion.sourceWellFormed.linePathWellFormed deletion.sourceWellFormed.parentAcyclic
      S (pSource decoded.val)
  have direct := restriction.targetAtomBranchPresentation_source_direct cutP
  have bottomRead : (restriction.portEquiv.symm pB.bottomFirst).val =
      (pSource deletion.site.atom).bottomFirst := by
    have read := direct.1
    change (restriction.portEquiv.symm
      (generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
        (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S pSource) atom).bottomFirst).val =
        (pSource decoded.val).bottomFirst at read
    rw [lift] at read
    exact read.trans (congrArg (fun a : source.incidence.Atom => (pSource a).bottomFirst) original)
  have topRead : (restriction.portEquiv.symm pB.topFirst).val =
      (pSource deletion.site.atom).topFirst := by
    have read := direct.2.2.1
    change (restriction.portEquiv.symm
      (generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed S false
        (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
          deletion.sourceWellFormed.parentAcyclic S pSource) atom).topFirst).val =
        (pSource decoded.val).topFirst at read
    rw [lift] at read
    exact read.trans (congrArg (fun a : source.incidence.Atom => (pSource a).topFirst) original)
  intro empty
  have forms := empty_first_strand_has_free_ends deletion (pSource deletion.site.atom) empty
  rcases fixedFirst with fixed | fixed
  · apply fixed_output_port_not_original_free source deletion.sourceWellFormed S pB.bottomFirst fixed
    rw [bottomRead]
    exact forms.1
  · apply fixed_output_port_not_original_free source deletion.sourceWellFormed S pB.topFirst fixed
    rw [topRead]
    exact forms.2

/-- Resolve the actual normal-three incoming-pair alternative using its
constructed fixed-first geometry. The source family, old edge and branch
order are unchanged, and all choices precede dimension and phase inputs. -/
theorem exists_fixed_first_incoming_pair
    {source target : MoleculeData} (deletion : ODeletion source target)
    (shape : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree
        Finset.univ Finset.univ)
    (atom : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Atom)
    (pB : (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false).incidence.Definition73AtomBranchPresentation atom)
    (pSource : source.incidence.Definition73AtomBranchPresentationFamily)
    (lift : generalCutOutputBranchPresentationFamily source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) false
      (generalCutOriginalBranchPresentationFamily deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic (Finset.univ.erase deletion.site.atom) pSource) atom = pB)
    (fixedFirst :
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm (pB.bottomEdgeAtSlot 0) =
          .nonemptyEnd .fixed ∨
      (generalCutOutputData source deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) false).incidence.edgeForm (pB.topEdgeAtSlot 0) =
          .nonemptyEnd .fixed) :
    let A := (generalCutOutputData source deletion.sourceWellFormed
      (Finset.univ.erase deletion.site.atom) true).incidence
    ∃ (anchor partner : target.incidence.Edge) (old : A.Edge),
      ((anchor = deletion.firstReplacement ∧ partner = deletion.secondReplacement) ∨
        (anchor = deletion.secondReplacement ∧ partner = deletion.firstReplacement)) ∧
      target.incidence.edgeForm partner = .emptyEnd ∧
      target.incidence.edgeForm anchor ≠ .emptyEnd ∧
      deletedFullFreeEdgeEquiv deletion (Sum.inl old) = anchor ∧
      deletion.edgeMap (source.incidence.portEdge (pSource deletion.site.atom).bottomFirst) = anchor ∧
      deletion.edgeMap (source.incidence.portEdge (pSource deletion.site.atom).bottomSecond) = partner ∧
      ∀ (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d A) (phase : PhasePoint d),
        (pSource deletion.site.atom).incomingPhasePair (zeroExpansion deletion
          (deletedWholeStateEquiv deletion d (state, fun _ => phase))).1 = (state.1 old, phase) := by
  intro A
  obtain ⟨anchor, partner, old, replacements, empty, nonempty, oldRead, ordered⟩ :=
    ActualNormalThreeIncomingPair.exists_incoming_pair deletion shape (pSource deletion.site.atom)
  refine ⟨anchor, partner, old, replacements, empty, nonempty, oldRead, ?_⟩
  rcases ordered with forward | backward
  · exact forward
  · have forbidden := first_replacement_not_empty deletion atom pB pSource lift fixedFirst
    exact False.elim (forbidden (backward.1.symm ▸ empty))

end

end Boltzmann.Molecule.ActualNormalThreeFixedFirst
