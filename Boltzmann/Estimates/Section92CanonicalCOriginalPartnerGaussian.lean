module

public import Boltzmann.Estimates.Section92CanonicalNormalCOriginalObservable
public import Boltzmann.Molecule.Definition812GeneralCutStarCarrier
public import Boltzmann.Molecule.Definition83GeneralCutInheritedEnds

/-!
# The canonical C partner is the same retained original free end

The native family is the one used by the canonical kept C kernel, with
its actual chosen original presentation. The second bottom/top port is
an original free end, not a new copy of an unrelated original bond.
Untouched-star transport reads that exact original phase from ANY current
free/child pair. The original end energy of this SAME source therefore
dominates the same partner energy, with gamma unchanged.

Consumer: the original J partner/Gaussian input before the existing
retained-bottom/top angular estimate. No kernel, Q amplitude, support,
contact assertion, AE-fiber transport or once-gain rate is assumed here.
A later source may have new ends from previous cuts: transporting these
to word-root ends and assigning Gaussian shares once are still separate
obligations. These local identities do not assert a whole-word rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92CanonicalCOriginalPartnerGaussian

open Classical MeasureTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputVolume
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open RawIncidence.OvSegment GeneralCutRaw GeneralCutLinePath GeneralCutInheritedEnds
open GeneralCutStarData GeneralCutPhaseEmbedding
open ActualNormalCNativeState ActualNormalCPhaseSplit ActualNormalCFixedReadback
open ActualNativeFreeSpine
open scoped BigOperators

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => Finset.univ.erase site
local notation "Whole" => MoleculeData.incidence (generalCutData source wf S)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

private theorem original_free_port_phase
    {d : ℕ} (port : (Fixed).Port) (original : (M).Port)
    (samePort : (generalCutOutputPortEquiv source wf S false port).val = original)
    (free : (M).edgeForm ((M).portEdge original) = .nonemptyEnd .free)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed)) :
    (recoverOriginalCutPair source wf S d (state, child)).1 ((M).portEdge original) =
      child.1 ((Fixed).portEdge port) := by
  let r := generalCutOutputRealization source wf S false
  have mapped := r.portEdge_map (r.portEquiv.symm port)
  rw [r.portEquiv.apply_symm_apply] at mapped
  have edgeRead := (congrArg (fun edge => (r.edgeEquiv.symm edge).val) mapped).trans
    (congrArg Subtype.val (r.edgeEquiv.symm_apply_apply (r.portEquiv.symm port).edge))
  change (generalCutOutputEdgeEquiv source wf S false ((Fixed).portEdge port)).val =
    (Whole).portEdge (generalCutOutputPortEquiv source wf S false port).val at edgeRead
  rw [samePort] at edgeRead
  let endEdge : ↥(M).endEdges :=
    ⟨(M).portEdge original, ((M).mem_endEdges _).mpr (Or.inl free)⟩
  let untouched := generalCutEndUntouched wf.linePathWellFormed S endEdge
  have nonfixed : (M).edgeForm untouched.val ≠ .nonemptyEnd .fixed := by
    change (M).edgeForm ((M).portEdge original) ≠ .nonemptyEnd .fixed
    rw [free]
    intro impossible
    cases impossible
  let named := generalCutStarNamedEquiv wf.linePathWellFormed wf.parentAcyclic S
    ⟨Sum.inl untouched, nonfixed⟩
  have wholeEdge : (Whole).portEdge original = named.val := by
    change (generalCutRaw wf.linePathWellFormed wf.parentAcyclic S).portEdge original =
      generalCutEdgeNaming wf.linePathWellFormed wf.parentAcyclic S (Sum.inl untouched)
    exact generalCutRaw_portEdge_untouched wf.linePathWellFormed wf.parentAcyclic S
      original untouched.property
  have star : (Fixed).portEdge port ∈ (Fixed).starEdges := by
    rw [generalCutOutputEdgeEquiv_star_iff source wf S false]
    rw [edgeRead, wholeEdge]
    exact named.property
  let edge : Definition73StarEdge (Fixed) := ⟨(Fixed).portEdge port, star⟩
  have sameStar : generalCutOutputStarSumEquiv source wf S (Sum.inr edge) = named := by
    apply Subtype.ext
    exact (generalCutOutputStarSumEquiv_inr_val source wf S edge).trans
      (edgeRead.trans wholeEdge)
  have label : (generalCutOutputOriginalStarSumEquiv source wf S (Sum.inr edge)).val =
      (M).portEdge original := by
    change (generalCutStarEdgeEquiv wf.linePathWellFormed wf.parentAcyclic S
      (generalCutOutputStarSumEquiv source wf S (Sum.inr edge))).val = _
    rw [sameStar]
    exact generalCutStarEdgeEquiv_untouched wf.linePathWellFormed wf.parentAcyclic S
      untouched nonfixed
  have recovered := recoverOriginalCutPair_fixed_star source wf S (state, child) edge
  rw [label] at recovered
  exact recovered

private theorem native_bottom_partner_port
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) (atom : (Fixed).Atom) :
    (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape (canonicalFamily wf) atom).bottomSecond).val =
      (sitePresentation source wf site full kind shape).bottomSecond := by
  let P := ActualNormalCBottomAngular.chosenPresentations source wf site full kind shape
    (canonicalFamily wf)
  let original := (generalCutOutputAtomEquiv source wf S false atom).val
  have direct := (generalCutOutputRealization source wf S false).targetAtomBranchPresentation_source_direct
    (GeneralCutOriginalFactors.generalCutOriginalBranchPresentation wf.linePathWellFormed
      wf.parentAcyclic S (P original))
  have read := direct.2.1
  change (generalCutOutputPortEquiv source wf S false
    (nativePresentations source wf site full kind shape (canonicalFamily wf) atom).bottomSecond).val =
    (P original).bottomSecond at read
  have atSite := congrArg (fun a : (M).Atom => (P a).bottomSecond)
    (fixedAtom_original source wf site atom)
  exact read.trans (atSite.trans (congrArg RawIncidence.Definition73AtomBranchPresentation.bottomSecond
    (ActualNormalCBottomAngular.chosenPresentations_site source wf site full kind shape
      (canonicalFamily wf))))

private theorem native_top_partner_port
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) (atom : (Fixed).Atom) :
    (generalCutOutputPortEquiv source wf S false
      (nativePresentations source wf site full kind shape (canonicalFamily wf) atom).topSecond).val =
      (sitePresentation source wf site full kind shape).topSecond := by
  let P := ActualNormalCBottomAngular.chosenPresentations source wf site full kind shape
    (canonicalFamily wf)
  let original := (generalCutOutputAtomEquiv source wf S false atom).val
  have direct := (generalCutOutputRealization source wf S false).targetAtomBranchPresentation_source_direct
    (GeneralCutOriginalFactors.generalCutOriginalBranchPresentation wf.linePathWellFormed
      wf.parentAcyclic S (P original))
  have read := direct.2.2.2
  change (generalCutOutputPortEquiv source wf S false
    (nativePresentations source wf site full kind shape (canonicalFamily wf) atom).topSecond).val =
    (P original).topSecond at read
  have atSite := congrArg (fun a : (M).Atom => (P a).topSecond)
    (fixedAtom_original source wf site atom)
  exact read.trans (atSite.trans (congrArg RawIncidence.Definition73AtomBranchPresentation.topSecond
    (ActualNormalCBottomAngular.chosenPresentations_site source wf site full kind shape
      (canonicalFamily wf))))

/-- The canonical retained-bottom partner is its literal original free
end, with the same complete phase at EVERY output pair. -/
theorem canonical_bottom_partner_original_free_end
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (atom : (Fixed).Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed)) :
    (M).edgeForm ((M).portEdge (sitePresentation source wf site full kind shape).bottomSecond) =
        .nonemptyEnd .free ∧
      (recoverOriginalCutPair source wf S d (state, child)).1
          ((M).portEdge (sitePresentation source wf site full kind shape).bottomSecond) =
        child.1 ((nativePresentations source wf site full kind shape
          (canonicalFamily wf) atom).bottomEdgeAtSlot 1) := by
  have free := (lineSumEquiv_spec source wf site full kind shape).2.2.1
  refine ⟨free, ?_⟩
  simpa only [RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot_one] using
    original_free_port_phase source wf site
      (nativePresentations source wf site full kind shape (canonicalFamily wf) atom).bottomSecond
      (sitePresentation source wf site full kind shape).bottomSecond
      (native_bottom_partner_port source wf site full kind shape atom) free state child

/-- The canonical retained-top partner reads the SAME original free end
and phase; signed time, original labels and the native family are untouched. -/
theorem canonical_top_partner_original_free_end
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (atom : (Fixed).Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed)) :
    (M).edgeForm ((M).portEdge (sitePresentation source wf site full kind shape).topSecond) =
        .nonemptyEnd .free ∧
      (recoverOriginalCutPair source wf S d (state, child)).1
          ((M).portEdge (sitePresentation source wf site full kind shape).topSecond) =
        child.1 ((nativePresentations source wf site full kind shape
          (canonicalFamily wf) atom).topEdgeAtSlot 1) := by
  have free := (lineSumEquiv_spec source wf site full kind shape).2.2.2.1
  refine ⟨free, ?_⟩
  simpa only [RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot_one] using
    original_free_port_phase source wf site
      (nativePresentations source wf site full kind shape (canonicalFamily wf) atom).topSecond
      (sitePresentation source wf site full kind shape).topSecond
      (native_top_partner_port source wf site full kind shape atom) free state child

private theorem end_gaussian_le_at_free_edge {d : ℕ}
    (raw : Definition73AllEdgeRealAssociatedVariables d (M))
    (edge : (M).Edge) (free : (M).edgeForm edge = .nonemptyEnd .free)
    (gamma : ℝ) (nonnegative : 0 ≤ gamma) :
    Real.exp (-gamma * ∑ e ∈ (M).endEdges, ‖(raw.1 e).2‖ ^ 2) ≤
      Real.exp (-gamma * ‖(raw.1 edge).2‖ ^ 2) := by
  have member : edge ∈ (M).endEdges := ((M).mem_endEdges edge).mpr (Or.inl free)
  have energy : ‖(raw.1 edge).2‖ ^ 2 ≤
      ∑ e ∈ (M).endEdges, ‖(raw.1 e).2‖ ^ 2 :=
    Finset.single_le_sum (fun e _ => sq_nonneg ‖(raw.1 e).2‖) member
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left energy (neg_nonpos.mpr nonnegative))

/-- This source's ORIGINAL end Gaussian bounds the SAME canonical bottom
partner Gaussian, retaining gamma exactly and the correlated output pair. -/
theorem canonical_bottom_original_end_gaussian_le_partner
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (atom : (Fixed).Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed))
    (gamma : ℝ) (nonnegative : 0 ≤ gamma) :
    Real.exp (-gamma * ∑ edge ∈ (M).endEdges,
      ‖((recoverOriginalCutPair source wf S d (state, child)).1 edge).2‖ ^ 2) ≤
      Real.exp (-gamma * ‖(child.1 ((nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).bottomEdgeAtSlot 1)).2‖ ^ 2) := by
  obtain ⟨free, phase⟩ := canonical_bottom_partner_original_free_end source wf site
    full kind shape atom state child
  have bound := end_gaussian_le_at_free_edge source
    (recoverOriginalCutPair source wf S d (state, child))
    ((M).portEdge (sitePresentation source wf site full kind shape).bottomSecond)
    free gamma nonnegative
  rw [phase] at bound
  exact bound

/-- The SAME current source and retained top partner receive the literal
original end Gaussian, with no rate or Q amplitude supplied as an input. -/
theorem canonical_top_original_end_gaussian_le_partner
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ)
    {d : ℕ} (atom : (Fixed).Atom)
    (state : Definition73AllEdgeRealAssociatedVariables d (Free))
    (child : Definition73AllEdgeRealAssociatedVariables d (Fixed))
    (gamma : ℝ) (nonnegative : 0 ≤ gamma) :
    Real.exp (-gamma * ∑ edge ∈ (M).endEdges,
      ‖((recoverOriginalCutPair source wf S d (state, child)).1 edge).2‖ ^ 2) ≤
      Real.exp (-gamma * ‖(child.1 ((nativePresentations source wf site full kind shape
        (canonicalFamily wf) atom).topEdgeAtSlot 1)).2‖ ^ 2) := by
  obtain ⟨free, phase⟩ := canonical_top_partner_original_free_end source wf site
    full kind shape atom state child
  have bound := end_gaussian_le_at_free_edge source
    (recoverOriginalCutPair source wf S d (state, child))
    ((M).portEdge (sitePresentation source wf site full kind shape).topSecond)
    free gamma nonnegative
  rw [phase] at bound
  exact bound

end

end Boltzmann.Estimates.Section92CanonicalCOriginalPartnerGaussian
