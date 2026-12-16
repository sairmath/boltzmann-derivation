module

public import Boltzmann.Molecule.ActualSelectedSpineFluxWeight
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction

/-!
# The selected spine product is a product at the actual original atoms

Every descent uses the literal free-output atom decoder. Its image excludes
the current removed site, so selected sites occur exactly once. Actual
regular contact supplies the affected-bond diagonal and the contact of the
complete free reader. Existing flux pullback covariance then identifies
each child factor with its original factor, including independently chosen
branch presentations, both serial branches and the unchanged signed clock.

This pointwise result adds no fullness, positive-dimension, positive-radius,
source-equality or matching assumption. The source corollary uses the OWN
scheduled regular contact measure. No bond bijection, terminal redesign,
Gaussian reproof, density deweighting or full mixed-tree claim occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualSelectedSpineOriginalFlux

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualSelectedFreeSpineAngular
open ActualSelectedSpineFluxWeight ActualNativeKeptFreeReadback
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

private def freeAtomEmbedding (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    (generalCutOutputData data wf selection true).incidence.Atom ↪ data.incidence.Atom where
  toFun atom := (generalCutOutputAtomEquiv data wf selection true atom).val
  inj' _ _ same := (generalCutOutputAtomEquiv data wf selection true).injective
    (Subtype.ext same)

private theorem site_not_mem_freeMap (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom)
    (atoms : Finset (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Atom) :
    site ∉ atoms.map (freeAtomEmbedding data wf (Finset.univ.erase site)) := by
  intro member
  obtain ⟨atom, _member, same⟩ := Finset.mem_map.mp member
  have included := of_decide_eq_true
    (generalCutOutputAtomEquiv data wf (Finset.univ.erase site) true atom).property
  exact (Finset.mem_erase.mp included).1 same

/-- The literal original atoms selected by this Mask. Kept nodes only
transport the tail selection; selected heads insert their actual site. -/
def selectedOriginalAtoms {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} {spine : FreeSpine tree} (mask : Mask spine) :
    Finset data.incidence.Atom :=
  match mask with
  | .leaf _ _ => ∅
  | .normalKeep deletion _ _ _ next =>
      (selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))
  | .normalSelect deletion _ _ _ next =>
      insert deletion.site.atom ((selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom)))
  | .sameSideTwo deletion _ _ _ _ next =>
      (selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))
  | .mixedTwo deletion _ _ _ _ _ _ _ _ _ next =>
      (selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
  {spine : FreeSpine tree}

/-- Every selected occurrence is a distinct original atom. -/
theorem selectedOriginalAtoms_card (mask : Mask spine) :
    (selectedOriginalAtoms mask).card = selectedCount mask := by
  induction mask with
  | leaf _ _ => rfl
  | normalKeep deletion shape free rest next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih
  | normalSelect deletion shape free rest next ih =>
      change (insert deletion.site.atom ((selectedOriginalAtoms next).map
        (freeAtomEmbedding _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom)))).card = selectedCount next + 1
      rw [Finset.card_insert_of_notMem
        (site_not_mem_freeMap _ deletion.sourceWellFormed deletion.site.atom _),
        Finset.card_map, ih]
  | sameSideTwo deletion shape sameSide free rest next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      simpa only [selectedOriginalAtoms, selectedCount, Finset.card_map] using ih

private theorem freeReader_regular (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, freeReader data wf selection d state ∈
      (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom).definition73RegularContactStateSet
        epsilon := by
  intro atom
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection (canonicalFamily wf)
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection true
  have contact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic selection d (canonicalFamily wf) epsilon state regular
  exact (restriction.definition73RegularContactStateSet_pullback_iff
    (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom)
    (whole (restriction.atomEquiv.symm atom).val) wholeState epsilon).mpr (contact _)

private theorem freeReader_flux (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atom : (generalCutOutputData data wf selection true).incidence.Atom) :
    definition73IncomingFlux epsilon
      ((freeReader data wf selection d state).2 atom,
        (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom).incomingPhasePair
          (freeReader data wf selection d state).1) =
      definition73IncomingFlux epsilon
        (state.2 (freeAtomEmbedding data wf selection atom),
          (canonicalFamily wf (freeAtomEmbedding data wf selection atom)).incomingPhasePair state.1) := by
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection (canonicalFamily wf)
  let wholeState := generalCutOriginalState wf.linePathWellFormed
    wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection true
  have pulled := restriction.definition73IncomingFlux_pullback
    (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom)
    (whole (restriction.atomEquiv.symm atom).val) wholeState epsilon
  have original := generalCutOriginal_incomingFlux wf.linePathWellFormed wf.parentAcyclic
    selection (canonicalFamily wf) epsilon state
    (originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed selection d
      (canonicalFamily wf) epsilon state regular)
    (freeAtomEmbedding data wf selection atom)
  exact pulled.trans original

private theorem freeReader_flux_product (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon)
    (atoms : Finset (generalCutOutputData data wf selection true).incidence.Atom) :
    (∏ atom ∈ atoms, definition73IncomingFlux epsilon
      ((freeReader data wf selection d state).2 atom,
        (canonicalFamily (generalCutOutputData_wellFormed data wf selection true) atom).incomingPhasePair
          (freeReader data wf selection d state).1)) =
      ∏ atom ∈ atoms.map (freeAtomEmbedding data wf selection),
        definition73IncomingFlux epsilon (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun atom _ => freeReader_flux data wf selection d epsilon state regular atom)

/-- The recursive selected weight is precisely the product of fluxes at
the distinct original selected atoms on actual regular contact. Dimensions,
real radii, complete raw clocks and empty carriers are unchanged. -/
theorem selectedFlux_eq_original_product_of_regular (mask : Mask spine) (d : ℕ) (epsilon : ℝ) :
    ∀ (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) →
      selectedFlux mask d epsilon state =
        ∏ atom ∈ selectedOriginalAtoms mask, definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  induction mask with
  | leaf _ _ =>
      intro state _regular
      simp only [selectedFlux, selectedOriginalAtoms, Finset.prod_empty]
  | normalKeep deletion shape free rest next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))
  | normalSelect deletion shape free rest next ih =>
      intro state regular
      change definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair state.1) *
        selectedFlux next d epsilon (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state) =
        ∏ atom ∈ insert deletion.site.atom ((selectedOriginalAtoms next).map
          (freeAtomEmbedding _ deletion.sourceWellFormed (Finset.univ.erase deletion.site.atom))),
          definition73IncomingFlux epsilon
            (state.2 atom, (canonicalFamily deletion.sourceWellFormed atom).incomingPhasePair state.1)
      rw [Finset.prod_insert
        (site_not_mem_freeMap _ deletion.sourceWellFormed deletion.site.atom _)]
      apply congrArg (fun value : ℝ≥0∞ => definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair state.1) * value)
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))
  | sameSideTwo deletion shape sameSide free rest next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed
      free rest next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))

private theorem incomingFlux_eq_of_presentation {M : RawIncidence} {d : ℕ}
    (hpath : M.LinePathWellFormed) {atom : M.Atom}
    (first second : M.Definition73AtomBranchPresentation atom) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition73IncomingFlux epsilon (state.2 atom, first.incomingPhasePair state.1) =
      definition73IncomingFlux epsilon (state.2 atom, second.incomingPhasePair state.1) := by
  rcases direct_or_simultaneouslySwapped hpath first second with direct | swapped
  · rw [incomingPhasePair_eq_of_direct direct state.1]
  · rw [incomingPhasePair_eq_swap_of_simultaneouslySwapped swapped state.1]
    exact definition73IncomingFlux_branchSwap epsilon (state.2 atom, second.incomingPhasePair state.1)

/-- The original product can use any genuine presentation family; no
ordered-pair equality is asserted in the simultaneously swapped case. -/
theorem selectedFlux_eq_original_product_of_regular_presentations
    (mask : Mask spine) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    selectedFlux mask d epsilon state =
      ∏ atom ∈ selectedOriginalAtoms mask, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1) := by
  have canonicalRegular : ∀ atom,
      state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon := by
    intro atom
    rw [definition73RegularContactStateSet_eq_of_presentation wf.linePathWellFormed
      (canonicalFamily wf atom) (presentations atom) epsilon]
    exact regular atom
  rw [selectedFlux_eq_original_product_of_regular mask d epsilon state canonicalRegular]
  exact Finset.prod_congr rfl (fun atom _ => incomingFlux_eq_of_presentation wf.linePathWellFormed
    (canonicalFamily wf atom) (presentations atom) epsilon state)

/-- The actual original scheduled source supplies the contact premise.
The selected original carrier is chosen solely from the Mask before all
analytic parameters, and the family and schedule remain arbitrary. -/
theorem ae_scheduledRegularJointMeasure_selectedFlux_eq_original_product
    (mask : Mask spine) (d : ℕ) (epsilon : ℝ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      selectedFlux mask d epsilon state =
        ∏ atom ∈ selectedOriginalAtoms mask, definition73IncomingFlux epsilon
          (state.2 atom, (presentations atom).incomingPhasePair state.1) := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wf.linePathWellFormed presentations epsilon] with state regular
  exact selectedFlux_eq_original_product_of_regular_presentations mask d epsilon presentations state regular

end

end Boltzmann.Molecule.ActualSelectedSpineOriginalFlux
