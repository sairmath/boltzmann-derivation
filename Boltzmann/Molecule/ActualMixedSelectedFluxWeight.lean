module

public import Boltzmann.Molecule.ActualMixedSelectedTerminalMap
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.ComponentRestrictionContactCovariance
public import Boltzmann.Molecule.Definition814GeneralCutRegularContactSupport
public import Boltzmann.Molecule.Definition814GeneralCutRegularKernelReconstruction

/-!
# Actual selected incoming-flux products on the mixed C/O free spine

The weight reads the complete current original state. Each selected C or O
site contributes its canonical incoming flux, and every descent uses the
literal free-output reader. Kept C/O sites contribute no additional factor.
The geometric carrier is the existing selectedOriginalAtoms, not a new
matching record or a set defined by the desired analytic identity.

On original regular contact, general-cut and component covariance identify
the recursive weight with the finite product at those exact original atoms.
The OWN scheduled source supplies that contact event. There is no fullness,
dimension-positivity, radius-positivity, all-C, source-equality or angular-AE
premise, and no density division, kernel-mass normalization or mixed-trace
construction. This does not extend Selection to arbitrary cut trees.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedSelectedFluxWeight

open Classical MeasureTheory
open ActualProfileCutTree ActualNativeFreeSpine ActualMixedSelectedSpine
open ActualMixedSelectedTerminalMap ActualNativeKeptFreeReadback
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.Definition73AtomBranchPresentation
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The actual mixed weight: selected C/O heads use their original incoming
flux; all tails read the complete literal FREE output, including empty edges
and signed clocks. No angular choice or source law enters this definition. -/
def selectedFlux {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) : ℝ≥0∞ :=
  match selection with
  | .leaf _ _ => 1
  | .normalKeep deletion _ _ next =>
      selectedFlux next d epsilon
        (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state)
  | .normalSelect deletion _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 deletion.site.atom,
          (canonicalFamily deletion.sourceWellFormed deletion.site.atom).incomingPhasePair
            state.1) *
        selectedFlux next d epsilon
          (freeReader _ deletion.sourceWellFormed
            (Finset.univ.erase deletion.site.atom) d state)
  | .sameSideTwo deletion _ _ _ next =>
      selectedFlux next d epsilon
        (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state)
  | .mixedTwo deletion _ _ _ _ _ _ _ _ next =>
      selectedFlux next d epsilon
        (freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d state)
  | .collisionKeep wf site _ _ _ next =>
      selectedFlux next d epsilon (freeReader _ wf (Finset.univ.erase site) d state)
  | .collisionSelect wf site _ _ _ next =>
      definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily wf site).incomingPhasePair state.1) *
        selectedFlux next d epsilon (freeReader _ wf (Finset.univ.erase site) d state)

private theorem measurable_currentFlux (data : MoleculeData) (wf : data.WellFormed)
    (atom : data.incidence.Atom) (d : ℕ) (epsilon : ℝ) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      definition73IncomingFlux epsilon
        (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1)) := by
  have measurableFlux : Measurable (definition73IncomingFlux (d := d) epsilon) := by
    unfold definition73IncomingFlux HardSphere.collisionCoefficient definition73ContactNormal
    fun_prop
  exact measurableFlux.comp
    (((measurable_pi_apply atom).comp measurable_snd).prodMk
      ((canonicalFamily wf atom).measurable_incomingPhasePair.comp measurable_fst))

/-- Measurability on the complete current original carrier, without any
contact, fullness or positivity condition. -/
theorem measurable_selectedFlux {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    Measurable (selectedFlux selection d epsilon) := by
  induction selection with
  | leaf _ _ => exact measurable_const
  | normalKeep deletion shape free next ih =>
      exact ih.comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | normalSelect deletion shape free next ih =>
      exact (measurable_currentFlux _ deletion.sourceWellFormed
        deletion.site.atom d epsilon).mul
        (ih.comp (measurable_freeReader _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d))
  | sameSideTwo deletion shape sameSide free next ih =>
      exact ih.comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      exact ih.comp (measurable_freeReader _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d)
  | collisionKeep wf site kind shape free next ih =>
      exact ih.comp (measurable_freeReader _ wf (Finset.univ.erase site) d)
  | collisionSelect wf site kind shape free next ih =>
      exact (measurable_currentFlux _ wf site d epsilon).mul
        (ih.comp (measurable_freeReader _ wf (Finset.univ.erase site) d))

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
        definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl
    (fun atom _ => freeReader_flux data wf selection d epsilon state regular atom)

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- The recursive mixed weight is the finite product on the EXISTING exact
selected original-atom set. Original regular contact is the only state
condition; C and O use the same canonical incoming-flux convention. -/
theorem selectedFlux_eq_original_product_of_regular
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ (state : Definition73AllEdgeRealAssociatedVariables d data.incidence),
      (∀ atom, state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon) →
      selectedFlux selection d epsilon state =
        ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) := by
  induction selection with
  | leaf _ _ =>
      intro state _regular
      simp only [selectedFlux, selectedOriginalAtoms, Finset.prod_empty]
  | normalKeep deletion shape free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))
  | normalSelect deletion shape free next ih =>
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
  | sameSideTwo deletion shape sameSide free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) d epsilon state regular)).trans
        (freeReader_flux_product _ deletion.sourceWellFormed
          (Finset.univ.erase deletion.site.atom) d epsilon state regular (selectedOriginalAtoms next))
  | collisionKeep wf site kind shape free next ih =>
      intro state regular
      exact (ih _ (freeReader_regular _ wf (Finset.univ.erase site) d epsilon state regular)).trans
        (freeReader_flux_product _ wf (Finset.univ.erase site) d epsilon state regular
          (selectedOriginalAtoms next))
  | collisionSelect wf site kind shape free next ih =>
      intro state regular
      change definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily wf site).incomingPhasePair state.1) *
        selectedFlux next d epsilon (freeReader _ wf (Finset.univ.erase site) d state) =
        ∏ atom ∈ insert site ((selectedOriginalAtoms next).map
          (freeAtomEmbedding _ wf (Finset.univ.erase site))),
          definition73IncomingFlux epsilon
            (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1)
      rw [Finset.prod_insert (site_not_mem_freeMap _ wf site _)]
      apply congrArg (fun value : ℝ≥0∞ => definition73IncomingFlux epsilon
        (state.2 site, (canonicalFamily wf site).incomingPhasePair state.1) * value)
      exact (ih _ (freeReader_regular _ wf (Finset.univ.erase site) d epsilon state regular)).trans
        (freeReader_flux_product _ wf (Finset.univ.erase site) d epsilon state regular
          (selectedOriginalAtoms next))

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

/-- The same product for any genuine original presentation family; a
simultaneous branch swap preserves the flux, not the ordered phase pair. -/
theorem selectedFlux_eq_original_product_of_regular_presentations
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    selectedFlux selection d epsilon state =
      ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
        (state.2 atom, (presentations atom).incomingPhasePair state.1) := by
  have canonicalRegular : ∀ atom,
      state ∈ (canonicalFamily wf atom).definition73RegularContactStateSet epsilon := by
    intro atom
    rw [definition73RegularContactStateSet_eq_of_presentation wf.linePathWellFormed
      (canonicalFamily wf atom) (presentations atom) epsilon]
    exact regular atom
  rw [selectedFlux_eq_original_product_of_regular selection d epsilon state canonicalRegular]
  exact Finset.prod_congr rfl (fun atom _ => incomingFlux_eq_of_presentation wf.linePathWellFormed
    (canonicalFamily wf atom) (presentations atom) epsilon state)

/-- The genuine scheduled original source supplies regular contact, with
its own schedule/presentation and the exact existing selected atom set. -/
theorem ae_scheduledRegularJointMeasure_selectedFlux_eq_original_product
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      selectedFlux selection d epsilon state =
        ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
          (state.2 atom, (presentations atom).incomingPhasePair state.1) := by
  filter_upwards [schedule.ae_definition73ScheduledRegularJointMeasure_contact
    wf.linePathWellFormed presentations epsilon] with state regular
  exact selectedFlux_eq_original_product_of_regular_presentations
    selection d epsilon presentations state regular

/-- In particular, the independently defined actualSource used by the mixed
recurrence has this exact original product almost everywhere. No public
source identity, alternative measure or angular null-set transfer is used. -/
theorem ae_actualSource_selectedFlux_eq_original_product
    (selection : Selection tree) (d : ℕ) (epsilon : ℝ) :
    ∀ᵐ state ∂actualSource data wf d epsilon,
      selectedFlux selection d epsilon state =
        ∏ atom ∈ selectedOriginalAtoms selection, definition73IncomingFlux epsilon
          (state.2 atom, (canonicalFamily wf atom).incomingPhasePair state.1) :=
  ae_scheduledRegularJointMeasure_selectedFlux_eq_original_product
    selection d epsilon (canonicalSchedule wf) (canonicalFamily wf)

end

end Boltzmann.Molecule.ActualMixedSelectedFluxWeight
