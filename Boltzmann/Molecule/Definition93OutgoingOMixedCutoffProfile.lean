module

public import Boltzmann.Molecule.Definition93OutgoingOMixedOriginalMiddleLift
public import Boltzmann.Molecule.Definition73OriginalRawAtomAbsoluteIntegral
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# Equality-cutoff signed profile for the original mixed-fixed outgoing slice

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79.

The supplied phase pair is retained by the literal C1053 original-middle
lift. The SAME original real test is integrated against the actual raw G
kernel, with only the equality cutoff free.bottom0 = boundary.1. No original
FixedBottomPhase tuple or all-bottom fixed-end shape is introduced.

The measurable profile has the genuine coefficient-one pointwise bound.
Its exact absolute identity comes from the actual zero-or-unit-Dirac G law,
not from interchanging absolute value with integration for arbitrary kernels.
Nonzero support supplies the literal first-phase equality and a nonzero
absolute original fiber for a later single-witness support argument.

The cutoff is removed only AE under the ACTUAL free retained-bottom kernel,
using its own fixed-bottom readback and the derived mixed free fixed-end
singleton. Original Q, all original phases and signed clocks are unchanged.
No outer integrability, gain, source identification, physical indicator,
every-original-mixed-fiber equality or general Proposition 9.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedCutoffProfile

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingOMixedOriginalMiddleLift
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

section Profile

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (F G : data.incidence.Atom) (different : F ≠ G)
  (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (bond : data.incidence.Edge)
  (bondForm : data.incidence.edgeForm bond = .bond)
  (uniqueBond : ∀ edge : data.incidence.Edge,
    data.incidence.edgeForm edge = .bond → edge = bond)
  (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
  (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
  {N : RawIncidence} {d : ℕ} {freeAtom : N.Atom}
  (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
  (boundary : PhasePoint d × PhasePoint d) (epsilon : ℝ)
  (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)

/-- The actual original G signed fiber at the literal phase-pair lift,
cut off only by equality of the free first phase with the supplied first phase. -/
def signedProfile : Definition73AllEdgeRealAssociatedVariables d N → ℝ :=
  {state : Definition73AllEdgeRealAssociatedVariables d N |
    state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1}.indicator
    (fun state => ∫ original, Q original
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state))

/-- Measurability follows from the actual raw G kernel and the concrete
jointly measurable middle lift, without any supplied fiber-L1 premise. -/
theorem measurable_signedProfile (hQ : Measurable Q) :
    Measurable (signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q) := by
  have fiberMeasurable : Measurable
      (fun middle : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        ∫ original, Q original
          ∂(presentations G).definition73RawAtomStateKernel epsilon middle) :=
    (hQ.stronglyMeasurable.integral_kernel
      (κ := (presentations G).definition73RawAtomStateKernel epsilon)).measurable
  have sectionMeasurable : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d N => (boundary, state)) :=
    measurable_const.prodMk measurable_id
  have liftMeasurable :=
    (measurable_originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation).comp
      sectionMeasurable
  have innerMeasurable := fiberMeasurable.comp liftMeasurable
  have equalityMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1} :=
    measurableSet_eq_fun
      ((measurable_pi_apply (freePresentation.bottomEdgeAtSlot 0)).comp measurable_fst)
      measurable_const
  exact innerMeasurable.indicator equalityMeasurable

/-- The coefficient-one actual fiber bound survives the cutoff.
Nonnegativity of B is a consequence of the original pointwise bound. -/
theorem abs_signedProfile_le (hQ : Measurable Q) (B : ℝ)
    (bound : ∀ original, |Q original| ≤ B)
    (state : Definition73AllEdgeRealAssociatedVariables d N) :
    |signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q state| ≤ B := by
  let lift := originalMiddleLift data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
  by_cases member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1}
  · simp only [signedProfile, Set.indicator_of_mem member]
    exact (OriginalRawAtomFiberBound.integrable_and_abs_integral_le
      (presentations G) epsilon (lift state) Q hQ B bound).2
  · simp only [signedProfile, Set.indicator_of_notMem member, abs_zero]
    exact (abs_nonneg (Q (lift state))).trans (bound (lift state))

/-- Exact pointwise absolute-profile identity for the actual zero-or-unit
Dirac raw G fibers, not for an arbitrary measure. -/
theorem signedProfile_abs_eq_abs (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d N) :
    signedProfile data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon
        (fun original => |Q original|) state =
      |signedProfile data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q state| := by
  by_cases member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1}
  · simp only [signedProfile, Set.indicator_of_mem member]
    exact (OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      (presentations G) epsilon
      (originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state) Q hQ).2
  · simp only [signedProfile, Set.indicator_of_notMem member, abs_zero]

/-- Nonzero profile retains one literal first-phase equality and the SAME
nonzero signed and absolute original fibers for a later support witness. -/
theorem signedProfile_ne_zero_support (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d N)
    (nonzero : signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q state ≠ 0) :
    state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1 ∧
      (∫ original, Q original ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift data wellFormed F G different exhaustive presentations
          bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state)) ≠ 0 ∧
      (∫⁻ original, ENNReal.ofReal |Q original|
        ∂(presentations G).definition73RawAtomStateKernel epsilon
          (originalMiddleLift data wellFormed F G different exhaustive presentations
            bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state)) ≠ 0 := by
  let lift := originalMiddleLift data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary
  have member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1} := by
    by_contra absent
    exact nonzero (Set.indicator_of_notMem absent _)
  have innerNonzero : (∫ original, Q original
      ∂(presentations G).definition73RawAtomStateKernel epsilon (lift state)) ≠ 0 := by
    simpa only [signedProfile, Set.indicator_of_mem member] using nonzero
  obtain ⟨fiberIntegrable, absoluteIdentity⟩ :=
    OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      (presentations G) epsilon (lift state) Q hQ
  have absoluteENN : ENNReal.ofReal |∫ original, Q original
      ∂(presentations G).definition73RawAtomStateKernel epsilon (lift state)| =
      ∫⁻ original, ENNReal.ofReal |Q original|
        ∂(presentations G).definition73RawAtomStateKernel epsilon (lift state) := by
    rw [← absoluteIdentity]
    exact ofReal_integral_eq_lintegral_ofReal fiberIntegrable.abs
      (Filter.Eventually.of_forall (fun original => abs_nonneg (Q original)))
  refine ⟨member, innerNonzero, ?_⟩
  intro zeroAbsolute
  have nonpositive := ENNReal.ofReal_eq_zero.mp (absoluteENN.trans zeroAbsolute)
  exact innerNonzero (abs_eq_zero.mp (le_antisymm nonpositive (abs_nonneg _)))

end Profile

/-- Remove the cutoff only on the actual free retained-bottom source.
The exact absolute ENN profile follows from its original G fiber law;
no outer-volume integrability or original mixed-fiber identity is claimed. -/
theorem signedProfile_ae_eq_actualFree
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (boundary : PhasePoint d × PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) :
    let free := (generalCutOutputData data wellFormed {F} true).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let one := actual_output_atomCount data wellFormed F G different exhaustive true
    let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let freePresentation := freePresentations freeAtom
    let freeFixed : FixedBottomPhase d free := fun _ => boundary.1
    let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
    let profile := signedProfile data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q
    let fiber := fun state => (presentations G).definition73RawAtomStateKernel epsilon
      (originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state)
    profile =ᵐ[mu] (fun state => ∫ original, Q original ∂fiber state) ∧
      (fun state => ENNReal.ofReal |profile state|) =ᵐ[mu]
        (fun state => ∫⁻ original, ENNReal.ofReal |Q original| ∂fiber state) := by
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let freeWF := generalCutOutputData_wellFormed data wellFormed {F} true
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let freePresentation := freePresentations freeAtom
  let freeFixed : FixedBottomPhase d free := fun _ => boundary.1
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let profile := signedProfile data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty freePresentation boundary epsilon Q
  let fiber := fun state : Definition73AllEdgeRealAssociatedVariables d free =>
    (presentations G).definition73RawAtomStateKernel epsilon
      (originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state)
  have firstBottom := (actual_output_bottom_shape data wellFormed F G exhaustive noEmpty
    true freeAtom freePresentation (freePresentation.bottomEdgeAtSlot 0)).mpr (Or.inl rfl)
  have firstFixed := (free_output_fixed_iff_bottom_zero data wellFormed F G different
    presentations 1 fixed_shape freeAtom (freePresentation.bottomEdgeAtSlot 0)).mpr rfl
  let freeFirst : FixedBottomEdge free :=
    ⟨⟨freePresentation.bottomEdgeAtSlot 0, firstBottom⟩, firstFixed⟩
  have signedAE : profile =ᵐ[mu] (fun state => ∫ original, Q original ∂fiber state) := by
    filter_upwards [retainedFixedBottomKernel_ae_readback freeSchedule
      freeWF.linePathWellFormed freePresentations epsilon freeFixed] with state readback
    have firstRead := congrArg (fun phases : FixedBottomPhase d free => phases freeFirst) readback
    change state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1 at firstRead
    exact Set.indicator_of_mem
      (show state ∈ {state : Definition73AllEdgeRealAssociatedVariables d free |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = boundary.1} from firstRead) _
  change profile =ᵐ[mu] (fun state => ∫ original, Q original ∂fiber state) ∧
    (fun state => ENNReal.ofReal |profile state|) =ᵐ[mu]
      (fun state => ∫⁻ original, ENNReal.ofReal |Q original| ∂fiber state)
  refine ⟨signedAE, ?_⟩
  filter_upwards [signedAE] with state same
  rw [same]
  obtain ⟨fiberIntegrable, absoluteIdentity⟩ :=
    OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      (presentations G) epsilon
      (originalMiddleLift data wellFormed F G different exhaustive presentations
        bond bondForm uniqueBond secondBond noEmpty freePresentation boundary state) Q hQ
  rw [← absoluteIdentity]
  exact ofReal_integral_eq_lintegral_ofReal fiberIntegrable.abs
    (Filter.Eventually.of_forall (fun original => abs_nonneg (Q original)))

end

end Boltzmann.Molecule.OutgoingOMixedCutoffProfile
