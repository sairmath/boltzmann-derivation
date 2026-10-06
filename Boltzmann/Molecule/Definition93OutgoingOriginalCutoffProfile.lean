module

public import Boltzmann.Molecule.Definition93OutgoingOriginalMiddleLift
public import Boltzmann.Molecule.Definition73OriginalRawAtomAbsoluteIntegral
public import Boltzmann.Molecule.Definition93OutgoingTwoAtomBottomCarriers
public import Boltzmann.Molecule.Definition814TerminalCutSchedule

/-!
# Literal equality-cutoff profile for the outgoing original source

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79. The real test remains on the ORIGINAL complete raw
state. Its actual G fiber is evaluated at the original middle lift; the
only cutoff requires the actual free first phase to equal the supplied
original fixed first phase.

Measurability and the genuine coefficient-one bound follow from existing
raw kernel theorems. The exact absolute-profile equality uses the ACTUAL
zero-or-unit-Dirac G law, not a general interchange of abs and integral.
A nonzero profile provides the literal equality and a nonzero absolute
ENNReal fiber for the separate one-witness contact support theorem.

On the actual free retained-bottom source the cutoff is removed only by
that kernel's proved fixed-bottom readback. No ambient AE is restricted to
a singular measure. Every original fixed tuple, ordered phase and signed
clock remains in the lift and original Q. No whole original-source L1,
analytic gain, normalization, physical indicator or P9.3 closure is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalCutoffProfile

open Classical MeasureTheory
open RetainedFixedBottomDisintegration OutgoingOriginalMiddleLift
open OutgoingTwoAtomBottomCarriers OrientedTwoAtomCutCarriers OutgoingActualFreeFixedEnd
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

section Profile

variable {M N : RawIncidence} {d : ℕ} {F G : M.Atom} {freeAtom : N.Atom}
  (originalF : M.Definition73AtomBranchPresentation F)
  (originalG : M.Definition73AtomBranchPresentation G)
  (freePresentation : N.Definition73AtomBranchPresentation freeAtom)
  (originalFixed : FixedBottomPhase d M) (originalFirst : FixedBottomEdge M)
  (epsilon : ℝ) (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)

/-- The SAME original signed test, integrated against its actual original
G fiber after the literal middle lift, with only a first-phase equality cutoff. -/
def signedProfile : Definition73AllEdgeRealAssociatedVariables d N → ℝ :=
  {state : Definition73AllEdgeRealAssociatedVariables d N |
    state.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed originalFirst}.indicator
    (fun state => ∫ original, Q original
      ∂originalG.definition73RawAtomStateKernel epsilon
        (originalMiddleLift originalF freePresentation originalFixed state))

/-- Joint raw-kernel measurability and the measurable equality set give the
profile's measurability without any supplied fiber integrability premise. -/
theorem measurable_signedProfile (hQ : Measurable Q) :
    Measurable (signedProfile originalF originalG freePresentation
      originalFixed originalFirst epsilon Q) := by
  have fiberMeasurable : Measurable
      (fun middle : Definition73AllEdgeRealAssociatedVariables d M =>
        ∫ original, Q original ∂originalG.definition73RawAtomStateKernel epsilon middle) :=
    (hQ.stronglyMeasurable.integral_kernel
      (κ := originalG.definition73RawAtomStateKernel epsilon)).measurable
  have innerMeasurable := fiberMeasurable.comp
    (measurable_originalMiddleLift originalF freePresentation originalFixed)
  have equalityMeasurable : MeasurableSet
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed originalFirst} :=
    measurableSet_eq_fun
      ((measurable_pi_apply (freePresentation.bottomEdgeAtSlot 0)).comp measurable_fst)
      measurable_const
  exact innerMeasurable.indicator equalityMeasurable

/-- The actual fiber bound survives the cutoff with coefficient one.
Nonnegativity of B is derived from the original pointwise bound. -/
theorem abs_signedProfile_le (hQ : Measurable Q) (B : ℝ)
    (bound : ∀ original, |Q original| ≤ B)
    (state : Definition73AllEdgeRealAssociatedVariables d N) :
    |signedProfile originalF originalG freePresentation
      originalFixed originalFirst epsilon Q state| ≤ B := by
  by_cases member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed originalFirst}
  · simp only [signedProfile, Set.indicator_of_mem member]
    exact (OriginalRawAtomFiberBound.integrable_and_abs_integral_le
      originalG epsilon (originalMiddleLift originalF freePresentation originalFixed state)
      Q hQ B bound).2
  · simp only [signedProfile, Set.indicator_of_notMem member, abs_zero]
    exact (abs_nonneg (Q (originalMiddleLift originalF freePresentation originalFixed state))).trans
      (bound (originalMiddleLift originalF freePresentation originalFixed state))

/-- Exact pointwise absolute-profile identity, special to the proved
zero-or-unit-Dirac original G fibers. This is not a general kernel identity. -/
theorem signedProfile_abs_eq_abs (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d N) :
    signedProfile originalF originalG freePresentation originalFixed originalFirst epsilon
        (fun original => |Q original|) state =
      |signedProfile originalF originalG freePresentation
        originalFixed originalFirst epsilon Q state| := by
  by_cases member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed originalFirst}
  · simp only [signedProfile, Set.indicator_of_mem member]
    exact (OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      originalG epsilon (originalMiddleLift originalF freePresentation originalFixed state)
      Q hQ).2
  · simp only [signedProfile, Set.indicator_of_notMem member, abs_zero]

/-- Nonzero cutoff support gives the actual first-phase equality and a
nonzero absolute ORIGINAL fiber, preserving one input for the contact witness. -/
theorem signedProfile_ne_zero_support (hQ : Measurable Q)
    (state : Definition73AllEdgeRealAssociatedVariables d N)
    (nonzero : signedProfile originalF originalG freePresentation
      originalFixed originalFirst epsilon Q state ≠ 0) :
    state.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed originalFirst ∧
      (∫ original, Q original ∂originalG.definition73RawAtomStateKernel epsilon
        (originalMiddleLift originalF freePresentation originalFixed state)) ≠ 0 ∧
      (∫⁻ original, ENNReal.ofReal |Q original|
        ∂originalG.definition73RawAtomStateKernel epsilon
          (originalMiddleLift originalF freePresentation originalFixed state)) ≠ 0 := by
  have member : state ∈
      {state : Definition73AllEdgeRealAssociatedVariables d N |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = originalFixed originalFirst} := by
    by_contra absent
    exact nonzero (Set.indicator_of_notMem absent _)
  have innerNonzero : (∫ original, Q original
      ∂originalG.definition73RawAtomStateKernel epsilon
        (originalMiddleLift originalF freePresentation originalFixed state)) ≠ 0 := by
    simpa only [signedProfile, Set.indicator_of_mem member] using nonzero
  obtain ⟨fiberIntegrable, absoluteIdentity⟩ :=
    OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      originalG epsilon (originalMiddleLift originalF freePresentation originalFixed state)
      Q hQ
  have absoluteENN : ENNReal.ofReal |∫ original, Q original
      ∂originalG.definition73RawAtomStateKernel epsilon
        (originalMiddleLift originalF freePresentation originalFixed state)| =
      ∫⁻ original, ENNReal.ofReal |Q original|
        ∂originalG.definition73RawAtomStateKernel epsilon
          (originalMiddleLift originalF freePresentation originalFixed state) := by
    rw [← absoluteIdentity]
    exact ofReal_integral_eq_lintegral_ofReal fiberIntegrable.abs
      (Filter.Eventually.of_forall (fun original => abs_nonneg (Q original)))
  refine ⟨member, innerNonzero, ?_⟩
  intro zeroAbsolute
  have nonpositive := ENNReal.ofReal_eq_zero.mp (absoluteENN.trans zeroAbsolute)
  exact innerNonzero (abs_eq_zero.mp (le_antisymm nonpositive (abs_nonneg _)))

end Profile

/-- The cutoff is invisible only on the ACTUAL free retained-bottom source.
The second identity identifies its absolute lower-integral profile by the
actual zero/unit-Dirac G law; no outer integrability conclusion is asserted. -/
theorem signedProfile_ae_eq_actualFree
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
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
    let first : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations F).bottomEdgeAtSlot 0,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let freeFixed : FixedBottomPhase d free := fun _ => fixed first
    let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
    let profile := signedProfile (presentations F) (presentations G) freePresentation
      fixed first epsilon Q
    let fiber := fun state => (presentations G).definition73RawAtomStateKernel epsilon
      (originalMiddleLift (presentations F) freePresentation fixed state)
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
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let freeFixed : FixedBottomPhase d free := fun _ => fixed first
  let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  let profile := signedProfile (presentations F) (presentations G) freePresentation
    fixed first epsilon Q
  let fiber := fun state : Definition73AllEdgeRealAssociatedVariables d free =>
    (presentations G).definition73RawAtomStateKernel epsilon
      (originalMiddleLift (presentations F) freePresentation fixed state)
  have firstBottom := (actual_output_bottom_shape data wellFormed F G exhaustive noEmpty
    true freeAtom freePresentation (freePresentation.bottomEdgeAtSlot 0)).mpr (Or.inl rfl)
  have firstFixed := (free_output_fixed_iff_bottom_zero data wellFormed F G different
    presentations fixed_shape freeAtom (freePresentation.bottomEdgeAtSlot 0)).mpr rfl
  let freeFirst : FixedBottomEdge free :=
    ⟨⟨freePresentation.bottomEdgeAtSlot 0, firstBottom⟩, firstFixed⟩
  have signedAE : profile =ᵐ[mu] (fun state => ∫ original, Q original ∂fiber state) := by
    filter_upwards [retainedFixedBottomKernel_ae_readback freeSchedule
      freeWF.linePathWellFormed freePresentations epsilon freeFixed] with state readback
    have firstRead := congrArg (fun phases : FixedBottomPhase d free => phases freeFirst) readback
    change state.1 (freePresentation.bottomEdgeAtSlot 0) = fixed first at firstRead
    exact Set.indicator_of_mem
      (show state ∈ {state : Definition73AllEdgeRealAssociatedVariables d free |
        state.1 (freePresentation.bottomEdgeAtSlot 0) = fixed first} from firstRead) _
  change profile =ᵐ[mu] (fun state => ∫ original, Q original ∂fiber state) ∧
    (fun state => ENNReal.ofReal |profile state|) =ᵐ[mu]
      (fun state => ∫⁻ original, ENNReal.ofReal |Q original| ∂fiber state)
  refine ⟨signedAE, ?_⟩
  filter_upwards [signedAE] with state same
  rw [same]
  obtain ⟨fiberIntegrable, absoluteIdentity⟩ :=
    OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      (presentations G) epsilon
      (originalMiddleLift (presentations F) freePresentation fixed state) Q hQ
  rw [← absoluteIdentity]
  exact ofReal_integral_eq_lintegral_ofReal fiberIntegrable.abs
    (Filter.Eventually.of_forall (fun original => abs_nonneg (Q original)))

end

end Boltzmann.Molecule.OutgoingOriginalCutoffProfile
