module

public import Boltzmann.Molecule.Definition93OutgoingOriginalActualFreeSource
public import Boltzmann.Molecule.Definition73OriginalRawAtomAbsoluteIntegral
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Genuine original L1 and signed outgoing source transport

Locked arXiv:2408.07818v3, Definition7.3(4)
and Proposition9.3(1), printed64--65/78--79, the explicit outgoing
F.top(slot)=G.bottom0 orientation with fixed F.bottom0/G.bottom1.

The exact actual free-source identity and the actual zero/unitDirac G
fiber law imply an equivalence of ORIGINAL Q integrability and the actual
signed inner-profile integrability. This is not the invalid general
inference from signed cancellation: the fiber integral of abs(Q) equals
the absolute value of its integral, pointwise, by the proved actual law.
Signed transport follows by kernel Fubini when integrable, and by both
Bochner integrals being zero otherwise. No L1, source, normalization,
positivity, contact or support premise is added; L1 itself is not asserted
unconditionally. Every original fixed phase, label and signed clock stays.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOriginalSignedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingTwoAtomBottomCarriers
open OrientedTwoAtomCutCarriers OutgoingOriginalMiddleLift
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

private theorem rawAtom_comap_integrable_iff_and_integral_eq
    {M : RawIncidence} {d : ℕ} {atom : M.Atom}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (lift : α → Definition73AllEdgeRealAssociatedVariables d M)
    (hlift : Measurable lift) (epsilon : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ) (hQ : Measurable Q) :
    let κ := (presentation.definition73RawAtomStateKernel epsilon).comap lift hlift
    (Integrable Q (κ ∘ₘ μ) ↔ Integrable (fun x => ∫ y, Q y ∂κ x) μ) ∧
      (∫ y, Q y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, Q y ∂κ x ∂μ := by
  let κ := (presentation.definition73RawAtomStateKernel epsilon).comap lift hlift
  have fiber (x : α) : Integrable Q (κ x) ∧
      (∫ y, |Q y| ∂κ x) = |∫ y, Q y ∂κ x| :=
    OriginalRawAtomAbsoluteIntegral.integrable_and_integral_abs_eq_abs_integral
      presentation epsilon (lift x) Q hQ
  have profileMeasurable : StronglyMeasurable (fun x => ∫ y, Q y ∂κ x) :=
    hQ.stronglyMeasurable.integral_kernel
  have absoluteProfile : (fun x => ∫ y, ‖Q y‖ ∂κ x) =
      (fun x => ‖∫ y, Q y ∂κ x‖) := by
    funext x
    simpa only [Real.norm_eq_abs] using (fiber x).2
  have criterion := Measure.integrable_comp_iff
    (κ := κ) (μ := μ) hQ.aestronglyMeasurable
  rw [absoluteProfile, integrable_norm_iff profileMeasurable.aestronglyMeasurable]
    at criterion
  have fibers : ∀ᵐ x ∂μ, Integrable Q (κ x) :=
    Filter.Eventually.of_forall (fun x => (fiber x).1)
  have equivalence : Integrable Q (κ ∘ₘ μ) ↔
      Integrable (fun x => ∫ y, Q y ∂κ x) μ :=
    criterion.trans (and_iff_right fibers)
  refine ⟨equivalence, ?_⟩
  by_cases integrable : Integrable Q (κ ∘ₘ μ)
  · rw [Measure.comp_eq_comp_const_apply] at integrable ⊢
    simpa only [Kernel.const_apply] using Kernel.integral_comp integrable
  · rw [integral_undef integrable, integral_undef (mt equivalence.mpr integrable)]

/-- Genuine original Q integrability is equivalent to that of the actual
free-source signed profile; the same signed integral is transported in
both cases. The no-cancellation implication uses the actual G Dirac law. -/
theorem integrable_iff_and_integral_eq_actualFree_rawG
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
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
    let first : FixedBottomEdge data.incidence :=
      ⟨⟨(presentations F).bottomEdgeAtSlot 0,
        fixedEnd_isBottomEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let freeFixed : FixedBottomPhase d free := fun _ => fixed first
    let profile := fun freeState => ∫ originalState, Q originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon
        (originalMiddleLift (presentations F) (freePresentations freeAtom) fixed freeState)
    (Integrable Q (retainedFixedBottomKernel schedule presentations epsilon fixed) ↔
      Integrable profile
        (retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed)) ∧
      (∫ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
        ∫ state, profile state
          ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed := by
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let first : FixedBottomEdge data.incidence :=
    ⟨⟨(presentations F).bottomEdgeAtSlot 0,
      fixedEnd_isBottomEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let freeFixed : FixedBottomPhase d free := fun _ => fixed first
  let lift := originalMiddleLift (presentations F) (freePresentations freeAtom) fixed
  have hlift : Measurable lift :=
    measurable_originalMiddleLift (presentations F) (freePresentations freeAtom) fixed
  let κ := ((presentations G).definition73RawAtomStateKernel epsilon).comap lift hlift
  let μ := retainedFixedBottomKernel freeSchedule freePresentations epsilon freeFixed
  have source : retainedFixedBottomKernel schedule presentations epsilon fixed = κ ∘ₘ μ := by
    refine Measure.ext_of_lintegral _ fun T hT => ?_
    rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ _ hT]
    simpa only [κ, Kernel.comap_apply, Kernel.const_apply] using
      OutgoingOriginalActualFreeSource.lintegral_retainedOriginal_eq_actualFree_rawG
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon fixed hT
  have transported := rawAtom_comap_integrable_iff_and_integral_eq
    (presentations G) μ lift hlift epsilon Q hQ
  change (Integrable Q (κ ∘ₘ μ) ↔ Integrable (fun x => ∫ y, Q y ∂κ x) μ) ∧
    (∫ y, Q y ∂(κ ∘ₘ μ)) = ∫ x, ∫ y, Q y ∂κ x ∂μ at transported
  rw [← source] at transported
  exact transported

end

end Boltzmann.Molecule.OutgoingOriginalSignedSource
