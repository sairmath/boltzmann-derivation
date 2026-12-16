module

public import Boltzmann.Molecule.MixedFixedRootCompositionStatement
public import Boltzmann.Molecule.ActualSingleFixedNativeReadback
public import Boltzmann.Molecule.Definition814GeneralCutRecoveredOutputCoordinates

/-!
# Read the original complete test in the canonical kept C kernel

Both genuine C geometries use the canonical KeptStep.normalC kernel at the
copied boundary of the SAME current free state. Its complete original test
is integrated in the existing concrete retained law, with all clocks kept.
The fixed-parameter readback is on that OWN native fiber at every tuple;
no ambient almost-everywhere assertion is restricted to a fixed tuple and
no independently chosen existential source is substituted.

These are the source/readback predecessors of the actual (9.78) dispatch.
The original branch's good/bad marks, gain allocation, Gaussian/slot support
and quantitative bound are separate obligations, not hypotheses or claims
of these identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92CanonicalNormalCOriginalObservable

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery GeneralCutRecoveredOutputCoordinates
open MixedFixedRootComposition ActualNativeFreeSpine
open RetainedFixedBottomDisintegration RetainedFixedTopDisintegration
open ActualNormalCNativeState ActualNormalCFreeReadback ActualTopCCopiedAnchor
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => Finset.univ.erase site
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "bwf" => generalCutOutputData_wellFormed source wf S false

/-- The SAME canonical bottom-last C step retains the complete original Q,
not merely its mass or a new local observable. -/
theorem canonical_bottom_lintegral
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = source.incidence.atomCount)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ output, Q output ∂(KeptStep.normalC (wf := wf) site kind shape
      (Sum.inr ⟨schedule, last⟩)).kernel full d epsilon state) =
      ∫⁻ child, Q (recoverOriginalCutPair source wf S d (state, child))
        ∂retainedFixedBottomKernel
          (ActualNormalCNativeSource.nativeSchedule source wf site)
          (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
          (copiedBottom source wf site full state) := by
  letI := isSFiniteKernel_retainedFixedBottomKernel (d := d)
    (ActualNormalCNativeSource.nativeSchedule source wf site)
    (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
  change (∫⁻ output, Q output ∂((Kernel.id.prod
    ((retainedFixedBottomKernel
      (ActualNormalCNativeSource.nativeSchedule source wf site)
      (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon).comap
      (copiedBottom source wf site full)
      (ActualNormalCNativeAngular.measurable_copiedBottom source wf site full))).map
        (recoverOriginalCutPair source wf S d)) state) = _
  rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d) state measurableQ]
  exact Kernel.lintegral_id_prod
    (measurableQ.comp (measurable_recoverOriginalCutPair source wf S d)) _ state

/-- The SAME canonical top-first C step integrates Q on its literal native
law at the copied top boundary of the supplied complete free state. -/
theorem canonical_top_lintegral
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d source.incidence → ℝ≥0∞)
    (measurableQ : Measurable Q) :
    (∫⁻ output, Q output ∂(KeptStep.normalC (wf := wf) site kind shape
      (Sum.inl ⟨schedule, first⟩)).kernel full d epsilon state) =
      ∫⁻ child, Q (recoverOriginalCutPair source wf S d (state, child))
        ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule source wf site)
          (bwf).linePathWellFormed
          (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
          (copiedTop source wf site full state) := by
  letI := isSFiniteKernel_retainedFixedTopKernel (d := d)
    (ActualTopCFixedState.nativeSchedule source wf site) (bwf).linePathWellFormed
    (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
  change (∫⁻ output, Q output ∂((Kernel.id.prod
    ((retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule source wf site)
      (bwf).linePathWellFormed
      (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon).comap
      (copiedTop source wf site full)
      (ActualTopCNativeAngular.measurable_copiedTop source wf site full))).map
        (recoverOriginalCutPair source wf S d)) state) = _
  rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d) state measurableQ]
  exact Kernel.lintegral_id_prod
    (measurableQ.comp (measurable_recoverOriginalCutPair source wf S d)) _ state

/-- At every CURRENT free value, the canonical bottom-last native fiber
keeps the whole literal copied tuple. This is its OWN native-source AE law. -/
theorem canonical_bottom_native_ae_fixed
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (last : (schedule.indexOf site).val + 1 = source.incidence.atomCount)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
    ∀ᵐ child ∂retainedFixedBottomKernel
        (ActualNormalCNativeSource.nativeSchedule source wf site)
        (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedBottom source wf site full state),
      definition73RestrictFixedPhase d (B).incidence child.1 =
        copiedParameters source wf site full state := by
  let atom := (ActualNormalCNativeSource.nativeSchedule source wf site).atomAt
    (Fin.cast (fixed_one source wf site shape).symm (0 : Fin 1))
  have fixedShape := ActualNormalCNativeState.fixedShape source wf site full kind shape
    schedule last (canonicalFamily wf) atom
  have read := ActualSingleFixedNativeReadback.nativeBottomKernel_ae_readback atom
    (nativePresentations source wf site full kind shape (canonicalFamily wf)) fixedShape
    (ActualNormalCNativeSource.nativeSchedule source wf site) (bwf).linePathWellFormed epsilon
    (copiedParameters source wf site full state)
  change ∀ᵐ child ∂retainedFixedBottomKernel
    (ActualNormalCNativeSource.nativeSchedule source wf site)
    (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
    (copiedBottom source wf site full state), _ at read
  exact read

/-- The canonical top-first law keeps the SAME whole copied tuple at every
native fixed input, before any restriction of the complete original Q. -/
theorem canonical_top_native_ae_fixed
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (schedule : source.incidence.Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
    ∀ᵐ child ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule source wf site)
        (bwf).linePathWellFormed
        (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
        (copiedTop source wf site full state),
      definition73RestrictFixedPhase d (B).incidence child.1 =
        copiedParameters source wf site full state := by
  let atom := (ActualTopCFixedState.nativeSchedule source wf site).atomAt
    (Fin.cast (fixed_one source wf site shape).symm (0 : Fin 1))
  have fixedShape := ActualTopCNativeGeometry.fixedShape source wf site full kind shape
    schedule first (canonicalFamily wf) atom
  have read := ActualSingleFixedNativeReadback.nativeTopKernel_ae_readback atom
    (nativePresentations source wf site full kind shape (canonicalFamily wf)) fixedShape
    (ActualTopCFixedState.nativeSchedule source wf site) (bwf).linePathWellFormed epsilon
    (copiedParameters source wf site full state)
  change ∀ᵐ child ∂retainedFixedTopKernel (ActualTopCFixedState.nativeSchedule source wf site)
    (bwf).linePathWellFormed
    (nativePresentations source wf site full kind shape (canonicalFamily wf)) epsilon
    (copiedTop source wf site full state), _ at read
  exact read

/-- The recovered original clock is the signed clock of the SAME fixed
native atom, pointwise on every actual output pair. -/
theorem recovered_original_site_time (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (child : Definition73AllEdgeRealAssociatedVariables d (B).incidence)
    (atom : (B).incidence.Atom) :
    (recoverOriginalCutPair source wf S d (state, child)).2 site = child.2 atom := by
  have read := recoverOriginalCutPair_fixed_time source wf S (state, child) atom
  rw [ActualNormalCFixedReadback.fixedAtom_original source wf site atom] at read
  exact read

end

end Boltzmann.Estimates.Section92CanonicalNormalCOriginalObservable
