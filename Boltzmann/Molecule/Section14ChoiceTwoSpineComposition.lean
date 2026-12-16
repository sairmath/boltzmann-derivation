module

public import Boltzmann.Molecule.Section14FixedTopSidedSpine
public import Boltzmann.Molecule.Section14RootSegmentRecoveredSource
public import Boltzmann.Molecule.Section14RootSegmentInput

/-!
# The Section 14 fixed-top composition along a sided spine (node B4)

Locked arXiv:2408.07818v3: Definition 8.3, Definition 8.12, Proposition 8.14,
Definition 8.16 and (8.7), Proposition 8.18 (printed pp. 68--74), and Section
14.3 Points 4--5 (printed pp. 175--177): the sub-leading class integral
`I_M |Q_M|` at a FIXED root phase is computed after Point 4 (regularization)
as the iterated integral of the pieces produced by the cutting algorithm, in
the order `≺cut` of Definition 8.16, each at its copied boundary. The Bol norm
is a supremum over the root phase, so the identity is needed at EVERY root
phase, not almost everywhere.

The cutting order of Point 5 (free pieces, fixed continuation) is
re-associated: the pieces cut so far form a free output of the regularized
molecule, which is fixed-top, and every atom of the order becomes a one-atom
fixed leaf of such a source (`SidedSpine`, `Section14FixedTopCutStepLaw`).

Proved here:
* `section14RegularizedData_fixedEndsAreTop`: every fixed end of the Point 4
  output is a top end;
* `section14TopFixedKernel_lintegral_eq_regularized`: at EVERY root tuple,
  `∫ F dK_B = ∫ F ∘ recover d(native top law of the regularized molecule)`;
* `section14TopFixedKernel_lintegral_eq_sidedSpine`: at EVERY root phase,
  `∫ F dK_B` equals the recovered integral against the composition kernel of
  any sided spine of the regularized molecule. With
  `F = ofReal |section14InputQ tau g|` this is the integral of
  `coveredSubleadingClassMass`.

Not claimed: the construction of a sided spine from a Choice 2 tally, the
O-site step law (a hypothesis here), any estimate, any signed/`L¹` statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ChoiceTwoSpineComposition

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootCompositionTopFixed Section14FixedTopCutStepLaw
open RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

/-! ## The Section 14 transport through Point 4 -/

section Section14

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)

/-- Every fixed end of the Point 4 regularized molecule is a top end: the
original root top, or the fixed top copy of a split root-segment bond. -/
theorem section14RegularizedData_fixedEndsAreTop :
    FixedEndsAreTop (M.section14RegularizedData uniqueRoot connected hasAtom noLinks) := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  intro edge fixed
  change (Section14RootSegment.incidence root).IsTopEnd edge
  have fixedForm : (Section14RootSegment.incidence root).edgeForm edge = .nonemptyEnd .fixed :=
    ((Section14RootSegment.incidence root).mem_fixedEndEdges edge).mp fixed
  obtain ⟨original | ⟨split, side⟩, rfl⟩ := (Section14RootSegment.edgeNaming root).surjective edge
  · have form : (Section14RootSegment.incidence root).edgeForm
        (Section14RootSegment.edgeNaming root (.inl original)) = B.data.incidence.edgeForm original.val :=
      Section14RootSegment.raw_edgeForm_named root (.inl original)
    rw [form] at fixedForm
    have isRoot := M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom original.val fixedForm
    apply (Section14RootSegment.unchanged_isTopEnd_iff root original).mpr
    rw [isRoot]
    exact root.1.2
  · cases side with
    | top => exact Section14RootSegment.split_top_isTopEnd root B.wellFormed.linePathWellFormed split
    | bottom =>
        have form := Section14RootSegment.raw_edgeForm_named root (.inr (split, .bottom))
        have impossible := form.symm.trans fixedForm
        cases impossible

variable (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

/-- **`K_B` through Point 4 at EVERY root tuple.** The `K_B` integral of a
measurable root-boundary test equals the integral of the recovered test
against the native top law of the regularized molecule at the constant
regularized tuple. -/
theorem section14TopFixedKernel_lintegral_eq_regularized (d : ℕ) {epsilon : ℝ} (he : 0 < epsilon)
    (fixedTop : FixedTopPhase d (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence)
    {F : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ state, F state ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon fixedTop) =
      ∫⁻ state, F (Section14RootSegment.stateRecover
          (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) state)
        ∂fixedSideKernel (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
          (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer)
          (canonicalFamily
            (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer))
          .top d epsilon
          (fun _ => fixedTop (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom)) := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let root := M.section14RootSegmentFixedTop uniqueRoot connected hasAtom
  let regWf := M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer
  have recovered := Section14RootSegment.retainedFixedTopKernel_map_recover root
    (canonicalSchedule B.wellFormed) B.wellFormed.linePathWellFormed B.wellFormed.parentAcyclic
    (M.section14RootSegment_uniqueFixed uniqueRoot connected hasAtom) (canonicalFamily B.wellFormed)
    he fixedTop
  rw [section14TopFixedKernel_eq M uniqueRoot connected hasAtom d he (canonicalSchedule B.wellFormed)
      (canonicalFamily B.wellFormed), ← recovered,
    lintegral_map hF (Section14RootSegment.measurable_stateRecover root d), fixedSideKernel_top_eq,
    retainedFixedTopKernel_eq_of_choices (canonicalSchedule regWf)
      (Section14RootSegment.schedule root (canonicalSchedule B.wellFormed)) regWf.linePathWellFormed
      (canonicalFamily regWf) (Section14RootSegment.presentations root (canonicalFamily B.wellFormed)) he]
  rfl

/-- **The Section 14 class integral at EVERY root phase along a sided spine.**
For every sided spine of the Point 4 regularized molecule (the re-associated
Choice 2 cutting order of Section 14.3 Point 5), at every root phase `z` the
`K_B` integral of a measurable root-boundary test is the integral of the
recovered test against the composition kernel of the spine at the constant
regularized fixed tuple (given the O-site step law). -/
theorem section14TopFixedKernel_lintegral_eq_sidedSpine (oLaw : FixedTopOSitePeelStatement)
    {tree : CutTree (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
      (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer)}
    (spine : SidedSpine tree) {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (z : PhasePoint d)
    {F : Definition73AllEdgeRealAssociatedVariables d
      (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ state, F state ∂section14TopFixedKernel M uniqueRoot connected hasAtom d epsilon
        (fun _ => z)) =
      ∫⁻ state, F (Section14RootSegment.stateRecover
          (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) state)
        ∂sidedSpineKernel spine d epsilon (fun _ => z) := by
  rw [section14TopFixedKernel_lintegral_eq_regularized M uniqueRoot connected hasAtom noLinks
      singleLayer d he (fun _ => z) hF,
    sidedSpineKernel_eq oLaw spine hd he
      (section14RegularizedData_fixedEndsAreTop M uniqueRoot connected hasAtom noLinks)]

end Section14

end

end Boltzmann.Molecule.Section14ChoiceTwoSpineComposition
