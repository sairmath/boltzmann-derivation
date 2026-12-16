module

public import Boltzmann.Molecule.Section14ErrorRetainedComparison
public import Boltzmann.Molecule.Section14ErrorInputComparison
public import Boltzmann.Molecule.Section14RootBoundaryInput
public import Boltzmann.Molecule.Section14PhysicalPrefactor

/-!
# The actual Section 14 error input at every fixed root

Apply the proved every-root deletion comparison to the literal (14.1)
input. Whole-domain descent and the actual bottom bijection supply the
pointwise inequality on the original contact support. The original
integer epsilon factor agrees across the error/source pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration RegularJointBackwardAssembly FixedTopContactSupport
open scoped ENNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (g : ExactDefinition320TErrorGeneration p M) (hasAtom : Nonempty g.source.data.incidence.Atom)

private abbrev errorBoundary := M.section14RootBoundary g.section14_unique_root g.section14_connected g.section14_data.1
private abbrev sourceBoundary := g.source.section14RootBoundary g.source_isExactT.2.2.2.1
  (section14_exact_T_connected g.source_isExactT) hasAtom
private abbrev errorPresentation (atom : M.data.incidence.Atom) :=
  M.section14RootBoundaryPresentationEquiv g.section14_unique_root g.section14_connected g.section14_data.1 atom
private abbrev sourcePresentation (atom : g.source.data.incidence.Atom) :=
  g.source.section14RootBoundaryPresentationEquiv g.source_isExactT.2.2.2.1
    (section14_exact_T_connected g.source_isExactT) hasAtom atom
local notation "E" => errorBoundary g
local notation "S" => sourceBoundary g hasAtom
local notation "EP" => errorPresentation g
local notation "SP" => sourcePresentation g hasAtom

/-- The two actual paper root-boundary molecules have the SAME literal
epsilon factor; all original nonroot particle identities are retained. -/
theorem section14_error_epsilonFactor (d : ℕ) (epsilon : ℝ) :
    definition73AssociatedEpsilonFactor d (E).data.incidence epsilon =
      definition73AssociatedEpsilonFactor d (S).data.incidence epsilon := by
  rw [M.section14RootBoundary_epsilonFactor g.section14_unique_root g.section14_connected g.section14_data.1,
    g.source.section14RootBoundary_epsilonFactor g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom]
  let equivalence : NonrootLine M.data.layers ≃ NonrootLine g.source.data.layers :=
    g.created.creation.lineEquiv.subtypeEquiv (fun line => not_congr (g.created.creation.isRootLine_iff line))
  have counts := Fintype.card_congr equivalence
  have nonroots : M.data.layers.nonrootLineNumber = g.source.data.layers.nonrootLineNumber := by
    simpa only [fintypeCard_nonrootLine] using counts
  unfold associatedIntegralEpsilonFactor associatedIntegralEpsilonExponent
  rw [nonroots]

/-- The actual literal absolute input, not a supplied observable-alignment
premise, satisfies O-deletion domination for EVERY fixed root phase. -/
theorem section14_retained_inputQ_lintegral_le {d : ℕ}
    (errorSchedule : (E).data.incidence.Definition73AtomLinearization)
    (sourceSchedule : (S).data.incidence.Definition73AtomLinearization)
    (errorPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (z : PhasePoint d)
    (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ) (measurableDensity : Measurable density) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (E).data.incidence epsilon) *
      (∫⁻ state, ENNReal.ofReal |(E).data.section14InputQ tau density state|
        ∂retainedFixedTopKernel errorSchedule (E).wellFormed.linePathWellFormed
          (fun atom => EP atom (errorPresentations atom)) epsilon (fun _ => z)) ≤
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (S).data.incidence epsilon) *
      ∫⁻ state, ENNReal.ofReal |(S).data.section14InputQ tau density state|
        ∂retainedFixedTopKernel sourceSchedule (S).wellFormed.linePathWellFormed
          (fun atom => SP atom (sourcePresentations atom)) epsilon (fun _ => z) := by
  rw [g.section14_error_epsilonFactor hasAtom]
  apply mul_le_mul_right
  have measurableQ : Measurable (fun state => ENNReal.ofReal |(S).data.section14InputQ tau density state|) :=
    ((S).data.section14InputQ_measurable tau density measurableDensity).abs.ennreal_ofReal
  apply le_trans _ (g.section14_retained_deletion_lintegral_le hasAtom errorSchedule sourceSchedule
    errorPresentations sourcePresentations positive z _ measurableQ)
  apply lintegral_mono_ae
  filter_upwards [retainedFixedTopKernel_ae_contact errorSchedule (E).wellFormed.linePathWellFormed
    (fun atom => EP atom (errorPresentations atom)) positive (fun _ => z)] with state regular
  apply ENNReal.ofReal_le_ofReal
  rw [M.section14RootBoundary_inputQ g.section14_unique_root g.section14_connected g.section14_data.1,
    g.source.section14RootBoundary_inputQ g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom]
  exact g.created.creation.section14InputQ_abs_le errorPresentations epsilon tau density state regular

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration
