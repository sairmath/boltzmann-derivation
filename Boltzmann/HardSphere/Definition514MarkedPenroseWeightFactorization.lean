module

public import Boltzmann.HardSphere.Definition514MarkedComponentFamilyRelabeling
public import Boltzmann.HardSphere.Definition514CanonicalEquation569Factorization
public import Boltzmann.HardSphere.Definition514MarkedPenroseSummandNaturality
public import Boltzmann.HardSphere.Definition514AssociatedEpsilonIntegralFactorization
public import Boltzmann.HardSphere.Definition514CoherentCumulantNormalization

/-!
# Canonical marked Penrose-weight factorization boundary

This module isolates the analytic content of equations (5.59)--(5.60)
from the already proved class algebra of equations (5.67)--(5.69).  The
ambient marked input keeps the complete joint cumulant on the canonical
retained component, while every discarded single-root component carries the
empty cumulant.  The empty value, carrierwise symmetry, and cross-carrier
relabeling law suggested by Remark 5.17 are explicit data below; none is
derived from Proposition 5.16.

The pointwise input identity and all root/nonroot coordinate changes use the
actual canonical component equivalences.  A separate certificate states the
remaining Penrose-operator product law on those exact inputs.  Thus the
resulting integral identity is conditional on precisely the missing
equation-(5.59) analytic theorem; it is not inferred from the aggregate
class identities and it does not claim equation (5.61), Proposition 5.16,
or an inverse ambient assembly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction
open MeasureTheory Classical
open scoped BigOperators ENNReal

noncomputable section

/- `Mathlib.MeasureTheory.Integral.Pi` also installs a `MeasureSpace.pi`
measurable-space path.  The production equation-(5.42) interface was
elaborated with the extensionally identical `MeasurableSpace.pi` path; give
that path local priority so its `Integrable` propositions remain literally
the same propositions in this bridge module. -/
local instance (priority := 2000) definition514MarkedMeasurableSpacePi
    {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] :
    MeasurableSpace (∀ i, X i) :=
  MeasurableSpace.pi

/-! ## Exact cumulant assumptions from Proposition 5.16 / Remark 5.17

`Definition514Proposition516CumulantConvention` keeps the paper's
carrierwise symmetry and `E_empty = 1` convention separate from the
cross-carrier naturality needed by the marked orbit.  This module consumes
`Definition514NormalizedRelabelingCoherentCumulant` and therefore never
derives cross-carrier consistency from symmetry.
-/

/-! ## Canonical retained and empty-marked single components -/

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The retained marked component, with the literal previous-label carrier
unchanged. -/
abbrev Definition514CanonicalRetainedMarkedComponent
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  definition514CanonicalRetainedMarkedExactFAtRoot marked

/-- A normalized discarded single component as an arbitrary-root exact-F
representative at the literal singleton root set `{1}`. -/
def definition514CanonicalSingleExactFAtRoot
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    Definition57ExactFAtRoot parameters ell {1} := by
  refine ⟨definition514NormalizedSingleComponent marked.molecule
    marked.previousLabels root, ?_⟩
  simpa only [Finset.Icc_self] using
    ((definition57ExactIsFRepresentativeAtRoot_Icc_iff parameters ell 1
      (definition514NormalizedSingleComponent marked.molecule
        marked.previousLabels root)).mpr
      (definition514NormalizedSingleComponent_exactIsFRepresentative
        marked.molecule marked.previousLabels root))

/-- The actual single-root term in (5.58) has empty previous marking. -/
def definition514CanonicalSingleEmptyMarkedComponent
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    Definition514MarkedExactFAtRoot parameters ell {1} where
  molecule := definition514CanonicalSingleExactFAtRoot marked root
  previousLabels := ∅
  previousLabels_subset := Finset.empty_subset _

@[simp]
theorem definition514CanonicalSingleEmptyMarkedComponent_previousLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    (definition514CanonicalSingleEmptyMarkedComponent marked root
      ).previousLabels = ∅ :=
  rfl

@[simp]
theorem definition514CanonicalSingleEmptyMarkedComponent_data
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    (definition514CanonicalSingleEmptyMarkedComponent marked root
      ).molecule.1.data =
      (definition514ComponentPart marked.molecule marked.previousLabels
        (some root)).data :=
  rfl

/-! ## The actual retained/single equation-(5.42) inputs -/

/-- Canonical zero-based chart on each actual component data carrier. -/
def definition514CanonicalMarkedComponentLabels
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    NormalizedLineLabeling
      (definition514ComponentPart marked.molecule marked.previousLabels
        part).data.incidence :=
  MoleculeDataIso.canonicalNormalizedLineLabeling
    (definition514ComponentPart marked.molecule marked.previousLabels part).data

/-- The paper input on the retained component and on every normalized
discarded single.  The retained branch carries the full joint cumulant;
the discarded branches carry the literal empty cumulant. -/
noncomputable def definition514CanonicalMarkedComponentEquation542Input
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    ∀ part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels),
      Definition57Function (Boltzmann.Configuration d
        (definition514ComponentPart marked.molecule marked.previousLabels
          part).data.incidence.lineCount)
  | none =>
      definition514MarkedEquation542Input d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
        (cumulant.coherent.value marked.previousLabels)
  | some root =>
      definition514MarkedEquation542Input d
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅)

@[simp]
theorem definition514CanonicalMarkedComponentEquation542Input_none
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) :
    definition514CanonicalMarkedComponentEquation542Input d marked fA
        cumulant none =
      definition514MarkedEquation542Input d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
        (cumulant.coherent.value marked.previousLabels) :=
  rfl

@[simp]
theorem definition514CanonicalMarkedComponentEquation542Input_some
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition514CanonicalMarkedComponentEquation542Input d marked fA
        cumulant (some root) =
      definition514MarkedEquation542Input d
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅) :=
  rfl

/-- `E_∅ = 1` turns every discarded input into the literal tensor product of
the same one-particle factor on all of that component's lines. -/
theorem definition514CanonicalMarkedComponentEquation542Input_some_eq_tensor
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (z : Boltzmann.Configuration d
      (definition514ComponentPart marked.molecule marked.previousLabels
        (some root)).data.incidence.lineCount) :
    definition514CanonicalMarkedComponentEquation542Input d marked fA
        cumulant (some root) z =
      ∏ line : (definition514ComponentPart marked.molecule
          marked.previousLabels (some root)).data.incidence.Line,
        fA (z line.val) := by
  simp [definition514CanonicalMarkedComponentEquation542Input,
    definition514MarkedEquation542Input, cumulant.value_empty]

/-! ## Exact component root/nonroot carriers -/

/-- The root-coordinate product appearing on the right of (5.60). -/
abbrev Definition514CanonicalMarkedComponentRootConfiguration
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  MoleculeRootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data ×
    (∀ root : Definition514SingleRoot marked.molecule marked.previousLabels,
      MoleculeRootConfiguration d
        (definition514CanonicalSingleEmptyMarkedComponent marked root
          ).molecule.1.data)

/-- The genuine product of all integrated component nonroot carriers. -/
abbrev Definition514CanonicalMarkedComponentNonrootConfiguration
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data ×
    (∀ root : Definition514SingleRoot marked.molecule marked.previousLabels,
      MoleculeNonrootConfiguration d
        (definition514CanonicalSingleEmptyMarkedComponent marked root
          ).molecule.1.data)

/-- Select and assemble one actual component configuration without
identifying any of its carriers with the ambient configuration type. -/
def definition514CanonicalMarkedAssembleComponent
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    Boltzmann.Configuration d
      (definition514ComponentPart marked.molecule marked.previousLabels
        part).data.incidence.lineCount :=
  assembleMoleculeConfiguration
    (definition514CanonicalMarkedComponentLabels marked part)
    (definition514ComponentRootCoordinateFamily marked.molecule
        marked.previousLabels roots part,
      definition514ComponentNonrootCoordinateFamily marked.molecule
        marked.previousLabels nonroots part)

/-- Assemble the ambient configuration from the exact product of the
component root and nonroot carriers.  No inverse assembly is asserted: this
is the forward map supplied by the already proved component carrier
equivalences. -/
def definition514CanonicalMarkedAssembleAmbient
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked) :
    Boltzmann.Configuration d marked.molecule.1.data.incidence.lineCount :=
  assembleMoleculeConfiguration
    (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
    (definition514RootConfigurationMeasurableEquiv marked.molecule
        marked.previousLabels d roots,
      definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
        marked.molecule marked.previousLabels d nonroots)

/-- Each actual component reads from the canonical ambient assembly as its
own literal root/nonroot assembly.  This is the exact configuration-carrier
locality needed before any Penrose product assertion can be formulated. -/
theorem definition514CanonicalMarkedAssembleAmbient_readComponent
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels)) :
    definition514ReadNormalizedComponentConfiguration marked.molecule
        marked.previousLabels
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          marked.molecule.1.data)
        part (definition514CanonicalMarkedComponentLabels marked part)
        (definition514CanonicalMarkedAssembleAmbient d marked roots nonroots) =
      definition514CanonicalMarkedAssembleComponent d marked roots nonroots
        part := by
  have h := definition514ComponentConfigurationFamilyEquiv_assemble_componentCoordinates
    marked.molecule marked.previousLabels
      (MoleculeDataIso.canonicalNormalizedLineLabeling
        marked.molecule.1.data)
      (definition514CanonicalMarkedComponentLabels marked) roots nonroots
  exact congrFun h part

/-- The retained component line carrying a previous label embeds as the
unique ambient line carrying that same label.  This uses injectivity of the
actual physical labeling, rather than identifying the two line carriers. -/
theorem definition514CanonicalRetainedMarkedLine_embedding
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (label : {label : ℕ // label ∈ marked.previousLabels}) :
    definition514ComponentLineEmbedding marked.molecule
        marked.previousLabels none
        (definition514MarkedLineOfPreviousLabel
          (definition514CanonicalRetainedMarkedExactFAtRoot marked) label) =
      definition514MarkedLineOfPreviousLabel marked label := by
  apply marked.molecule.1.labels.injective
  rw [definition514ComponentLineEmbedding_label]
  exact (definition514MarkedLineOfPreviousLabel_label
    (definition514CanonicalRetainedMarkedExactFAtRoot marked) label).trans
      (definition514MarkedLineOfPreviousLabel_label marked label).symm

/-- On the exact canonical ambient assembly, the joint marked configuration
`z_H` is literally the retained component's `z_H`.  This is the cumulant
locality required by (5.60), proved coordinatewise on the marked-label
carrier. -/
theorem definition514CanonicalMarkedAssembleAmbient_markedConfiguration
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked) :
    definition514MarkedLabelConfigurationOfFull d marked
        (definition514CanonicalMarkedAssembleAmbient d marked roots nonroots) =
      definition514MarkedLabelConfigurationOfFull d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked)
        (definition514CanonicalMarkedAssembleComponent d marked roots nonroots
          none) := by
  funext label
  have h := congrFun
    (definition514CanonicalMarkedAssembleAmbient_readComponent d marked roots
      nonroots none)
    (definition514MarkedLineOfPreviousLabel
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) label).val
  change
    definition514CanonicalMarkedAssembleAmbient d marked roots nonroots
        (definition514ComponentLineEmbedding marked.molecule
          marked.previousLabels none
          (definition514MarkedLineOfPreviousLabel
            (definition514CanonicalRetainedMarkedExactFAtRoot marked) label)).val =
      definition514CanonicalMarkedAssembleComponent d marked roots nonroots none
        (definition514MarkedLineOfPreviousLabel
          (definition514CanonicalRetainedMarkedExactFAtRoot marked) label).val at h
  rw [definition514CanonicalRetainedMarkedLine_embedding] at h
  exact h

/-- Evaluation of the canonical ambient assembly at a genuine line is the
raw root/nonroot assembly at that same line. -/
theorem definition514CanonicalMarkedAssembleAmbient_apply_line
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked)
    (line : marked.molecule.1.data.incidence.Line) :
    definition514CanonicalMarkedAssembleAmbient d marked roots nonroots
        line.val =
      moleculeLineConfigurationOfRootNonroot marked.molecule.1.data
        (definition514RootConfigurationMeasurableEquiv marked.molecule
          marked.previousLabels d roots)
        (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
          marked.molecule marked.previousLabels d nonroots) line := by
  change moleculeLineConfigurationOfRootNonroot marked.molecule.1.data _ _
      ((MoleculeDataIso.canonicalNormalizedLineLabeling
        marked.molecule.1.data).symm line.val) = _
  rw [← MoleculeDataIso.canonicalNormalizedLineLabeling_apply
    marked.molecule.1.data line]
  rw [Equiv.symm_apply_apply]

/-- Evaluation of one canonical component assembly likewise remains on its
genuine component line carrier. -/
theorem definition514CanonicalMarkedAssembleComponent_apply_line
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked)
    (part : Option
      (Definition514SingleRoot marked.molecule marked.previousLabels))
    (line : (definition514ComponentPart marked.molecule
      marked.previousLabels part).data.incidence.Line) :
    definition514CanonicalMarkedAssembleComponent d marked roots nonroots part
        line.val =
      moleculeLineConfigurationOfRootNonroot
        (definition514ComponentPart marked.molecule
          marked.previousLabels part).data
        (definition514ComponentRootCoordinateFamily marked.molecule
          marked.previousLabels roots part)
        (definition514ComponentNonrootCoordinateFamily marked.molecule
          marked.previousLabels nonroots part) line := by
  change moleculeLineConfigurationOfRootNonroot _ _ _
      ((definition514CanonicalMarkedComponentLabels marked part).symm
        line.val) = _
  have hline :
      (definition514CanonicalMarkedComponentLabels marked part).symm
          ((definition514CanonicalMarkedComponentLabels marked part) line) =
        line :=
    (definition514CanonicalMarkedComponentLabels marked part).symm_apply_apply
      line
  have hval : line.val =
      definition514CanonicalMarkedComponentLabels marked part line := by
    exact (MoleculeDataIso.canonicalNormalizedLineLabeling_apply
      (definition514ComponentPart marked.molecule
        marked.previousLabels part).data line).symm
  rw [hval, hline]

/-! ## Pointwise factorization of the actual marked input -/

/-- The actual bracketed input of (5.42) factors on the canonical forward
components exactly as stated in (5.60): the retained factor carries
`(f^A)^{\otimes(p(M') \setminus H)} E_H`, while every discarded single
factor carries the unrestricted tensor power of `f^A`.  The proof uses the
genuine line/configuration equivalence and `E_empty = 1`; it does not use a
Penrose-operator law. -/
theorem definition514CanonicalMarkedEquation542Input_factorization
    (d : ℕ) (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (nonroots :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked) :
    definition514MarkedEquation542Input d marked fA
        (cumulant.coherent.value marked.previousLabels)
        (definition514CanonicalMarkedAssembleAmbient d marked roots nonroots) =
      definition514CanonicalMarkedComponentEquation542Input d marked fA
          cumulant none
          (definition514CanonicalMarkedAssembleComponent d marked roots
            nonroots none) *
        ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
          definition514CanonicalMarkedComponentEquation542Input d marked fA
            cumulant (some root)
            (definition514CanonicalMarkedAssembleComponent d marked roots
              nonroots (some root)) := by
  let raw :=
    (moleculeLineConfigurationOfRootNonroot
      (definition514ComponentPart marked.molecule marked.previousLabels
        none).data roots.1 nonroots.1,
     fun root : Definition514SingleRoot marked.molecule marked.previousLabels =>
      moleculeLineConfigurationOfRootNonroot
        (definition514ComponentPart marked.molecule marked.previousLabels
          (some root)).data (roots.2 root) (nonroots.2 root))
  have hsplit :=
    definition514_configurationLabelProduct_outsidePrevious_eq_normalized
      marked.molecule marked.previousLabels d (fun _ phase => fA phase) raw
  have hassembly := definition514_rootNonrootAssembly_commutes
    marked.molecule marked.previousLabels d roots nonroots
  change definition514NormalizedComponentConfigurationMeasurableEquiv
      marked.molecule marked.previousLabels d raw = _ at hassembly
  dsimp only at hsplit
  rw [hassembly] at hsplit
  rw [definition514CanonicalMarkedComponentEquation542Input_none]
  simp_rw [definition514CanonicalMarkedComponentEquation542Input_some_eq_tensor]
  unfold definition514MarkedEquation542Input
  rw [definition514CanonicalMarkedAssembleAmbient_markedConfiguration]
  simp_rw [definition514CanonicalMarkedAssembleAmbient_apply_line]
  simp_rw [definition514CanonicalMarkedAssembleComponent_apply_line]
  rw [hsplit]
  simp only [raw, definition514ComponentRootCoordinateFamily,
    definition514ComponentNonrootCoordinateFamily,
    definition514CanonicalRetainedMarkedExactFAtRoot,
    definition514CanonicalRetainedExactFAtRoot]
  ac_rfl

/-! ## The exact remaining equation-(5.59) boundary -/

/-- The one-layer molecule belonging to each canonical forward component.
The single branch uses the normalized exact-`T` labeling, while its data
carrier is definitionally the actual single-component data. -/
def definition514CanonicalMarkedComponentOneLayerMolecule
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Option (Definition514SingleRoot marked.molecule marked.previousLabels) →
      Definition57OneLayerMolecule ell
  | none => definition514MarkedOneLayerMolecule
      (definition514CanonicalRetainedMarkedExactFAtRoot marked)
  | some root => definition514MarkedOneLayerMolecule
      (definition514CanonicalSingleEmptyMarkedComponent marked root)

/-- The actual Penrose integrand on one canonical component, with the exact
retained/single input defined above. -/
noncomputable def definition514CanonicalMarkedComponentPenroseIntegrand
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) :
    ∀ part : Option
        (Definition514SingleRoot marked.molecule marked.previousLabels),
      MoleculeNonrootConfiguration d (match part with
        | none =>
            (definition514CanonicalRetainedMarkedExactFAtRoot marked
              ).molecule.1.data
        | some root =>
            (definition514CanonicalSingleEmptyMarkedComponent marked root
              ).molecule.1.data) → ℝ
  | none, nonroot =>
      penrose (definition514MarkedOneLayerMolecule
          (definition514CanonicalRetainedMarkedExactFAtRoot marked))
        (definition514CanonicalMarkedComponentEquation542Input d marked fA
          cumulant none)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            (definition514CanonicalRetainedMarkedExactFAtRoot marked
              ).molecule.1.data)
          (roots.1,
            nonroot))
  | some root, nonroot =>
      penrose (definition514MarkedOneLayerMolecule
          (definition514CanonicalSingleEmptyMarkedComponent marked root))
        (definition514CanonicalMarkedComponentEquation542Input d marked fA
          cumulant (some root))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            (definition514CanonicalSingleEmptyMarkedComponent marked root
              ).molecule.1.data)
          (roots.2 root,
            nonroot))

@[simp]
theorem definition514CanonicalMarkedComponentPenroseIntegrand_none
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) :
    definition514CanonicalMarkedComponentPenroseIntegrand d penrose marked fA
        cumulant roots none =
      fun nonroot =>
        penrose (definition514MarkedOneLayerMolecule
            (definition514CanonicalRetainedMarkedExactFAtRoot marked))
          (definition514MarkedEquation542Input d
            (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
            (cumulant.coherent.value marked.previousLabels))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              (definition514CanonicalRetainedMarkedExactFAtRoot marked
                ).molecule.1.data)
            (roots.1, nonroot)) :=
  rfl

@[simp]
theorem definition514CanonicalMarkedComponentPenroseIntegrand_some
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition514CanonicalMarkedComponentPenroseIntegrand d penrose marked fA
        cumulant roots (some root) =
      fun nonroot =>
        penrose (definition514MarkedOneLayerMolecule
            (definition514CanonicalSingleEmptyMarkedComponent marked root))
          (definition514MarkedEquation542Input d
            (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
            (cumulant.coherent.value ∅))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              (definition514CanonicalSingleEmptyMarkedComponent marked root
                ).molecule.1.data)
            (roots.2 root, nonroot)) :=
  rfl

/-- Retained Penrose factor with its own explicit nonroot carrier.  Keeping
this function non-dependent avoids any typeclass ambiguity caused by
reducing an `Option`-indexed measurable space. -/
noncomputable def definition514CanonicalMarkedRetainedPenroseIntegrand
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : MoleculeRootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data) :
    MoleculeNonrootConfiguration d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data →
      ℝ :=
  fun nonroot =>
    penrose (definition514MarkedOneLayerMolecule
        (definition514CanonicalRetainedMarkedExactFAtRoot marked))
      (definition514MarkedEquation542Input d
        (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
        (cumulant.coherent.value marked.previousLabels))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalRetainedMarkedExactFAtRoot marked
            ).molecule.1.data)
        (root, nonroot))

/-- One discarded normalized single Penrose factor on its explicit nonroot
carrier and with the literal empty cumulant. -/
noncomputable def definition514CanonicalMarkedSinglePenroseIntegrand
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (rootConfiguration : MoleculeRootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent marked root
        ).molecule.1.data) :
    MoleculeNonrootConfiguration d
        (definition514CanonicalSingleEmptyMarkedComponent marked root
          ).molecule.1.data → ℝ :=
  fun nonroot =>
    penrose (definition514MarkedOneLayerMolecule
        (definition514CanonicalSingleEmptyMarkedComponent marked root))
      (definition514MarkedEquation542Input d
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling
          (definition514CanonicalSingleEmptyMarkedComponent marked root
            ).molecule.1.data)
        (rootConfiguration, nonroot))

/-- The ambient actual Penrose integrand at the root configuration assembled
from the forward component roots. -/
noncomputable def definition514CanonicalMarkedAmbientPenroseIntegrand
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) :
    MoleculeNonrootConfiguration d marked.molecule.1.data → ℝ :=
  fun nonroot =>
    penrose (definition514MarkedOneLayerMolecule marked)
      (definition514MarkedEquation542Input d marked fA
        (cumulant.coherent.value marked.previousLabels))
      (assembleMoleculeConfiguration
        (MoleculeDataIso.canonicalNormalizedLineLabeling marked.molecule.1.data)
        (definition514RootConfigurationMeasurableEquiv marked.molecule
            marked.previousLabels d roots,
          nonroot))

/-- Exact carrier-level form of the still-missing arbitrary-input Penrose
operator product law (5.59), specialized only after the proved marked-input
identity.  This is deliberately an explicit hypothesis: neither cumulant
symmetry nor the class-average algebra implies it. -/
structure Definition514CanonicalMarkedEquation559Certificate
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d) : Prop where
  pointwise : ∀
      (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
      (nonroots :
        Definition514CanonicalMarkedComponentNonrootConfiguration d marked),
    definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked fA
        cumulant roots
      (definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
          marked.molecule marked.previousLabels d nonroots) =
      definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
          fA cumulant roots.1 nonroots.1 *
        ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
          definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
            fA cumulant root (roots.2 root) (nonroots.2 root)

/-- Under precisely the (5.59) pointwise certificate and componentwise `L¹`
hypotheses, the actual ambient nonroot integral factors over the genuine
component product carrier.  Ambient integrability is derived, not assumed. -/
theorem definition514CanonicalMarkedEquation560_fixedRoot_integral_factorization
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (certificate : Definition514CanonicalMarkedEquation559Certificate d
      penrose marked fA cumulant)
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (hretained : Integrable
      (definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
        fA cumulant roots.1))
    (hsingle : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Integrable
        (definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
          fA cumulant root (roots.2 root))) :
    Integrable
        (definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked
          fA cumulant roots) ∧
      (∫ nonroot,
        definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked
          fA cumulant roots nonroot) =
        (∫ nonroot,
          definition514CanonicalMarkedRetainedPenroseIntegrand d penrose
            marked fA cumulant roots.1 nonroot) *
      ∏ root :
              Definition514SingleRoot marked.molecule marked.previousLabels,
            ∫ nonroot,
              definition514CanonicalMarkedSinglePenroseIntegrand d penrose
                marked fA cumulant root (roots.2 root) nonroot := by
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data)) :=
    Measure.pi.sigmaFinite _
  haveI : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
        (definition514CanonicalSingleEmptyMarkedComponent marked root
          ).molecule.1.data)) :=
    fun _ => Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure
      (∀ root : Definition514SingleRoot marked.molecule marked.previousLabels,
        MoleculeNonrootConfiguration d
          (definition514CanonicalSingleEmptyMarkedComponent marked root
            ).molecule.1.data)) :=
    Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
      (definition514ComponentPart marked.molecule marked.previousLabels
        none).data)) := Measure.pi.sigmaFinite _
  haveI : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d
        (definition514ComponentPart marked.molecule marked.previousLabels
          (some root)).data)) := fun _ => Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure
      (∀ root : Definition514SingleRoot marked.molecule marked.previousLabels,
        MoleculeNonrootConfiguration d
          (definition514ComponentPart marked.molecule marked.previousLabels
            (some root)).data)) := Measure.pi.sigmaFinite _
  haveI : SFinite (volume : Measure (MoleculeNonrootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data)) :=
    @instSFiniteOfSigmaFinite _ _ _ ‹_›
  haveI : SFinite (volume : Measure
      (∀ root : Definition514SingleRoot marked.molecule marked.previousLabels,
        MoleculeNonrootConfiguration d
          (definition514CanonicalSingleEmptyMarkedComponent marked root
            ).molecule.1.data)) :=
    @instSFiniteOfSigmaFinite _ _ _ ‹_›
  let componentEquiv :=
    definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      marked.molecule marked.previousLabels d
  let separated :
      Definition514CanonicalMarkedComponentNonrootConfiguration d marked → ℝ :=
    fun nonroots =>
      definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
          fA cumulant roots.1 nonroots.1 *
        ∏ root,
          definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
            fA cumulant root (roots.2 root) (nonroots.2 root)
  have hseparated : Integrable separated (volume.prod volume) :=
    hretained.mul_prod (Integrable.fintype_prod_dep hsingle)
  have hproduct := integral_prod_mul (μ := volume) (ν := volume)
    (definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
      fA cumulant roots.1)
    (fun singles : ∀ root :
        Definition514SingleRoot marked.molecule marked.previousLabels,
        MoleculeNonrootConfiguration d
          (definition514CanonicalSingleEmptyMarkedComponent marked root
            ).molecule.1.data =>
      ∏ root,
        definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
          fA cumulant root (roots.2 root) (singles root))
  rw [integral_fintype_prod_volume_eq_prod] at hproduct
  have hmeasure :=
    (measurePreserving_definition514NormalizedComponentNonrootConfigurationMeasurableEquiv
      marked.molecule marked.previousLabels d).symm
  have hpullback : Integrable
      (fun nonroot => separated (componentEquiv.symm nonroot)) :=
    (hmeasure.integrable_comp_emb componentEquiv.symm.measurableEmbedding
      (g := separated)).mpr hseparated
  have hpointwise :
      definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked fA
          cumulant roots =
        fun nonroot => separated (componentEquiv.symm nonroot) := by
    funext nonroot
    have h := certificate.pointwise roots (componentEquiv.symm nonroot)
    rw [componentEquiv.apply_symm_apply] at h
    exact h
  rw [hpointwise]
  refine ⟨hpullback, ?_⟩
  exact (hmeasure.integral_comp' separated).trans hproduct

/-! ## Conditional factorization of the actual epsilon-weighted summand -/

/-- Componentwise `L¹` together with the exact (5.59) certificate supplies
the ambient equation-(5.42) integrability proof for every ambient root.
Surjectivity of the genuine root carrier equivalence is used to choose the
component roots; no ambient integrability premise is retained. -/
theorem definition514CanonicalMarkedDerivedAmbientIntegrable
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (certificate : Definition514CanonicalMarkedEquation559Certificate d
      penrose marked fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅)) :
    Definition514MarkedEquation542Integrable penrose marked fA
      (cumulant.coherent.value marked.previousLabels) := by
  intro ambientRoot
  obtain ⟨roots, rfl⟩ :=
    (definition514RootConfigurationMeasurableEquiv marked.molecule
      marked.previousLabels d).surjective ambientRoot
  have hretained : Integrable
      (definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
        fA cumulant roots.1) := by
    unfold definition514CanonicalMarkedRetainedPenroseIntegrand
    convert retainedIntegrable roots.1 using 1
  have hsingle : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Integrable
        (definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
          fA cumulant root (roots.2 root)) := by
    intro root
    unfold definition514CanonicalMarkedSinglePenroseIntegrand
    convert singleIntegrable root (roots.2 root) using 1
  have hambient :=
    (definition514CanonicalMarkedEquation560_fixedRoot_integral_factorization
      d penrose marked fA cumulant certificate roots hretained hsingle).1
  unfold definition514CanonicalMarkedAmbientPenroseIntegrand at hambient
  convert hambient using 1

/-- The strongest actual fixed-root conclusion available at this boundary.
Given the explicit equation-(5.59) certificate and the genuine marked
integrability hypotheses, the complete epsilon-weighted ambient Penrose
summand is the product of the retained marked summand and all normalized
empty-marked single summands.  Every factor is the production equation-(5.42)
definition; no abstract scalar surrogate is substituted. -/
theorem definition514CanonicalMarkedPenroseSummand_fixedRoot_factorization
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (certificate : Definition514CanonicalMarkedEquation559Certificate d
      penrose marked fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) :
    definition514MarkedEquation542PenroseSummand penrose marked epsilon fA
        (cumulant.coherent.value marked.previousLabels)
        (definition514CanonicalMarkedDerivedAmbientIntegrable d penrose marked
          fA cumulant certificate retainedIntegrable singleIntegrable)
        (definition514RootConfigurationMeasurableEquiv marked.molecule
          marked.previousLabels d roots) =
      definition514MarkedEquation542PenroseSummand penrose
          (definition514CanonicalRetainedMarkedExactFAtRoot marked) epsilon fA
          (cumulant.coherent.value marked.previousLabels) retainedIntegrable
          roots.1 *
        ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
          definition514MarkedEquation542PenroseSummand penrose
            (definition514CanonicalSingleEmptyMarkedComponent marked root)
            epsilon fA (cumulant.coherent.value ∅)
            (singleIntegrable root) (roots.2 root) := by
  have hretained : Integrable
      (definition514CanonicalMarkedRetainedPenroseIntegrand d penrose marked
        fA cumulant roots.1) := by
    unfold definition514CanonicalMarkedRetainedPenroseIntegrand
    convert retainedIntegrable roots.1 using 1
  have hsingle : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Integrable
        (definition514CanonicalMarkedSinglePenroseIntegrand d penrose marked
          fA cumulant root (roots.2 root)) := by
    intro root
    unfold definition514CanonicalMarkedSinglePenroseIntegrand
    convert singleIntegrable root (roots.2 root) using 1
  have hintegral :=
    (definition514CanonicalMarkedEquation560_fixedRoot_integral_factorization
      d penrose marked fA cumulant certificate roots hretained hsingle).2
  unfold definition514MarkedEquation542PenroseSummand
  change associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
      (∫ nonroot,
        definition514CanonicalMarkedAmbientPenroseIntegrand d penrose marked
          fA cumulant roots nonroot) = _
  rw [hintegral]
  rw [← definition514Residual_mul_prod_single_associatedIntegralEpsilonFactor_eq
    marked.molecule marked.previousLabels d hepsilon]
  rw [Finset.prod_mul_distrib]
  simp only [definition514CanonicalMarkedRetainedPenroseIntegrand,
    definition514CanonicalMarkedSinglePenroseIntegrand]
  ac_rfl

/-! ## Honest bridge to the abstract equation-(5.69) raw-term class algebra -/

/-- The retained production equation-(5.42) scalar at the selected canonical
component root coordinates. -/
noncomputable def definition514CanonicalMarkedRetainedPenroseSummand
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (integrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (root : MoleculeRootConfiguration d
      (definition514CanonicalRetainedMarkedExactFAtRoot marked).molecule.1.data) :
    ℝ :=
  definition514MarkedEquation542PenroseSummand penrose
    (definition514CanonicalRetainedMarkedExactFAtRoot marked) epsilon fA
    (cumulant.coherent.value marked.previousLabels) integrable root

/-- One discarded normalized single production equation-(5.42) scalar. -/
noncomputable def definition514CanonicalMarkedSinglePenroseSummand
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (integrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
      (cumulant.coherent.value ∅))
    (rootConfiguration : MoleculeRootConfiguration d
      (definition514CanonicalSingleEmptyMarkedComponent marked root
        ).molecule.1.data) : ℝ :=
  definition514MarkedEquation542PenroseSummand penrose
    (definition514CanonicalSingleEmptyMarkedComponent marked root) epsilon fA
    (cumulant.coherent.value ∅) integrable rootConfiguration

/-- Abstract scalar-average matching between physical-invariant raw terms and
the actual marked Penrose values, only at the canonical forward component
classes and fixed root coordinates.  These equalities are assumptions, not
consequences of (5.59).  The fields do not give pointwise raw-term provenance:
that separate identification, followed by the orbit/descent reindexing, is
still required for (5.61). -/
structure Definition514CanonicalMarkedPenroseClassAverageBridge
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked) where
  retainedRawTerm : LabeledMolecule → ℝ
  retainedInvariant : Remark513PhysicalInvariant retainedRawTerm
  singleRawTerm :
    Definition514SingleRoot marked.molecule marked.previousLabels →
      LabeledMolecule → ℝ
  singleInvariant : ∀ root, Remark513PhysicalInvariant (singleRawTerm root)
  retained_average_eq :
    definition514CanonicalMarkedEquation569ComponentClassAverage marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant none
        (definition514CanonicalMarkedEquation569ComponentClasses marked none) =
      definition514CanonicalMarkedRetainedPenroseSummand d penrose marked
        epsilon fA cumulant retainedIntegrable roots.1
  single_average_eq : ∀ root,
    definition514CanonicalMarkedEquation569ComponentClassAverage marked
        retainedRawTerm retainedInvariant singleRawTerm singleInvariant
        (some root)
        (definition514CanonicalMarkedEquation569ComponentClasses marked
          (some root)) =
      definition514CanonicalMarkedSinglePenroseSummand d penrose marked epsilon
        fA cumulant root (singleIntegrable root) (roots.2 root)

/-- The literal factorial/allocation term equals the product of the actual
retained and discarded Penrose component summands, conditional only on the
explicit class-average bridge above. -/
theorem definition514CanonicalMarkedEquation569Allocation_eq_penroseProduct
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (bridge : Definition514CanonicalMarkedPenroseClassAverageBridge d penrose
      marked epsilon fA cumulant retainedIntegrable singleIntegrable roots) :
    definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm marked
        bridge.retainedRawTerm bridge.retainedInvariant bridge.singleRawTerm
          bridge.singleInvariant =
      definition514CanonicalMarkedRetainedPenroseSummand d penrose marked
          epsilon fA cumulant retainedIntegrable roots.1 *
        ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
          definition514CanonicalMarkedSinglePenroseSummand d penrose marked
            epsilon fA cumulant root (singleIntegrable root) (roots.2 root) := by
  rw [definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm_eq_product]
  rw [Fintype.prod_option]
  rw [bridge.retained_average_eq]
  congr 1
  apply Fintype.prod_congr
  intro root
  exact bridge.single_average_eq root

/-- Carrier-exact endpoint joining the actual ambient Penrose summand to
the canonical forward raw-term fiber.  It does **not** reindex all ambient
classes and therefore is not equation (5.61). -/
theorem definition514CanonicalMarkedPenroseSummand_eq_canonicalClassFiberTerm
    (d : ℕ) (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514NormalizedRelabelingCoherentCumulant d)
    (certificate : Definition514CanonicalMarkedEquation559Certificate d
      penrose marked fA cumulant)
    (retainedIntegrable : Definition514MarkedEquation542Integrable penrose
      (definition514CanonicalRetainedMarkedExactFAtRoot marked) fA
      (cumulant.coherent.value marked.previousLabels))
    (singleIntegrable : ∀ root :
      Definition514SingleRoot marked.molecule marked.previousLabels,
      Definition514MarkedEquation542Integrable penrose
        (definition514CanonicalSingleEmptyMarkedComponent marked root) fA
        (cumulant.coherent.value ∅))
    (roots : Definition514CanonicalMarkedComponentRootConfiguration d marked)
    (bridge : Definition514CanonicalMarkedPenroseClassAverageBridge d penrose
      marked epsilon fA cumulant retainedIntegrable singleIntegrable roots) :
    definition514MarkedEquation542PenroseSummand penrose marked epsilon fA
        (cumulant.coherent.value marked.previousLabels)
        (definition514CanonicalMarkedDerivedAmbientIntegrable d penrose marked
          fA cumulant certificate retainedIntegrable singleIntegrable)
        (definition514RootConfigurationMeasurableEquiv marked.molecule
          marked.previousLabels d roots) =
      definition514CanonicalMarkedEquation569ActualClassFiberTerm marked
        bridge.retainedRawTerm bridge.retainedInvariant bridge.singleRawTerm
        bridge.singleInvariant
        (definition514CanonicalMarkedEquation569ActualClassFiber marked) := by
  calc
    _ = definition514CanonicalMarkedRetainedPenroseSummand d penrose marked
          epsilon fA cumulant retainedIntegrable roots.1 *
        ∏ root : Definition514SingleRoot marked.molecule marked.previousLabels,
          definition514CanonicalMarkedSinglePenroseSummand d penrose marked
            epsilon fA cumulant root (singleIntegrable root) (roots.2 root) :=
      definition514CanonicalMarkedPenroseSummand_fixedRoot_factorization d
        penrose marked epsilon hepsilon fA cumulant certificate
          retainedIntegrable singleIntegrable roots
    _ = definition514CanonicalMarkedEquation569ActualAmbientAllocationTerm marked
        bridge.retainedRawTerm bridge.retainedInvariant bridge.singleRawTerm
          bridge.singleInvariant :=
      (definition514CanonicalMarkedEquation569Allocation_eq_penroseProduct d
        penrose marked epsilon fA cumulant retainedIntegrable singleIntegrable
          roots bridge).symm
    _ = _ :=
      definition514CanonicalMarkedEquation569ActualAmbientTerm_eq_canonicalFiberTerm
        marked bridge.retainedRawTerm bridge.retainedInvariant
          bridge.singleRawTerm bridge.singleInvariant

end

end Boltzmann.HardSphere
