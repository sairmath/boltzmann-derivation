module

public import Boltzmann.HardSphere.Definition514MarkedComponentDecoderNaturality
public import Boltzmann.HardSphere.ExactPenroseEquation529CarrierExactFlowNaturality
public import Boltzmann.Molecule.AssociatedIntegralNaturality

/-!
# Marked equation-(5.42) summands and their exact covariance

Proposition 5.16 inserts a genuinely joint cumulant `E_H(z_H)` into the
Penrose operator, alongside the product of one-particle factors on
`p(M) \ H`.  This file records that input on the exact finite carriers of a
marked arbitrary-root Definition-5.7 representative and then performs the
literal non-root volume integral in (5.42).

The covariance theorem below uses precisely the relabelings allowed by
Definition 5.7(2c): the underlying marked isomorphism transports `H`, and
the non-root labels preserve their strict order inside each complete
component.  The target cumulant is the explicit pullback of the source
cumulant along the induced equivalence of the two marked label carriers.
No symmetry, operator covariance, integrability, or desired equality is
hidden in that pullback.

This is intentionally not a descent through the coarser C599 setoid.  The
paper states in Remark 5.13 that the raw Penrose summand is not constant on
molecule equivalence classes.  Equation (5.61) therefore needs the finite
normalized orbit average and its factorial normalization before a
`Quotient.lift` is mathematically available.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Exact carriers and the paper input -/

/-- The literal configuration carrier `z_H` for the marked label set. -/
abbrev Definition514MarkedLabelConfiguration
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :=
  {label : ℕ // label ∈ marked.previousLabels} → Boltzmann.PhasePoint d

/-- The fixed external root-coordinate carrier `z_Q`.  Unlike exact root
lines, this carrier is independent of the chosen marked representative. -/
abbrev Definition514RootLabelConfiguration (d : ℕ) (Q : Finset ℕ) :=
  {label : ℕ // label ∈ Q} → Boltzmann.PhasePoint d

/-- Pull a fixed configuration on the literal root-label set `Q` back to
the exact root-line carrier of a marked representative. -/
def definition514RootConfigurationOfLabels
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q) :
    MoleculeRootConfiguration d marked.molecule.1.data :=
  fun root ↦ z ⟨marked.molecule.1.labels root.1, by
    have hlabel : marked.molecule.1.labels root.1 ∈
        marked.molecule.1.labels.rootLabelSet
          marked.molecule.1.data.layers :=
      (marked.molecule.1.labels.mem_rootLabelSet
        marked.molecule.1.data.layers _).mpr ⟨root.1, root.2, rfl⟩
    rw [definition57ExactFAtRoot_rootLabelSet_eq marked.molecule] at hlabel
    exact hlabel⟩

/-- The unique particle line carrying one label in `H`. -/
noncomputable def definition514MarkedLineOfPreviousLabel
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (label : {label : ℕ // label ∈ marked.previousLabels}) :
    marked.molecule.1.data.incidence.Line :=
  ((marked.molecule.1.labels.linesLabeledByEquiv marked.previousLabels
    marked.previousLabels_subset).symm label).1

@[simp] theorem definition514MarkedLineOfPreviousLabel_label
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (label : {label : ℕ // label ∈ marked.previousLabels}) :
    marked.molecule.1.labels
        (definition514MarkedLineOfPreviousLabel marked label) = label.1 := by
  exact marked.molecule.1.labels.linesLabeledByEquiv_symm_label
    marked.previousLabels marked.previousLabels_subset label

/-- Restrict a complete canonical-chart configuration to the exact marked
label carrier `H`. -/
def definition514MarkedLabelConfigurationOfFull
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Boltzmann.Configuration d
      marked.molecule.1.data.incidence.lineCount) :
    Definition514MarkedLabelConfiguration d marked :=
  fun label ↦ z (definition514MarkedLineOfPreviousLabel marked label).val

/-- Regard an arbitrary-root exact-F representative as a one-layer molecule
without changing its labeled molecule or any carrier. -/
def definition514MarkedOneLayerMolecule
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q) :
    Definition57OneLayerMolecule ell where
  molecule := marked.molecule.1
  layer_positive := marked.molecule.2.1.1
  lowestLayer_eq := marked.molecule.2.1.2.1.1
  highestLayer_eq := marked.molecule.2.1.2.1.2

/-- The exact bracketed input of equation (5.42): the tensor power of the
single-particle factor on `p(M) \ H`, multiplied by the joint cumulant on
the literal `H` coordinates.  Canonical internal line coordinates are used;
the separate physical-label chart is not silently identified with them. -/
noncomputable def definition514MarkedEquation542Input
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ) :
    Definition57Function
      (Boltzmann.Configuration d
        marked.molecule.1.data.incidence.lineCount) :=
  fun z ↦
    (∏ line : marked.molecule.1.data.incidence.Line,
      if marked.molecule.1.labels line ∈ marked.previousLabels then
        1
      else
        fA (z line.val)) *
      EH (definition514MarkedLabelConfigurationOfFull d marked z)

/-! ## Marked order-preserving relabeling -/

/-- A simultaneous marked isomorphism satisfying exactly Footnote 8's
within-component order condition from Definition 5.7(2c). -/
structure Definition514MarkedOrderPreservingIso
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (source target : Definition514MarkedExactFAtRoot parameters ell Q) where
  markedIso : Definition514MarkedExactFAtRootIso source target
  order_within_component : ∀ first second,
    Definition57LinesInSameComponent source.molecule.1.data first second →
      source.molecule.1.labels second < source.molecule.1.labels first →
        target.molecule.1.labels
            (markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv second) <
          target.molecule.1.labels
            (markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv first)

namespace Definition514MarkedOrderPreservingIso

/-- Forget the marking law but retain exactly the carrier-exact
order-preserving relabeling required by equation (5.15). -/
def toDefinition57OrderPreservingNonrootRelabeling
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target) :
    Definition57OrderPreservingNonrootRelabeling
      source.molecule.1 target.molecule.1 where
  dataIso := iso.markedIso.moleculeIso.dataIso
  rootLabel_map := iso.markedIso.moleculeIso.rootLabel_map
  order_within_component := iso.order_within_component

/-- Exact equivalence of the two literal marked-label carriers.  It is
induced by the molecule line equivalence and the proved membership transport
law, not by an arbitrary permutation of natural numbers. -/
noncomputable def previousLabelEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target) :
    {label : ℕ // label ∈ source.previousLabels} ≃
      {label : ℕ // label ∈ target.previousLabels} := by
  let sourceLines :=
    {line : source.molecule.1.data.incidence.Line //
      line ∈ source.molecule.1.labels.linesLabeledBy source.previousLabels}
  let targetLines :=
    {line : target.molecule.1.data.incidence.Line //
      line ∈ target.molecule.1.labels.linesLabeledBy target.previousLabels}
  let lineEquiv : sourceLines ≃ targetLines :=
    { toFun := fun line ↦
        ⟨iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv line.1,
          (target.molecule.1.labels.mem_linesLabeledBy
            target.previousLabels _).mpr
            ((iso.markedIso.previous_mem_map line.1).mpr
              ((source.molecule.1.labels.mem_linesLabeledBy
                source.previousLabels line.1).mp line.2))⟩
      invFun := fun line ↦
        ⟨iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm line.1,
          (source.molecule.1.labels.mem_linesLabeledBy
            source.previousLabels _).mpr (by
            have htarget :=
              (target.molecule.1.labels.mem_linesLabeledBy
                target.previousLabels line.1).mp line.2
            let sourceLine :=
              iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv.symm line.1
            have hmap :
                iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv
                    sourceLine = line.1 :=
              iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv.apply_symm_apply
                line.1
            exact (iso.markedIso.previous_mem_map sourceLine).mp (by
              simpa [sourceLine, hmap] using htarget))⟩
      left_inv := by
        intro line
        apply Subtype.ext
        simp
      right_inv := by
        intro line
        apply Subtype.ext
        simp }
  exact
    (source.molecule.1.labels.linesLabeledByEquiv source.previousLabels
      source.previousLabels_subset).symm |>.trans
      (lineEquiv.trans
        (target.molecule.1.labels.linesLabeledByEquiv target.previousLabels
          target.previousLabels_subset))

/-- Pull a cumulant on the source marked labels to the target marked-label
configuration using the exact induced label equivalence. -/
def pullbackCumulant
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ) :
    Definition514MarkedLabelConfiguration d target → ℝ :=
  fun targetZ ↦ EH (fun sourceLabel ↦
    targetZ (iso.previousLabelEquiv sourceLabel))

/-- The induced label equivalence names exactly the transported unique
particle line. -/
@[simp] theorem lineOfPreviousLabel_previousLabelEquiv
    {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    (label : {label : ℕ // label ∈ source.previousLabels}) :
    definition514MarkedLineOfPreviousLabel target
        (iso.previousLabelEquiv label) =
      iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv
        (definition514MarkedLineOfPreviousLabel source label) := by
  apply target.molecule.1.labels.injective
  rw [definition514MarkedLineOfPreviousLabel_label]
  unfold previousLabelEquiv
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  rfl

/-- Restriction to the marked label coordinates commutes with the exact full
configuration transport. -/
theorem markedLabelConfiguration_natural
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    (targetZ : Boltzmann.Configuration d
      target.molecule.1.data.incidence.lineCount) :
    (fun sourceLabel ↦
      definition514MarkedLabelConfigurationOfFull d target targetZ
        (iso.previousLabelEquiv sourceLabel)) =
      definition514MarkedLabelConfigurationOfFull d source
        (iso.markedIso.moleculeIso.dataIso.configurationEquiv d targetZ) := by
  funext sourceLabel
  simp only [definition514MarkedLabelConfigurationOfFull,
    lineOfPreviousLabel_previousLabelEquiv,
    MoleculeDataIso.configurationEquiv_apply,
    MoleculeDataIso.lineFinEquiv_apply]
  rfl

/-- Pullback from the fixed external `Q` coordinates commutes with the root
configuration equivalence because Definition-3.3 isomorphisms preserve every
root physical label. -/
theorem rootConfigurationOfLabels_natural
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    (z : Definition514RootLabelConfiguration d Q) :
    iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d
        (definition514RootConfigurationOfLabels d target z) =
      definition514RootConfigurationOfLabels d source z := by
  funext root
  rw [MoleculeDataIso.rootConfigurationMeasurableEquiv_apply]
  unfold definition514RootConfigurationOfLabels
  apply congrArg z
  apply Subtype.ext
  exact iso.markedIso.moleculeIso.rootLabel_map root.1 root.2

/-- The complete equation-(5.42) input is the exact pullback of the target
input after simultaneously transporting the marking and the cumulant. -/
theorem markedEquation542Input_natural
    (d : ℕ) {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (targetZ : Boltzmann.Configuration d
      target.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d target fA
        (iso.pullbackCumulant d EH) targetZ =
      definition514MarkedEquation542Input d source fA EH
        (iso.markedIso.moleculeIso.dataIso.configurationEquiv d targetZ) := by
  let lineEquiv :=
    iso.markedIso.moleculeIso.dataIso.incidenceIso.lineEquiv
  have hproduct :
      (∏ line : source.molecule.1.data.incidence.Line,
        if source.molecule.1.labels line ∈ source.previousLabels then
          1
        else
          fA ((iso.markedIso.moleculeIso.dataIso.configurationEquiv d
            targetZ) line.val)) =
        ∏ line : target.molecule.1.data.incidence.Line,
          if target.molecule.1.labels line ∈ target.previousLabels then
            1
          else
            fA (targetZ line.val) := by
    apply Fintype.prod_equiv lineEquiv
    intro line
    have hmembership := iso.markedIso.previous_mem_map line
    simp only [MoleculeDataIso.configurationEquiv_apply,
      MoleculeDataIso.lineFinEquiv_apply]
    by_cases hsource :
        source.molecule.1.labels line ∈ source.previousLabels
    · have htarget : target.molecule.1.labels (lineEquiv line) ∈
          target.previousLabels := hmembership.mpr hsource
      simp [hsource, htarget]
    · have htarget : target.molecule.1.labels (lineEquiv line) ∉
          target.previousLabels := fun h ↦ hsource (hmembership.mp h)
      have hline : Identity.equivFin.symm line.val = line :=
        Identity.equivFin.symm_apply_apply line
      simp [hsource, htarget, hline, lineEquiv]
  unfold definition514MarkedEquation542Input
  rw [← hproduct]
  unfold pullbackCumulant
  rw [iso.markedLabelConfiguration_natural d targetZ]

end Definition514MarkedOrderPreservingIso

/-! ## The literal non-root integral in equation (5.42) -/

/-- Exact integrability domain of the marked equation-(5.42) summand, for
every remaining root configuration. -/
def Definition514MarkedEquation542Integrable
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ) : Prop :=
  ∀ root : MoleculeRootConfiguration d marked.molecule.1.data,
    Integrable
      (fun nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data ↦
        penrose (definition514MarkedOneLayerMolecule marked)
          (definition514MarkedEquation542Input d marked fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              marked.molecule.1.data)
            (root, nonroot)))

/-- The signed marked summand `I N^Pen_{M,H}` from equation (5.42), with its
literal epsilon exponent, exact non-root product volume, full Penrose
operator, tensor factor outside `H`, and joint cumulant on `z_H`. -/
noncomputable def definition514MarkedEquation542PenroseSummand
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (_integrable : Definition514MarkedEquation542Integrable
      penrose marked fA EH)
    (root : MoleculeRootConfiguration d marked.molecule.1.data) : ℝ :=
  associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
      penrose (definition514MarkedOneLayerMolecule marked)
        (definition514MarkedEquation542Input d marked fA EH)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            marked.molecule.1.data)
          (root, nonroot)) ∂volume

/-- Definitional expansion, exposing all exact carriers and the product
Lebesgue measure in the paper summand. -/
theorem definition514MarkedEquation542PenroseSummand_eq
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (integrable : Definition514MarkedEquation542Integrable
      penrose marked fA EH)
    (root : MoleculeRootConfiguration d marked.molecule.1.data) :
    definition514MarkedEquation542PenroseSummand penrose marked epsilon fA EH
        integrable root =
      associatedIntegralEpsilonFactor d marked.molecule.1.data epsilon *
        ∫ nonroot : MoleculeNonrootConfiguration d marked.molecule.1.data,
          penrose (definition514MarkedOneLayerMolecule marked)
            (definition514MarkedEquation542Input d marked fA EH)
            (assembleMoleculeConfiguration
              (MoleculeDataIso.canonicalNormalizedLineLabeling
                marked.molecule.1.data)
              (root, nonroot)) ∂volume :=
  rfl

/-- The marked summand as an actual scalar weight on the fixed paper root
coordinate carrier `z_Q`.  This is the codomain shape needed by a later
class average and `Quotient.lift`. -/
noncomputable def definition514MarkedEquation542PenroseWeight
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (integrable : Definition514MarkedEquation542Integrable
      penrose marked fA EH) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  fun z ↦
    definition514MarkedEquation542PenroseSummand penrose marked epsilon fA EH
      integrable (definition514RootConfigurationOfLabels d marked z)

/-- Equation (5.42) specialized to the factorized equation-(5.29)
realization.  This argument retains the certified Definition-3.22 associated
flow, its operator, the finite equation-(5.10) truncated-indicator factors,
and the finite `AL'(F)` noninteraction factors instead of replacing them by
an opaque scalar weight. -/
noncomputable def definition514MarkedEquation542FactorizedPenroseSummand
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (integrable : Definition514MarkedEquation542Integrable
      realization.toPresentation.artificialPenroseOperator marked fA EH)
    (root : MoleculeRootConfiguration d marked.molecule.1.data) : ℝ :=
  definition514MarkedEquation542PenroseSummand
    realization.toPresentation.artificialPenroseOperator marked epsilon fA EH
    integrable root

/-- The factorized equation-(5.29) specialization as a scalar function on
the fixed external root-label carrier. -/
noncomputable def definition514MarkedEquation542FactorizedPenroseWeight
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529CarrierExactFactorizedRealization
      d ell epsilon tau)
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (integrable : Definition514MarkedEquation542Integrable
      realization.toPresentation.artificialPenroseOperator marked fA EH) :
    Definition514RootLabelConfiguration d Q → ℝ :=
  fun z ↦
    definition514MarkedEquation542FactorizedPenroseSummand realization marked
      fA EH integrable (definition514RootConfigurationOfLabels d marked z)

namespace Definition514MarkedOrderPreservingIso

/-- The Penrose integrand commutes with a marked order-preserving
relabeling.  Operator covariance is discharged by carrier-exact equation
(5.15), while input and coordinate covariance are proved above. -/
theorem markedEquation542Integrand_natural
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (root : MoleculeRootConfiguration d target.molecule.1.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.1.data) :
    penrose (definition514MarkedOneLayerMolecule target)
        (definition514MarkedEquation542Input d target fA
          (iso.pullbackCumulant d EH))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            target.molecule.1.data)
          (root, nonroot)) =
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.1.data)
          (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
              d root,
            iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
              d nonroot)) := by
  let sourceOne := definition514MarkedOneLayerMolecule source
  let targetOne := definition514MarkedOneLayerMolecule target
  let relabeling := iso.toDefinition57OrderPreservingNonrootRelabeling
  let targetFull := assembleMoleculeConfiguration
    (MoleculeDataIso.canonicalNormalizedLineLabeling
      target.molecule.1.data) (root, nonroot)
  have hoperator := definition57Equation515CarrierExact_apply
    equation515 sourceOne targetOne relabeling
      (definition514MarkedEquation542Input d source fA EH) targetFull
  have hcoordinate :
      definition57MoleculeDataIsoConfigurationEquiv (d := d)
          iso.markedIso.moleculeIso.dataIso =
        iso.markedIso.moleculeIso.dataIso.configurationEquiv d := by
    apply Equiv.ext
    intro z
    funext index
    rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
      MoleculeDataIso.configurationEquiv_apply,
      MoleculeDataIso.lineFinEquiv_apply]
  have hinput :
      definition57RenameFunctionByMoleculeDataIso
          iso.markedIso.moleculeIso.dataIso
          (definition514MarkedEquation542Input d source fA EH) =
        definition514MarkedEquation542Input d target fA
          (iso.pullbackCumulant d EH) := by
    funext targetZ
    rw [definition57RenameFunctionByMoleculeDataIso_apply, hcoordinate]
    exact (iso.markedEquation542Input_natural d fA EH targetZ).symm
  change
    penrose (definition514MarkedOneLayerMolecule target)
        (definition57RenameFunctionByMoleculeDataIso
          iso.markedIso.moleculeIso.dataIso
          (definition514MarkedEquation542Input d source fA EH)) targetFull =
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (definition57MoleculeDataIsoConfigurationEquiv
          iso.markedIso.moleculeIso.dataIso targetFull) at hoperator
  dsimp only [definition514MarkedOneLayerMolecule] at hoperator
  rw [hinput] at hoperator
  rw [hcoordinate,
    iso.markedIso.moleculeIso.dataIso.configurationEquiv_assemble_canonical_target]
    at hoperator
  exact hoperator

/-- Integrability of the marked equation-(5.42) summand transports to the
target; it is derived from the source proof by the exact non-root measurable
equivalence and the pointwise covariance theorem. -/
theorem markedEquation542Integrable_natural
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      penrose source fA EH) :
    Definition514MarkedEquation542Integrable penrose target fA
      (iso.pullbackCumulant d EH) := by
  intro root
  let sourceRoot :=
    iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv d root
  let sourceIntegrand :
      MoleculeNonrootConfiguration d source.molecule.1.data → ℝ :=
    fun nonroot ↦
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling
            source.molecule.1.data)
          (sourceRoot, nonroot))
  have transportedIntegrable : Integrable
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.1.data ↦
        sourceIntegrand
          (iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
            d nonroot)) :=
    (iso.markedIso.moleculeIso.dataIso
      |>.integrable_comp_nonrootConfigurationMeasurableEquiv_iff
        d sourceIntegrand).2 (sourceIntegrable sourceRoot)
  have integrandEquality :
      (fun nonroot : MoleculeNonrootConfiguration d target.molecule.1.data ↦
        penrose (definition514MarkedOneLayerMolecule target)
          (definition514MarkedEquation542Input d target fA
            (iso.pullbackCumulant d EH))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.1.data)
            (root, nonroot))) =
        (fun nonroot : MoleculeNonrootConfiguration d target.molecule.1.data ↦
          sourceIntegrand
            (iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
              d nonroot)) := by
    funext nonroot
    exact iso.markedEquation542Integrand_natural equation515 fA EH root nonroot
  rw [integrandEquality]
  exact transportedIntegrable

/-- Full covariance of the marked equation-(5.42) summand, including the
epsilon exponent and the non-root product-volume change of variables.  The
root argument is transported by the exact root configuration equivalence. -/
theorem markedEquation542PenroseSummand_natural
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      penrose source fA EH)
    (root : MoleculeRootConfiguration d target.molecule.1.data) :
    definition514MarkedEquation542PenroseSummand penrose target epsilon fA
        (iso.pullbackCumulant d EH)
        (iso.markedEquation542Integrable_natural equation515 fA EH
          sourceIntegrable)
        root =
      definition514MarkedEquation542PenroseSummand penrose source epsilon fA
        EH sourceIntegrable
        (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
          d root) := by
  unfold definition514MarkedEquation542PenroseSummand
  rw [iso.markedIso.moleculeIso.dataIso.associatedIntegralEpsilonFactor_eq
    d epsilon]
  congr 1
  calc
    (∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule target)
          (definition514MarkedEquation542Input d target fA
            (iso.pullbackCumulant d EH))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              target.molecule.1.data)
            (root, nonroot)) ∂volume) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              source.molecule.1.data)
            (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
                d root,
              iso.markedIso.moleculeIso.dataIso.nonrootConfigurationMeasurableEquiv
                d nonroot)) ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with nonroot
        exact iso.markedEquation542Integrand_natural
          equation515 fA EH root nonroot
    _ = ∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling
              source.molecule.1.data)
            (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
              d root,
              nonroot)) ∂volume :=
      by
        let sourceIntegrand :
            MoleculeNonrootConfiguration d source.molecule.1.data → ℝ :=
          fun sourceNonroot ↦
            penrose (definition514MarkedOneLayerMolecule source)
              (definition514MarkedEquation542Input d source fA EH)
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling
                  source.molecule.1.data)
                (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
                    d root,
                  sourceNonroot))
        simpa only [sourceIntegrand] using
          (iso.markedIso.moleculeIso.dataIso
            |>.integral_comp_nonrootConfigurationMeasurableEquiv
              d sourceIntegrand)

/-- Pointwise equality of the two scalar weights on the same fixed `z_Q`
carrier.  This is the strongest raw-weight invariance supplied by
Definition 5.7(2c): it applies to marked order-preserving relabelings, not
to every relation witness in the coarser C599 quotient. -/
theorem markedEquation542PenroseWeight_natural
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {penrose : Definition57CarrierExactPenroseFamily d ell}
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      penrose source fA EH)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542PenroseWeight penrose target epsilon fA
        (iso.pullbackCumulant d EH)
        (iso.markedEquation542Integrable_natural equation515 fA EH
          sourceIntegrable)
        z =
      definition514MarkedEquation542PenroseWeight penrose source epsilon fA EH
        sourceIntegrable z := by
  unfold definition514MarkedEquation542PenroseWeight
  have h := iso.markedEquation542PenroseSummand_natural equation515 epsilon
    fA EH sourceIntegrable
      (definition514RootConfigurationOfLabels d target z)
  rw [iso.rootConfigurationOfLabels_natural d z] at h
  exact h

/-- The factorized equation-(5.29) marked summand is covariant from only
flow-map conjugacy and factorwise naturality.  In particular, covariance of
the assembled Penrose operator is derived by the existing equation-(5.29)
theorem and is not supplied as a same-named hypothesis. -/
theorem markedEquation542FactorizedPenroseSummand_natural
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {realization :
      Definition510Equation529CarrierExactFactorizedRealization
        d ell epsilon tau}
    (natural : Definition510Equation529CarrierExactFactorizedNaturality
      realization)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      realization.toPresentation.artificialPenroseOperator source fA EH)
    (root : MoleculeRootConfiguration d target.molecule.1.data) :
    definition514MarkedEquation542FactorizedPenroseSummand realization target
        fA (iso.pullbackCumulant d EH)
        (iso.markedEquation542Integrable_natural
          natural.artificialPenroseOperator_equation515 fA EH
          sourceIntegrable)
        root =
      definition514MarkedEquation542FactorizedPenroseSummand realization source
        fA EH sourceIntegrable
        (iso.markedIso.moleculeIso.dataIso.rootConfigurationMeasurableEquiv
          d root) :=
  iso.markedEquation542PenroseSummand_natural
    natural.artificialPenroseOperator_equation515 epsilon fA EH
      sourceIntegrable root

/-- The same fixed-`Q` scalar-weight equality for the complete factorized
equation-(5.29) realization. -/
theorem markedEquation542FactorizedPenroseWeight_natural
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}
    {Q : Finset ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedOrderPreservingIso source target)
    {realization :
      Definition510Equation529CarrierExactFactorizedRealization
        d ell epsilon tau}
    (natural : Definition510Equation529CarrierExactFactorizedNaturality
      realization)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (sourceIntegrable : Definition514MarkedEquation542Integrable
      realization.toPresentation.artificialPenroseOperator source fA EH)
    (z : Definition514RootLabelConfiguration d Q) :
    definition514MarkedEquation542FactorizedPenroseWeight realization target
        fA (iso.pullbackCumulant d EH)
        (iso.markedEquation542Integrable_natural
          natural.artificialPenroseOperator_equation515 fA EH
          sourceIntegrable)
        z =
      definition514MarkedEquation542FactorizedPenroseWeight realization source
        fA EH sourceIntegrable z :=
  iso.markedEquation542PenroseWeight_natural
    natural.artificialPenroseOperator_equation515 epsilon fA EH
      sourceIntegrable z

end Definition514MarkedOrderPreservingIso

end

end Boltzmann.HardSphere
