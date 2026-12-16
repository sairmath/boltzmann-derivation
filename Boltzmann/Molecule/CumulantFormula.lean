module

public import Boltzmann.Molecule.AssociatedIntegral
public import Boltzmann.Molecule.AssociatedTopologicalReduction
public import Boltzmann.Molecule.Definition320TError
public import Boltzmann.Molecule.Governing
public import Boltzmann.Statistical.GrandCanonical
public import Boltzmann.Statistical.HardSphereEvolution

/-!
# The cumulant formula in Proposition 3.25

This file gives a source-facing specification of Proposition 3.25 and
equations (3.14)-(3.20).  It does not assert the proposition.  The quantities
constructed later in Sections 4-5 are explicit inputs to the specification,
and the proposition itself is represented by the conjunction of named
predicates.

One of those predicates is not an equation of Proposition 3.25.  The convention
`E_empty = 1` is stated by the source where it sets up the expansion, in the
hypothesis of Proposition 5.16, and equation (3.15) does not repeat it; the
proof of Theorem 1 nevertheless uses it.  It is carried here so that the
specification says everything (3.15) needs to mean what the source uses it
for.

The molecule sums use exactly the five quotient types from Definition 3.20.
Each quotient class is equipped with a realization by the Definition 3.23
integrals.  Finite enumerations are explicit dependencies because finiteness
of the Definition 3.20 quotient types has not yet been proved in Lean.

Natural-number particle labels remain one-based.  Thus `[s]` is represented
literally by `Finset.Icc 1 s`, rather than by the zero-based coordinate type
`Fin s`.  The tensor factor in (3.15) is the product over `[s] \ H`, and every
condition `r(M) = H` is imposed on the root-label finset of the corresponding
Definition 3.3 quotient class.

The `L1` quantities are extended nonnegative integrals.  This avoids Lean's
fallback value for a nonintegrable Bochner integral while preserving the
paper's pointwise absolute value inside the norm.  The public
`Proposition325L1Finiteness` field records finiteness of every norm occurring
in (3.19)-(3.20), and `paperConfigurationL1NormReal` gives the corresponding
ordinary real-valued norm on precisely that domain.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open Boltzmann.Statistical
open MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

/-! ## One-based particle-label configurations -/

/-- The paper's one-based label set `[s] = {1, ..., s}`. -/
def paperParticleLabelSet (s : ℕ) : Finset ℕ :=
  Finset.Icc 1 s

/-- A phase configuration indexed by an arbitrary finite set of paper labels. -/
abbrev LabelConfiguration (d : ℕ) (labels : Finset ℕ) :=
  {label : ℕ // label ∈ labels} → Boltzmann.PhasePoint d

/-- The configuration denoted by `z_s`, with literal label carrier `[s]`. -/
abbrev PaperConfiguration (d s : ℕ) :=
  LabelConfiguration d (paperParticleLabelSet s)

/-- The finite carrier of subsets `H ⊆ [s]` in equation (3.15). -/
abbrev PaperLabelSubset (s : ℕ) :=
  {H : Finset ℕ // H ∈ (paperParticleLabelSet s).powerset}

/-- Labels in the literal complement `[s] \ H`. -/
abbrev PaperComplementLabel (s : ℕ) (H : Finset ℕ) :=
  {label : ℕ // label ∈ paperParticleLabelSet s ∧ label ∉ H}

/-- A one-based particle label belonging to `[s]`. -/
abbrev PaperParticleLabel (s : ℕ) :=
  {label : ℕ // label ∈ paperParticleLabelSet s}

/-- Restrict `z_s` to the coordinates in `H ⊆ [s]`. -/
def restrictPaperConfiguration {d s : ℕ} (H : PaperLabelSubset s)
    (z : PaperConfiguration d s) : LabelConfiguration d H.1 :=
  fun label ↦ z ⟨label.1, (Finset.mem_powerset.mp H.2) label.2⟩

/-- The tensor product `(f^A)^{⊗([s]\H)}` in equation (3.15). -/
def oneParticleTensorComplement {d s : ℕ}
    (f : Boltzmann.PhasePoint d → ℝ) (H : Finset ℕ)
    (z : PaperConfiguration d s) : ℝ :=
  ∏ label : PaperParticleLabel s,
    if label.1 ∈ H then 1 else f (z label)

/-- Transport a label-indexed configuration across equality of its label
finsets. -/
def castLabelConfiguration {d : ℕ} {first second : Finset ℕ}
    (h : first = second) :
    LabelConfiguration d first → LabelConfiguration d second :=
  h ▸ id

/-- Regard one phase point as the configuration on the singleton label set
`{1}` used by every class in `T_{Λ_ℓ}`. -/
def singletonOneConfiguration {d : ℕ} (z : Boltzmann.PhasePoint d) :
    LabelConfiguration d {1} :=
  fun _ ↦ z

/-- The standard zero-based coordinate `i : Fin s` represents the literal
paper label `i+1`. -/
def finToPaperParticleLabel {s : ℕ} (i : Fin s) : PaperParticleLabel s :=
  ⟨i.1 + 1, by
    simp only [paperParticleLabelSet, Finset.mem_Icc]
    omega⟩

/-- The exact one-based-label equivalence `[s] ≃ Fin s`, sending paper
label `j` to zero-based coordinate `j-1`. -/
def paperParticleLabelEquivFin (s : ℕ) : PaperParticleLabel s ≃ Fin s where
  toFun label := ⟨label.1 - 1, by
    have hlabel := Finset.mem_Icc.mp label.2
    omega⟩
  invFun := finToPaperParticleLabel
  left_inv label := by
    apply Subtype.ext
    have hlabel := Finset.mem_Icc.mp label.2
    simp only [finToPaperParticleLabel]
    omega
  right_inv i := by
    apply Fin.ext
    simp only [finToPaperParticleLabel]
    omega

/-- The measurable coordinate equivalence induced by
`paperParticleLabelEquivFin`. -/
def paperConfigurationMeasurableEquiv (d s : ℕ) :
    PaperConfiguration d s ≃ᵐ Boltzmann.Configuration d s :=
  MeasurableEquiv.piCongrLeft
    (fun _ : Fin s ↦ Boltzmann.PhasePoint d)
    (paperParticleLabelEquivFin s)

/-- Reindex a one-based paper configuration as the existing zero-based
`Boltzmann.Configuration` used by equation (1.11). -/
def paperConfigurationToConfiguration {d s : ℕ}
    (z : PaperConfiguration d s) : Boltzmann.Configuration d s :=
  paperConfigurationMeasurableEquiv d s z

@[simp] theorem paperConfigurationToConfiguration_apply
    {d s : ℕ} (z : PaperConfiguration d s) (i : Fin s) :
    paperConfigurationToConfiguration z i = z (finToPaperParticleLabel i) := by
  simp [paperConfigurationToConfiguration, paperConfigurationMeasurableEquiv,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    paperParticleLabelEquivFin]

/-- Evaluating the inverse coordinate change at a one-based paper label is
exactly evaluation at the corresponding zero-based `Fin` coordinate. -/
@[simp] theorem paperConfigurationMeasurableEquiv_symm_apply
    {d s : ℕ} (z : Boltzmann.Configuration d s)
    (label : PaperParticleLabel s) :
    (paperConfigurationMeasurableEquiv d s).symm z label =
      z (paperParticleLabelEquivFin s label) := by
  change
    (Equiv.piCongrLeft
      (fun _ : Fin s ↦ Boltzmann.PhasePoint d)
      (paperParticleLabelEquivFin s)).symm z label = _
  exact Equiv.piCongrLeft_symm_apply _ _ _ _

/-- Under the exact one-based-to-zero-based coordinate change, the empty-set
complement tensor in equation (3.15) is the ordinary product over `Fin s`. -/
theorem oneParticleTensorComplement_empty_symm_apply
    {d s : ℕ} (f : Boltzmann.PhasePoint d → ℝ)
    (z : Boltzmann.Configuration d s) :
    oneParticleTensorComplement f ∅
        ((paperConfigurationMeasurableEquiv d s).symm z) =
      ∏ i : Fin s, f (z i) := by
  classical
  unfold oneParticleTensorComplement
  simp only [paperConfigurationMeasurableEquiv_symm_apply]
  simp
  exact Equiv.prod_comp (paperParticleLabelEquivFin s) fun i ↦ f (z i)

/-- The one-based-to-zero-based coordinate map preserves the exact product
Lebesgue phase volume. -/
theorem measurePreserving_paperConfigurationToConfiguration (d s : ℕ) :
    MeasurePreserving
      (paperConfigurationToConfiguration :
        PaperConfiguration d s → Boltzmann.Configuration d s) := by
  exact MeasureTheory.volume_measurePreserving_piCongrLeft
    (fun _ : Fin s ↦ Boltzmann.PhasePoint d)
    (paperParticleLabelEquivFin s)

/-- The extended `L¹` norm on a paper-label configuration space. -/
def paperConfigurationL1Norm {d s : ℕ}
    (f : PaperConfiguration d s → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal |f z| ∂volume

/-- The extended `L¹` norm on an arbitrary label-indexed configuration space.

Equation (6.3) takes the `L¹` norm of the cumulant `E_H(ell*tau, z_H)`, whose
argument is indexed by `H` rather than by `[s]`, so the norm is needed at every
finite label set and not only at the initial segments. -/
def labelConfigurationL1Norm {d : ℕ} {H : Finset ℕ}
    (f : LabelConfiguration d H → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal |f z| ∂volume

/-- At the initial-segment label set the two norms are the same quantity, since
`PaperConfiguration` is that instance of `LabelConfiguration`. -/
theorem paperConfigurationL1Norm_eq_labelConfigurationL1Norm
    {d s : ℕ} (f : PaperConfiguration d s → ℝ) :
    paperConfigurationL1Norm f = labelConfigurationL1Norm f := rfl

/-- Finiteness needed to read the extended nonnegative integral as the
ordinary finite `L¹` norm printed in Proposition 3.25. -/
def PaperConfigurationHasFiniteL1 {d s : ℕ}
    (f : PaperConfiguration d s → ℝ) : Prop :=
  paperConfigurationL1Norm f ≠ ⊤

/-- The ordinary real `L¹` norm, valid on the public finiteness domain. -/
def paperConfigurationL1NormReal {d s : ℕ}
    (f : PaperConfiguration d s → ℝ) : ℝ :=
  (paperConfigurationL1Norm f).toReal

/-- Under explicit finiteness, the extended and ordinary `L¹` norms are
the same quantity under the canonical embedding. -/
theorem ofReal_paperConfigurationL1NormReal
    {d s : ℕ} {f : PaperConfiguration d s → ℝ}
    (hf : PaperConfigurationHasFiniteL1 f) :
    ENNReal.ofReal (paperConfigurationL1NormReal f) =
      paperConfigurationL1Norm f :=
  ENNReal.ofReal_toReal hf

/-- Finite extended `L¹` inequalities are equivalent to their ordinary
real-valued form. -/
theorem paperConfigurationL1NormReal_le_iff
    {d s : ℕ} {f g : PaperConfiguration d s → ℝ}
    (hf : PaperConfigurationHasFiniteL1 f)
    (hg : PaperConfigurationHasFiniteL1 g) :
    paperConfigurationL1NormReal f ≤ paperConfigurationL1NormReal g ↔
      paperConfigurationL1Norm f ≤ paperConfigurationL1Norm g :=
  ENNReal.toReal_le_toReal hf hg

/-- The one-based definition of the `L¹` norm is exactly the ordinary
configuration-space norm after the measure-preserving coordinate change. -/
theorem paperConfigurationL1Norm_eq_configuration
    {d s : ℕ} (f : PaperConfiguration d s → ℝ) :
    paperConfigurationL1Norm f =
      ∫⁻ z : Boltzmann.Configuration d s,
        ENNReal.ofReal
          |f ((paperConfigurationMeasurableEquiv d s).symm z)| ∂volume := by
  have h := ((measurePreserving_paperConfigurationToConfiguration d s).symm)
    |>.lintegral_comp_emb
      (paperConfigurationMeasurableEquiv d s).symm.measurableEmbedding
      (fun z ↦ ENNReal.ofReal |f z|)
  exact h.symm

/-- The paper-label `L¹` distance from an empty-complement tensor is exactly
the corresponding zero-based configuration integral. -/
theorem paperConfigurationL1Norm_sub_emptyTensor_eq_configuration
    {d s : ℕ} (F : PaperConfiguration d s → ℝ)
    (f : Boltzmann.PhasePoint d → ℝ) :
    paperConfigurationL1Norm
        (fun z ↦ F z - oneParticleTensorComplement f ∅ z) =
      ∫⁻ z : Boltzmann.Configuration d s,
        ENNReal.ofReal
          |F ((paperConfigurationMeasurableEquiv d s).symm z) -
            ∏ i : Fin s, f (z i)| ∂volume := by
  rw [paperConfigurationL1Norm_eq_configuration]
  simp_rw [oneParticleTensorComplement_empty_symm_apply]

/-- The `L¹` distance between two empty-complement tensors is exactly the
ordinary configuration-space distance between their `Fin s` products. -/
theorem paperConfigurationL1Norm_emptyTensor_sub_emptyTensor_eq_configuration
    {d s : ℕ} (f g : Boltzmann.PhasePoint d → ℝ) :
    paperConfigurationL1Norm
        (fun z : PaperConfiguration d s ↦ oneParticleTensorComplement f ∅ z -
          oneParticleTensorComplement g ∅ z) =
      ∫⁻ z : Boltzmann.Configuration d s,
        ENNReal.ofReal |∏ i : Fin s, f (z i) - ∏ i : Fin s, g (z i)|
          ∂volume := by
  rw [paperConfigurationL1Norm_eq_configuration]
  simp_rw [oneParticleTensorComplement_empty_symm_apply]

/-! ## Layer indices and the parameters `A_ℓ`, `Λ_ℓ` -/

/-- The exact finite interval `[0 : L]`. -/
abbrev CumulantLayerIndex (L : ℕ) :=
  {ell : ℕ // ell ∈ Finset.Icc 0 L}

/-- The exact finite interval `[L] = [1 : L]`. -/
abbrev PositiveCumulantLayerIndex (L : ℕ) :=
  {ell : ℕ // ell ∈ Finset.Icc 1 L}

/-- Numerical and time dependencies recalled in Proposition 3.25.

The sequences are natural-valued because they are used as cardinality caps
in Definition 3.20.  Equation (1.32) prints the real number
`A_L = |log epsilon|` without an integer-rounding convention.  Rather than
introducing an unconstrained conversion, `A_terminal_spec` records the exact
range semantics needed in every paper statement:
`s <= A_L` if and only if `(s : Real) <= |log epsilon|`.  This characterizes
the floor cap without making an invisible rounding choice.

The positivity fields retain consequences of Definition 1.6's “large” and
“sufficiently small” convention.  Its qualitative dependence and largeness
thresholds are not numerically specified by the paper; this structure is the
fixed-parameter slice after those choices, not a theorem constructing them. -/
structure Proposition325Parameters where
  scaleDimension : ℕ
  L : ℕ
  L_positive : 1 ≤ L
  tau : PositiveLayerWidth
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  epsilon_lt_one : epsilon < 1
  A : ℕ → ℕ
  A_positive : ∀ ell, ell ≤ L → 1 ≤ A ell
  Lambda : ℕ → ℕ
  A_terminal_spec : ∀ s : ℕ,
    s ≤ A L ↔ (s : ℝ) ≤ |Real.log epsilon|
  Lambda_eq : ∀ ell, ell ≤ L →
    Lambda ell = (A ell) ^ (10 * scaleDimension)
  A_previous_eq : ∀ ell, 1 ≤ ell → ell ≤ L →
    A (ell - 1) = (Lambda ell) ^ (10 * scaleDimension)
  Gamma : ℕ
  Gamma_positive : 1 ≤ Gamma
  Cstar : ℝ
  Cstar_positive : 0 < Cstar

namespace Proposition325Parameters

/-- The formula dimension agrees with the dimension used in equation (1.32). -/
def DimensionCompatible (parameters : Proposition325Parameters)
    (d : ℕ) : Prop :=
  parameters.scaleDimension = d

/-- The natural terminal cap lies below the real value printed in (1.32). -/
theorem A_terminal_cast_le_log (parameters : Proposition325Parameters) :
    (parameters.A parameters.L : ℝ) ≤ |Real.log parameters.epsilon| :=
  (parameters.A_terminal_spec (parameters.A parameters.L)).1 le_rfl

/-- The printed real terminal cap is strictly below the successor of its
natural cardinality cap.  Together with `A_terminal_cast_le_log`, this is the
floor characterization forced by `A_terminal_spec`. -/
theorem log_lt_A_terminal_succ (parameters : Proposition325Parameters) :
    |Real.log parameters.epsilon| <
      ((parameters.A parameters.L + 1 : ℕ) : ℝ) := by
  apply lt_of_not_ge
  intro hge
  have hnat : parameters.A parameters.L + 1 ≤ parameters.A parameters.L :=
    (parameters.A_terminal_spec
      (parameters.A parameters.L + 1)).2 hge
  exact (Nat.not_succ_le_self _ hnat)

/-- The time `ell * tau`. -/
def layerTime (parameters : Proposition325Parameters) (ell : ℕ) : ℝ≥0 :=
  (ell : ℝ≥0) * parameters.tau.1

/-- The final time `t_fin = L * tau`. -/
def finalTime (parameters : Proposition325Parameters) : ℝ≥0 :=
  parameters.layerTime parameters.L

/-- The predecessor `ell - 1` as an index in `[0 : L]`. -/
def previousLayer (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    CumulantLayerIndex parameters.L :=
  ⟨ell.1 - 1, by
    rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, (Nat.sub_le ell.1 1).trans
      (Finset.mem_Icc.mp ell.2).2⟩⟩

/-- Definition 3.20 parameters for `F_{Λ_ell}` and its two error classes,
under the exact terminal-cap range interpretation of equation (1.32). -/
def fParameters (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    MoleculeData.Definition320Parameters where
  ell := ell.1
  ell_positive := (Finset.mem_Icc.mp ell.2).1
  L := parameters.L
  ell_le_L := (Finset.mem_Icc.mp ell.2).2
  particleCap := parameters.A
  clusterCap := parameters.Lambda
  recollisionCap := parameters.Gamma

/-- Definition 3.20 parameters for `T_{Λ_ell}` and
`T_{Λ_ell}^{err}`, under the same terminal-cap interpretation. -/
def tParameters (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :
    MoleculeData.Definition320TParameters where
  ell := ell.1
  ell_positive := (Finset.mem_Icc.mp ell.2).1
  L := parameters.L
  ell_le_L := (Finset.mem_Icc.mp ell.2).2
  particleCap := parameters.A ell.1
  particleCap_positive := parameters.A_positive ell.1
    (Finset.mem_Icc.mp ell.2).2
  clusterCap := parameters.Lambda ell.1
  recollisionCap := parameters.Gamma

/-- The exponent `-2(d-1) Lambda_ell^2 A_ell` in equation (3.19). -/
def equation319Exponent (parameters : Proposition325Parameters)
    (d : ℕ) (ell : PositiveCumulantLayerIndex parameters.L) : ℤ :=
  -((2 * (d - 1) * (parameters.Lambda ell.1) ^ 2 *
    parameters.A ell.1 : ℕ) : ℤ)

/-- The exponent `-8(d-1) Lambda_ell` in equation (3.20). -/
def equation320Exponent (parameters : Proposition325Parameters)
    (d : ℕ) (ell : PositiveCumulantLayerIndex parameters.L) : ℤ :=
  -((8 * (d - 1) * parameters.Lambda ell.1 : ℕ) : ℤ)

/-- The positive equation-(3.19) prefactor as an extended nonnegative real. -/
def equation319Factor (parameters : Proposition325Parameters)
    (d : ℕ) (ell : PositiveCumulantLayerIndex parameters.L) : ℝ≥0∞ :=
  ENNReal.ofReal
    (parameters.epsilon ^ parameters.equation319Exponent d ell)

/-- The positive equation-(3.20) prefactor as an extended nonnegative real. -/
def equation320Factor (parameters : Proposition325Parameters)
    (d : ℕ) (ell : PositiveCumulantLayerIndex parameters.L) : ℝ≥0∞ :=
  ENNReal.ofReal
    (parameters.epsilon ^ parameters.equation320Exponent d ell)

end Proposition325Parameters

/-! ## Exact Definition 3.20 quotient classes -/

abbrev Proposition325FClass (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  Definition320F (parameters.fParameters ell)

abbrev Proposition325FErrorClass (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  Definition320FError (parameters.fParameters ell)

abbrev Proposition325TClass (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  Definition320T (parameters.tParameters ell)

abbrev Proposition325TErrorClass (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  Definition320TError (parameters.tParameters ell)

abbrev Proposition325FTruncationErrorClass
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) :=
  Definition320FTruncationError (parameters.fParameters ell)

/-! ## Root-label sets on Definition 3.3 quotient classes -/

/-- Exact structure/root-label equivalence preserves the finite root-label
set. -/
theorem rootLabelSet_eq_of_labeledMoleculeIso
    {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    source.labels.rootLabelSet source.data.layers =
      target.labels.rootLabelSet target.data.layers := by
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hroot, hline⟩ :=
      (source.labels.mem_rootLabelSet source.data.layers label).mp hlabel
    apply (target.labels.mem_rootLabelSet target.data.layers label).mpr
    refine ⟨iso.dataIso.incidenceIso.lineEquiv line,
      (iso.dataIso.isRootLine_iff line).mpr hroot, ?_⟩
    exact (iso.rootLabel_map line hroot).trans hline
  · intro hlabel
    obtain ⟨targetLine, hroot, hline⟩ :=
      (target.labels.mem_rootLabelSet target.data.layers label).mp hlabel
    let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm targetLine
    have hmapLine :
        iso.dataIso.incidenceIso.lineEquiv sourceLine = targetLine :=
      iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply targetLine
    have hsourceRoot : source.data.layers.IsRootLine sourceLine :=
      (iso.dataIso.isRootLine_iff sourceLine).mp (by
        simpa [hmapLine] using hroot)
    apply (source.labels.mem_rootLabelSet source.data.layers label).mpr
    refine ⟨sourceLine, hsourceRoot, ?_⟩
    exact (iso.rootLabel_map sourceLine hsourceRoot).symm.trans (by
      simpa [hmapLine] using hline)

/-- The root-label finset of a Definition 3.3 quotient class. -/
def classRootLabelSet {predicate : LabeledMolecule → Prop}
    (moleculeClass : Quotient (representativeSetoid predicate)) : Finset ℕ :=
  Quotient.lift
    (fun representative ↦
      representative.1.labels.rootLabelSet representative.1.data.layers)
    (by
      intro first second hequivalent
      rcases hequivalent with ⟨iso⟩
      exact rootLabelSet_eq_of_labeledMoleculeIso iso)
    moleculeClass

@[simp] theorem classRootLabelSet_mk
    {predicate : LabeledMolecule → Prop}
    (representative : {M : LabeledMolecule // predicate M}) :
    classRootLabelSet (Quotient.mk _ representative) =
      representative.1.labels.rootLabelSet representative.1.data.layers :=
  rfl

/-- A `T_{Λ_ell}` representative has the literal root-label set `{1}`. -/
theorem rootLabelSet_eq_singleton_one_of_isTRepresentative
    {parameters : MoleculeData.Definition320TParameters}
    {M : LabeledMolecule}
    (hM : MoleculeData.IsTRepresentative parameters M) :
    M.labels.rootLabelSet M.data.layers = {1} := by
  have hroot : MoleculeData.HasUniqueRootLabeledOne M := hM.2.2.2.1
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hlineRoot, hlineLabel⟩ :=
      (M.labels.mem_rootLabelSet M.data.layers label).mp hlabel
    simp only [Finset.mem_singleton]
    exact hlineLabel.symm.trans (hroot.2 line hlineRoot)
  · intro hlabel
    simp only [Finset.mem_singleton] at hlabel
    rcases hroot.1 with ⟨line, hlineRoot, _⟩
    apply (M.labels.mem_rootLabelSet M.data.layers label).mpr
    exact ⟨line, hlineRoot, (hroot.2 line hlineRoot).trans hlabel.symm⟩

/-- Root-line status is preserved by the certified O-creation used in
`T_{Λ_ell}^{err}`. -/
theorem OCreation.isRootLine_iff {source target : MoleculeData}
    (creation : OCreation source target)
    (line : target.incidence.Line) :
    target.layers.IsRootLine line ↔
      source.layers.IsRootLine (creation.lineEquiv line) := by
  unfold LayerData.IsRootLine
  rw [creation.finishLayer_map]
  exact (FinishLayer.cast_eq_rootSentinel_iff creation.bounds_eq
    (target.layers.finishLayer line)).symm

/-- A generated `T_{Λ_ell}^{err}` representative retains the literal
root-label set `{1}`. -/
theorem rootLabelSet_eq_singleton_one_of_isTErrorRepresentative
    {parameters : MoleculeData.Definition320TParameters}
    {M : LabeledMolecule}
    (hM : MoleculeData.IsTErrorRepresentative parameters M) :
    M.labels.rootLabelSet M.data.layers = {1} := by
  rcases hM with ⟨generation⟩
  have hsource := rootLabelSet_eq_singleton_one_of_isTRepresentative
    generation.source_isT
  ext label
  constructor
  · intro hlabel
    obtain ⟨line, hlineRoot, hlineLabel⟩ :=
      (M.labels.mem_rootLabelSet M.data.layers label).mp hlabel
    have hsourceRoot : generation.source.data.layers.IsRootLine
        (generation.created.creation.lineEquiv line) :=
      (generation.created.creation.isRootLine_iff line).mp hlineRoot
    have hsourceLabel : generation.source.labels
        (generation.created.creation.lineEquiv line) = label :=
      (generation.label_map line).symm.trans hlineLabel
    have hmem : label ∈ generation.source.labels.rootLabelSet
        generation.source.data.layers :=
      (generation.source.labels.mem_rootLabelSet
        generation.source.data.layers label).mpr
        ⟨_, hsourceRoot, hsourceLabel⟩
    rw [hsource] at hmem
    exact hmem
  · intro hlabel
    rw [← hsource] at hlabel
    obtain ⟨sourceLine, hsourceRoot, hsourceLabel⟩ :=
      (generation.source.labels.mem_rootLabelSet
        generation.source.data.layers label).mp hlabel
    let targetLine := generation.created.creation.lineEquiv.symm sourceLine
    have htargetRoot : M.data.layers.IsRootLine targetLine :=
      (generation.created.creation.isRootLine_iff targetLine).mpr (by
        simpa [targetLine] using hsourceRoot)
    apply (M.labels.mem_rootLabelSet M.data.layers label).mpr
    refine ⟨targetLine, htargetRoot, ?_⟩
    rw [generation.label_map]
    simpa [targetLine] using hsourceLabel

/-- Every class in `T_{Λ_ell}` has root-label set `{1}`. -/
theorem proposition325TClass_rootLabelSet
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (moleculeClass : Proposition325TClass parameters ell) :
    classRootLabelSet moleculeClass = {1} := by
  refine Quotient.inductionOn moleculeClass ?_
  intro representative
  exact rootLabelSet_eq_singleton_one_of_isTRepresentative
    representative.2

/-- Every class in `T_{Λ_ell}^{err}` has root-label set `{1}`. -/
theorem proposition325TErrorClass_rootLabelSet
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (moleculeClass : Proposition325TErrorClass parameters ell) :
    classRootLabelSet moleculeClass = {1} := by
  refine Quotient.inductionOn moleculeClass ?_
  intro representative
  exact rootLabelSet_eq_singleton_one_of_isTErrorRepresentative
    representative.2

/-! ## Definition 3.23 realizations of quotient-class integrals -/

/-- Convert external natural-label root coordinates into Definition 3.23's
root-line-indexed coordinates. -/
def rootConfigurationFromLabels {d : ℕ} (M : LabeledMolecule)
    {labels : Finset ℕ}
    (hlabels : M.labels.rootLabelSet M.data.layers = labels)
    (z : LabelConfiguration d labels) :
    MoleculeRootConfiguration d M.data :=
  fun root ↦ z ⟨M.labels root.1, by
    rw [← hlabels]
    exact (M.labels.mem_rootLabelSet M.data.layers _).mpr
      ⟨root.1, root.2, rfl⟩⟩

/-- The explicit Definition-3.17 context on which the associated integral
depends.  Its unique-prefix oracle remains a conditional interface: the
history-local construction and terminal-germ independence theorem are not
asserted here. -/
structure Definition317SemanticOracleDependency
    (d : ℕ) (data : MoleculeData) (epsilon : ℝ)
    (tau : PositiveLayerWidth) where
  context : GeneralMoleculePrescriptionContext d data epsilon tau.1

/-- A concrete representative together with Definition 3.17's conditional
oracle-based governing property, Definition 3.22's fixed local-clock
transcription of the reduction indicator, and every convergence hypothesis
required by Definition 3.23.

The prescription predicate is not replaceable by an unrelated dynamics, but
its history-reduction oracle is still an explicit unresolved dependency.
Likewise, the shifted certificate has the printed horizon and layer windows,
while its carrier-renumbering equivalence to ordinary Definition 3.8 remains
open.  This structure is therefore a realization interface, not an existence
or semantic-completeness theorem. -/
structure AssociatedIntegralRealization
    (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (M : LabeledMolecule) where
  definition317Oracle :
    Definition317SemanticOracleDependency d M.data epsilon tau
  flow : CertifiedMoleculePrescribedDynamics d M.data epsilon
    (definition317GeneralMoleculePrescriptionPredicate
      definition317Oracle.context)
  lowestLayerPositive : 1 ≤ M.data.layers.bounds.ellLo
  initialLinks : AdmissibleInitialLinkFactor (d := d) M.wellFormed
    flow.dynamics.labels epsilon
  convergence : AssociatedMoleculeIntegralConvergence flow
    (reducesByAssociatedTopologicalReductionCertificate
      d M.data epsilon tau) lowestLayerPositive tau fA initialLinks

namespace AssociatedIntegralRealization

/-- The fixed equation-(3.8) predicate using Definition 3.22's local-clock
shifted topological-reduction certificate. -/
abbrev reducesToM
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d} {M : LabeledMolecule}
    (_realization : AssociatedIntegralRealization d epsilon tau fA M) :
    TopologicallyReducesToM d M.data :=
  reducesByAssociatedTopologicalReductionCertificate d M.data epsilon tau

/-- The signed integral `IN_M`, expressed on the representative's external
root labels. -/
def signed {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d} {M : LabeledMolecule}
    (realization : AssociatedIntegralRealization d epsilon tau fA M)
    {labels : Finset ℕ}
    (hlabels : M.labels.rootLabelSet M.data.layers = labels)
    (z : LabelConfiguration d labels) : ℝ :=
  associatedMoleculeIntegral realization.flow realization.reducesToM
    realization.lowestLayerPositive tau fA realization.initialLinks
    realization.convergence (rootConfigurationFromLabels M hlabels z)

/-- The unsigned integral `|IN_M|`, expressed on the representative's
external root labels. -/
def absolute {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d} {M : LabeledMolecule}
    (realization : AssociatedIntegralRealization d epsilon tau fA M)
    {labels : Finset ℕ}
    (hlabels : M.labels.rootLabelSet M.data.layers = labels)
    (z : LabelConfiguration d labels) : ℝ :=
  absoluteAssociatedMoleculeIntegral realization.flow realization.reducesToM
    realization.lowestLayerPositive tau fA realization.initialLinks
    realization.convergence (rootConfigurationFromLabels M hlabels z)

end AssociatedIntegralRealization

/-- Any representative known to denote a quotient class has that class's
invariant root-label set. -/
theorem rootLabelSet_eq_class_of_represents
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (representative : LabeledMolecule)
    (satisfies : predicate representative)
    (represents : Quotient.mk _ ⟨representative, satisfies⟩ =
      moleculeClass) :
    representative.labels.rootLabelSet representative.data.layers =
      classRootLabelSet moleculeClass := by
  have h := congrArg classRootLabelSet represents
  simpa using h

/-- A Definition 3.20 quotient class and an explicitly realized,
representative-independent realization of Definition 3.23's two integrals.

`representativeIntegralOracle` supplies the conditional Definition 3.17
realization, fixed local-clock Definition-3.22 reduction certificate, and
convergence data for every representative of the class. The two independence
fields certify descent only for this coherent realization family; they do not
assert equality for unrelated choices of dynamics, history-reduction
interfaces, or convergence data. -/
structure MoleculeClassIntegralRealization
    (d : ℕ) (epsilon : ℝ) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    {predicate : LabeledMolecule → Prop}
    (moleculeClass : Quotient (representativeSetoid predicate)) where
  representative : LabeledMolecule
  satisfies : predicate representative
  represents : Quotient.mk _ ⟨representative, satisfies⟩ = moleculeClass
  representativeIntegralOracle :
    ∀ (other : LabeledMolecule) (otherSatisfies : predicate other)
      (_otherRepresents : Quotient.mk _ ⟨other, otherSatisfies⟩ =
        moleculeClass),
      AssociatedIntegralRealization d epsilon tau fA other
  oracleDescendedSigned :
    LabelConfiguration d (classRootLabelSet moleculeClass) → ℝ
  oracleDescendedAbsolute :
    LabelConfiguration d (classRootLabelSet moleculeClass) → ℝ
  signed_representation_independent :
    ∀ (other : LabeledMolecule) (otherSatisfies : predicate other)
      (otherRepresents : Quotient.mk _ ⟨other, otherSatisfies⟩ =
        moleculeClass)
      (z : LabelConfiguration d (classRootLabelSet moleculeClass)),
      (representativeIntegralOracle other otherSatisfies otherRepresents).signed
          (rootLabelSet_eq_class_of_represents other otherSatisfies
            otherRepresents) z =
        oracleDescendedSigned z
  absolute_representation_independent :
    ∀ (other : LabeledMolecule) (otherSatisfies : predicate other)
      (otherRepresents : Quotient.mk _ ⟨other, otherSatisfies⟩ =
        moleculeClass)
      (z : LabelConfiguration d (classRootLabelSet moleculeClass)),
      (representativeIntegralOracle other otherSatisfies otherRepresents).absolute
          (rootLabelSet_eq_class_of_represents other otherSatisfies
            otherRepresents) z =
        oracleDescendedAbsolute z

namespace MoleculeClassIntegralRealization

/-- The chosen representative has exactly the class's invariant root-label
set. -/
theorem representative_rootLabelSet
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (realization : MoleculeClassIntegralRealization d epsilon tau fA
      moleculeClass) :
    realization.representative.labels.rootLabelSet
        realization.representative.data.layers =
      classRootLabelSet moleculeClass := by
  exact rootLabelSet_eq_class_of_represents realization.representative
    realization.satisfies realization.represents

/-- The semantic-oracle realization selected for the displayed
representative. -/
def selectedIntegral
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (realization : MoleculeClassIntegralRealization d epsilon tau fA
      moleculeClass) :
    AssociatedIntegralRealization d epsilon tau fA
      realization.representative :=
  realization.representativeIntegralOracle realization.representative
    realization.satisfies realization.represents

/-- The selected representative computes the descended signed value. -/
theorem integral_signed_eq_descended
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (realization : MoleculeClassIntegralRealization d epsilon tau fA
      moleculeClass)
    (z : LabelConfiguration d (classRootLabelSet moleculeClass)) :
    realization.selectedIntegral.signed
        realization.representative_rootLabelSet z =
      realization.oracleDescendedSigned z :=
  realization.signed_representation_independent realization.representative
    realization.satisfies realization.represents z

/-- The selected representative computes the descended unsigned value. -/
theorem integral_absolute_eq_descended
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (realization : MoleculeClassIntegralRealization d epsilon tau fA
      moleculeClass)
    (z : LabelConfiguration d (classRootLabelSet moleculeClass)) :
    realization.selectedIntegral.absolute
        realization.representative_rootLabelSet z =
      realization.oracleDescendedAbsolute z :=
  realization.absolute_representation_independent realization.representative
    realization.satisfies realization.represents z

/-- The signed Definition 3.23 integral on the invariant root-label carrier
of the quotient class. -/
def signed
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (realization : MoleculeClassIntegralRealization d epsilon tau fA
      moleculeClass)
    (z : LabelConfiguration d (classRootLabelSet moleculeClass)) : ℝ :=
  realization.oracleDescendedSigned z

/-- The unsigned Definition 3.23 integral on the invariant root-label
carrier of the quotient class. -/
def absolute
    {d : ℕ} {epsilon : ℝ} {tau : PositiveLayerWidth}
    {fA : ApproximateOneParticleDensity d}
    {predicate : LabeledMolecule → Prop}
    {moleculeClass : Quotient (representativeSetoid predicate)}
    (realization : MoleculeClassIntegralRealization d epsilon tau fA
      moleculeClass)
    (z : LabelConfiguration d (classRootLabelSet moleculeClass)) : ℝ :=
  realization.oracleDescendedAbsolute z

end MoleculeClassIntegralRealization

/-! ## Explicit finite enumerations and integral families -/

/-- A duplicate-free finite enumeration of every element of a type. -/
structure FiniteEnumeration (alpha : Type*) where
  card : ℕ
  equiv : Fin card ≃ alpha

/-- Explicit finite enumerations of all five Definition 3.20 class types
used in Proposition 3.25. -/
structure Proposition325ClassEnumerations
    (parameters : Proposition325Parameters) where
  f : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325FClass parameters ell)
  fError : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325FErrorClass parameters ell)
  t : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325TClass parameters ell)
  tError : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325TErrorClass parameters ell)
  fTruncationError : ∀ ell : PositiveCumulantLayerIndex parameters.L,
    FiniteEnumeration (Proposition325FTruncationErrorClass parameters ell)

/-- Definition 3.23 realizations for every class in every molecule sum. -/
structure Proposition325IntegralRealizations
    (d : ℕ) (parameters : Proposition325Parameters)
    (fA : ApproximateOneParticleDensity d)
    (classes : Proposition325ClassEnumerations parameters) where
  f : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.f ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.f ell).equiv i)
  fError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.fError ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.fError ell).equiv i)
  t : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.t ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.t ell).equiv i)
  tError : ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.tError ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.tError ell).equiv i)
  fTruncationError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (i : Fin (classes.fTruncationError ell).card),
    MoleculeClassIntegralRealization d parameters.epsilon parameters.tau fA
      ((classes.fTruncationError ell).equiv i)

/-! ## The five exact molecule sums in (3.16)-(3.20) -/

/-- The signed sum over all `[M] ∈ T_{Λ_ell}` in equation (3.16). -/
def proposition325TSignedSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  ∑ i : Fin (classes.t ell).card,
    (integrals.t ell i).signed
      (castLabelConfiguration
        (proposition325TClass_rootLabelSet parameters ell
          ((classes.t ell).equiv i)).symm
        (singletonOneConfiguration z))

/-- The unsigned sum over all `[M] ∈ T_{Λ_ell}^{err}` in the error
bound of equation (3.16). -/
def proposition325TErrorAbsoluteSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (z : Boltzmann.PhasePoint d) : ℝ :=
  ∑ i : Fin (classes.tError ell).card,
    (integrals.tError ell i).absolute
      (castLabelConfiguration
        (proposition325TErrorClass_rootLabelSet parameters ell
          ((classes.tError ell).equiv i)).symm
        (singletonOneConfiguration z))

/-- The unsigned sum over `[M] ∈ F_{Λ_ell}` with the literal filter
`r(M) = H` in equation (3.17). -/
def proposition325FAbsoluteRootSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (H : Finset ℕ) (z : LabelConfiguration d H) : ℝ :=
  ∑ i : Fin (classes.f ell).card,
    if hroot : classRootLabelSet ((classes.f ell).equiv i) = H then
      (integrals.f ell i).absolute
        (castLabelConfiguration hroot.symm z)
    else 0

/-- The unsigned sum over `[M] ∈ F_{Λ_ell}^{err}` with
`r(M) = [s]` in equation (3.18). -/
def proposition325FErrorAbsoluteRootSum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : ℕ) (z : PaperConfiguration d s) : ℝ :=
  ∑ i : Fin (classes.fError ell).card,
    if hroot : classRootLabelSet ((classes.fError ell).equiv i) =
        paperParticleLabelSet s then
      (integrals.fError ell i).absolute
        (castLabelConfiguration hroot.symm z)
    else 0

/-- For one class in `F_{Λ_ell}^{trc.err}` with `r(M) = [s]`, the
`L¹` norm of its unsigned associated integral as a function of `z_s`. -/
def proposition325FTruncationClassL1
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L)
    (s : ℕ) (i : Fin (classes.fTruncationError ell).card) : ℝ≥0∞ :=
  if hroot : classRootLabelSet
      ((classes.fTruncationError ell).equiv i) = paperParticleLabelSet s then
    paperConfigurationL1Norm (fun z ↦
      (integrals.fTruncationError ell i).absolute
        (castLabelConfiguration hroot.symm z))
  else 0

/-- The inner class sum in equation (3.20), including exactly the condition
`[M] ∈ F_{Λ_ell}^{trc.err}, r(M) = [s]`. -/
def proposition325FTruncationErrorL1Sum
    {d : ℕ} {parameters : Proposition325Parameters}
    {fA : ApproximateOneParticleDensity d}
    {classes : Proposition325ClassEnumerations parameters}
    (integrals : Proposition325IntegralRealizations d parameters fA classes)
    (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin (classes.fTruncationError ell).card,
    proposition325FTruncationClassL1 integrals ell s i

/-! ## Section 4-5 quantities as explicit dependencies -/

/-- Real-valued data constructed later in Sections 4-5 and used by the
formulas in Proposition 3.25.

No definition of these quantities is guessed here.  The initial sector law
is tied directly to equation (1.7), while `f_s`, `tilde f_s`, `f_s^err`, the
cumulants, and the three `Err` terms are supplied with their exact arities. -/
structure Proposition325Dependencies
    (d : ℕ) (parameters : Proposition325Parameters) where
  initialOneParticleDensity : OneParticleProbabilityDensity d
  initialOneParticleDensityReal : Boltzmann.PhasePoint d → ℝ
  initialOneParticleDensityReal_nonnegative :
    ∀ z, 0 ≤ initialOneParticleDensityReal z
  initialOneParticleDensity_eq_ofReal : ∀ z,
    initialOneParticleDensity z =
      ENNReal.ofReal (initialOneParticleDensityReal z)
  initialSectorDensity : ∀ N : ℕ, ConfigurationDensity d N
  initialSectorDensity_eq : ∀ N,
    initialSectorDensity N = Statistical.initialSectorDensity
      parameters.epsilon initialOneParticleDensity
  correlation : ∀ s : ℕ, ℝ≥0 → PaperConfiguration d s → ℝ
  truncatedCorrelation : ∀ s : ℕ, ℝ≥0 → PaperConfiguration d s → ℝ
  truncationError : ∀ s : ℕ, PaperConfiguration d s → ℝ
  fA : ApproximateOneParticleDensity d
  fAError : ℝ≥0 → Boltzmann.PhasePoint d → ℝ
  cumulant : ∀ H : Finset ℕ, ℝ≥0 → LabelConfiguration d H → ℝ
  totalError : ∀ s : ℕ, ℝ≥0 → PaperConfiguration d s → ℝ
  errorOne : ∀ s : ℕ, ℝ≥0 → PaperConfiguration d s → ℝ
  errorTwo : ∀ s : ℕ, ℝ≥0 → PaperConfiguration d s → ℝ

/-- The fixed initial law in the hypothesis of Proposition 3.25.  The last
field is literally equation (1.7), including the grand-canonical partition
factor and the absence of a factorial inside `W_{0,N}`. -/
structure Proposition325InitialLaw
    (d : ℕ) (parameters : Proposition325Parameters) where
  oneParticleDensity : OneParticleProbabilityDensity d
  oneParticleDensityReal : Boltzmann.PhasePoint d → ℝ
  oneParticleDensityReal_nonnegative :
    ∀ z, 0 ≤ oneParticleDensityReal z
  oneParticleDensity_eq_ofReal : ∀ z,
    oneParticleDensity z = ENNReal.ofReal (oneParticleDensityReal z)
  W0 : ∀ N : ℕ, ConfigurationDensity d N
  W0_eq_equation17 : ∀ N,
    W0 N = Statistical.initialSectorDensity parameters.epsilon
      oneParticleDensity

/-- External flow data used only to realize the already-defined correlation
`f_s`.  This is not part of the printed equation-(1.7) hypothesis in
Proposition 3.25. -/
structure Proposition325OriginalFlowRealization (d : ℕ) where
  regularity : HardSphere.OriginalHardSphereRegularityInput
  dimension_at_least_two : 2 ≤ d

/-- The equation-(1.11) correlation obtained from an explicitly supplied
original hard-sphere flow realization and the equation-(1.7) initial law. -/
def proposition325ExactCorrelation
    {d : ℕ} {parameters : Proposition325Parameters}
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d)
    (s : ℕ) (t : ℝ≥0) (z : PaperConfiguration d s) : ℝ≥0∞ :=
  Statistical.rescaledCorrelation parameters.epsilon
    (Statistical.originalGrandCanonicalEvolution originalFlow.regularity
      originalFlow.dimension_at_least_two parameters.epsilon_positive
      initial.oneParticleDensity)
    s t (paperConfigurationToConfiguration z)

/-- The exact equation-(1.11) correlation, pulled back from paper labels to
`Fin s`, is exactly the existing zero-based rescaled correlation. -/
@[simp] theorem proposition325ExactCorrelation_symm_apply
    {d : ℕ} {parameters : Proposition325Parameters}
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d)
    (s : ℕ) (t : ℝ≥0)
    (z : Boltzmann.Configuration d s) :
    proposition325ExactCorrelation initial originalFlow s t
        ((paperConfigurationMeasurableEquiv d s).symm z) =
      Boltzmann.Statistical.rescaledCorrelation parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s t z := by
  unfold proposition325ExactCorrelation paperConfigurationToConfiguration
  rw [MeasurableEquiv.apply_symm_apply]

/-- A package of Section 4-5 dependencies uses the fixed initial law in the
proposition's hypothesis. -/
def Proposition325Dependencies.MatchesInitialLaw
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (initial : Proposition325InitialLaw d parameters) : Prop :=
  data.initialOneParticleDensity = initial.oneParticleDensity ∧
    data.initialOneParticleDensityReal = initial.oneParticleDensityReal ∧
    ∀ N, data.initialSectorDensity N = initial.W0 N

/-- A dependency package's real-valued `f_s` is the finite real realization
of equation (1.11) for the separately supplied original-flow data. -/
def Proposition325Dependencies.MatchesOriginalFlow
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d) : Prop :=
  (∀ (s : ℕ) (t : ℝ≥0) (z : PaperConfiguration d s),
      proposition325ExactCorrelation initial originalFlow s t z ≠ ⊤) ∧
    ∀ (s : ℕ) (t : ℝ≥0) (z : PaperConfiguration d s),
      data.correlation s t z =
        (proposition325ExactCorrelation initial originalFlow s t z).toReal

/-- A dependency package matching the original flow has the exact
zero-based equation-(1.11) correlation after the paper-coordinate pullback. -/
theorem Proposition325Dependencies.MatchesOriginalFlow.correlation_symm_apply
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h : data.MatchesOriginalFlow initial originalFlow)
    (s : ℕ) (t : ℝ≥0) (z : Boltzmann.Configuration d s) :
    data.correlation s t ((paperConfigurationMeasurableEquiv d s).symm z) =
      (Boltzmann.Statistical.rescaledCorrelation parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s t z).toReal := by
  rw [h.2 s t]
  simp

/-- The same match transports the public finiteness premise to every
zero-based configuration, so taking `toReal` loses no information there. -/
theorem Proposition325Dependencies.MatchesOriginalFlow.rescaledCorrelation_ne_top
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {initial : Proposition325InitialLaw d parameters}
    {originalFlow : Proposition325OriginalFlowRealization d}
    (h : data.MatchesOriginalFlow initial originalFlow)
    (s : ℕ) (t : ℝ≥0) (z : Boltzmann.Configuration d s) :
    Boltzmann.Statistical.rescaledCorrelation parameters.epsilon
        (Boltzmann.Statistical.originalGrandCanonicalEvolution
          originalFlow.regularity originalFlow.dimension_at_least_two
          parameters.epsilon_positive initial.oneParticleDensity)
        s t z ≠ ⊤ := by
  simpa using h.1 s t ((paperConfigurationMeasurableEquiv d s).symm z)

/-! ## Equations (3.14)-(3.20) as named predicates -/

/-- Equation (3.14) at `t_fin = L * tau`, for every positive
`s ≤ A_L`. -/
def Proposition325Equation314
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A parameters.L →
    ∀ z : PaperConfiguration d s,
      data.correlation s parameters.finalTime z =
        data.truncatedCorrelation s parameters.finalTime z +
          data.truncationError s z

/-- Equation (3.15), including the exact ranges `ell ∈ [0 : L]`,
`1 ≤ s ≤ A_ell`, and `H ⊆ [s]`. -/
def Proposition325Equation315
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (ell : CumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 → ∀ z : PaperConfiguration d s,
      data.truncatedCorrelation s (parameters.layerTime ell.1) z =
        (∑ H : PaperLabelSubset s,
          oneParticleTensorComplement
              (data.fA (parameters.layerTime ell.1)) H.1 z *
            data.cumulant H.1 (parameters.layerTime ell.1)
              (restrictPaperConfiguration H z)) +
          data.totalError s (parameters.layerTime ell.1) z

/-- The convention `E_empty = 1`.

Equation (3.15) sums over all subsets `H` of `[s]`, the empty one included, and
its term carries the tensor product over all of `[s]`.  For that term to *be*
the tensor product, the empty cumulant has to be one.

The source fixes this where it states the expansion -- "with `E_empty = 1` by
convention", in the hypothesis of Proposition 5.16 -- but equation (3.15) as
printed does not repeat it, and the proof of Theorem 1 on page 62 uses it when
it says the truncated correlation is close to `(f^A)^{tensor [s]}`.  So it is
recorded at exactly the discrete layer times of (3.15), as part of the
specification rather than left implicit. -/
def Proposition325EmptyCumulant
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (ell : CumulantLayerIndex parameters.L)
      (z : LabelConfiguration d (∅ : Finset ℕ)),
    data.cumulant ∅ (parameters.layerTime ell.1) z = (1 : ℝ)

/-- Equation (3.16): `f^A(0)=f_0`, its signed `T_{Λ_ell}` recurrence,
and the pointwise `T_{Λ_ell}^{err}` absolute bound with the exact
`|log epsilon|^{C*}` factor. -/
def Proposition325Equation316
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) : Prop :=
  (∀ z, data.fA 0 z = data.initialOneParticleDensityReal z) ∧
  ∀ (ell : PositiveCumulantLayerIndex parameters.L)
      (z : Boltzmann.PhasePoint d),
    data.fA (parameters.layerTime ell.1) z =
        proposition325TSignedSum integrals ell z +
          data.fAError (parameters.layerTime ell.1) z ∧
      |data.fAError (parameters.layerTime ell.1) z| ≤
        Real.rpow |Real.log parameters.epsilon| parameters.Cstar *
          proposition325TErrorAbsoluteSum integrals ell z

/-- Equation (3.17), for every positive layer, with the exact class filter
`r(M)=H`.  The `ell=0` estimate is intentionally absent because the paper
delegates it to Proposition 5.18. -/
def Proposition325Equation317
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) : Prop :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 →
    ∀ (H : PaperLabelSubset s) (z : LabelConfiguration d H.1),
      |data.cumulant H.1 (parameters.layerTime ell.1) z| ≤
        proposition325FAbsoluteRootSum integrals ell H.1 z

/-- The decomposition `Err = Err¹ + Err²`, the initial condition
`Err(0)=0`, and the pointwise estimate (3.18). -/
def Proposition325Equation318
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) : Prop :=
  (∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A 0 →
    ∀ z : PaperConfiguration d s, data.totalError s 0 z = 0) ∧
  (∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 → ∀ z : PaperConfiguration d s,
      data.totalError s (parameters.layerTime ell.1) z =
        data.errorOne s (parameters.layerTime ell.1) z +
          data.errorTwo s (parameters.layerTime ell.1) z) ∧
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 → ∀ z : PaperConfiguration d s,
      |data.errorOne s (parameters.layerTime ell.1) z| ≤
        proposition325FErrorAbsoluteRootSum integrals ell s z

/-- Finiteness of exactly the `L¹` quantities printed in equations
(3.19)-(3.20).

The ranges are deliberately kept separate: equation (3.19) uses
`s ≤ A_ell`, whereas equation (3.20) uses `s ≤ A_L` for every term in
its outer layer sum.  The class field concerns the individual norms inside
the molecule sum, as printed in (3.20), rather than only their finite sum. -/
structure Proposition325L1Finiteness
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) : Prop where
  equation319ErrorTwo :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A ell.1 →
        PaperConfigurationHasFiniteL1
          (data.errorTwo s (parameters.layerTime ell.1))
  equation319PreviousTotalError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A ell.1 →
        PaperConfigurationHasFiniteL1
          (data.totalError s
            (parameters.layerTime (parameters.previousLayer ell).1))
  equation320TruncationError :
    ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A parameters.L →
      PaperConfigurationHasFiniteL1 (data.truncationError s)
  equation320TruncationClass :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A parameters.L →
        ∀ i : Fin (classes.fTruncationError ell).card,
          proposition325FTruncationClassL1 integrals ell s i ≠ ⊤
  equation320PreviousTotalError :
    ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
      1 ≤ s → s ≤ parameters.A parameters.L →
        PaperConfigurationHasFiniteL1
          (data.totalError s
            (parameters.layerTime (parameters.previousLayer ell).1))

/-- Equation (3.19), with `Err²` on the left and the complete exponent
`-2(d-1)Lambda_ell^2 A_ell`. -/
def Proposition325Equation319
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters) : Prop :=
  ∀ (ell : PositiveCumulantLayerIndex parameters.L) (s : ℕ),
    1 ≤ s → s ≤ parameters.A ell.1 →
      paperConfigurationL1Norm
          (data.errorTwo s (parameters.layerTime ell.1)) ≤
        parameters.equation319Factor d ell *
          paperConfigurationL1Norm
            (data.totalError s
              (parameters.layerTime (parameters.previousLayer ell).1))

/-- Equation (3.20), including the outer sum `ell=1,...,L`, the inner sum
over `F_{Λ_ell}^{trc.err}` with `r(M)=[s]`, and the complete exponent
`-8(d-1)Lambda_ell`. -/
def Proposition325Equation320
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → s ≤ parameters.A parameters.L →
    paperConfigurationL1Norm (data.truncationError s) ≤
      ∑ ell : PositiveCumulantLayerIndex parameters.L,
        (proposition325FTruncationErrorL1Sum integrals ell s +
          parameters.equation320Factor d ell *
            paperConfigurationL1Norm
              (data.totalError s
                (parameters.layerTime (parameters.previousLayer ell).1)))

/-- The complete formula-and-estimate content of Proposition 3.25.

This is a specification structure, not a proof that the Section 4-5
dependencies or the finite class enumerations exist. -/
structure Proposition325Formulae
    {d : ℕ} {parameters : Proposition325Parameters}
    (data : Proposition325Dependencies d parameters)
    (classes : Proposition325ClassEnumerations parameters)
    (integrals : Proposition325IntegralRealizations d parameters data.fA
      classes) : Prop where
  l1Finiteness : Proposition325L1Finiteness data classes integrals
  equation314 : Proposition325Equation314 data
  equation315 : Proposition325Equation315 data
  emptyCumulant : Proposition325EmptyCumulant data
  equation316 : Proposition325Equation316 data classes integrals
  equation317 : Proposition325Equation317 data classes integrals
  equation318 : Proposition325Equation318 data classes integrals
  equation319 : Proposition325Equation319 data
  equation320 : Proposition325Equation320 data classes integrals

/-- The exact existence/quantifier packaging of the phrase "we can define
suitable quantities" in Proposition 3.25.

The original hard-sphere flow realization is an explicit external input, not
an existential conclusion: its construction has not yet been formalized.
This is only a named proposition.  No inhabitant is constructed here: doing
so is precisely the Section 4-5 proof, including finite enumeration of all
five Definition 3.20 quotient families and descent of Definition 3.23's
integrals to those classes. -/
def Proposition325Existence
    {d : ℕ} {parameters : Proposition325Parameters}
    (initial : Proposition325InitialLaw d parameters)
    (originalFlow : Proposition325OriginalFlowRealization d) : Prop :=
  parameters.DimensionCompatible d ∧
  ∃ (data : Proposition325Dependencies d parameters)
      (classes : Proposition325ClassEnumerations parameters)
      (integrals : Proposition325IntegralRealizations d parameters data.fA
        classes),
    data.MatchesInitialLaw initial ∧
      data.MatchesOriginalFlow initial originalFlow ∧
      Proposition325Formulae data classes integrals

namespace Proposition325Formulae

/-- Projection of the exact final-time decomposition (3.14). -/
theorem final_decomposition
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (formulae : Proposition325Formulae data classes integrals) :
    Proposition325Equation314 data :=
  formulae.equation314

/-- Projection of the exact cumulant expansion (3.15). -/
theorem cumulant_expansion
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (formulae : Proposition325Formulae data classes integrals) :
    Proposition325Equation315 data :=
  formulae.equation315

/-- Projection of all five estimates (3.16)-(3.20). -/
theorem estimates
    {d : ℕ} {parameters : Proposition325Parameters}
    {data : Proposition325Dependencies d parameters}
    {classes : Proposition325ClassEnumerations parameters}
    {integrals : Proposition325IntegralRealizations d parameters data.fA
      classes}
    (formulae : Proposition325Formulae data classes integrals) :
    Proposition325Equation316 data classes integrals ∧
      Proposition325Equation317 data classes integrals ∧
      Proposition325Equation318 data classes integrals ∧
      Proposition325Equation319 data ∧
      Proposition325Equation320 data classes integrals :=
  ⟨formulae.equation316, formulae.equation317, formulae.equation318,
    formulae.equation319, formulae.equation320⟩

end Proposition325Formulae

end

end Boltzmann.Molecule
