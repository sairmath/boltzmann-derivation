module

public import Boltzmann.HardSphere.ExactPenroseEquation529DataEquation515
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# The (5.42) weight under a marked isomorphism that renames the roots

Locked source: arXiv:2408.07818v3, equation (5.42), printed page 50;
equations (5.58)-(5.63) and Definition 3.20(3), printed pages 31 and 52-53.

Equations (5.62)-(5.63) evaluate the single component `M_ℓ(r)` of `M_ℓ`, whose
root carries the label `r`, as a class of `T_Λℓ`, whose representatives carry
the root label `1`.  That identification is a Definition-3.3 isomorphism which
renames a root, and the evaluation point travels with it: both sides are read
at `z_r`.

The naturality chain of `Definition514MarkedPenroseSummandNaturality.lean`
proves the (5.42) weight invariant under marked isomorphisms with a common
root-label set; every step of it except the root-coordinate one uses only the
molecule-data isomorphism and the transport of the marking.  This file
restates those steps for a marked isomorphism between representatives with
*different* root-label sets, and proves the weight identity with the
root-coordinate step replaced by the hypothesis that the two evaluation points
correspond.  The Penrose input is the root-moving equation (5.15) of
`ExactPenroseEquation529DataEquation515.lean` at the single pair involved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ}

/-- A Definition-3.3 isomorphism of marked representatives that transports the
marking but may rename the roots. -/
structure Definition514MarkedDataIso {Q Q' : Finset ℕ}
    (source : Definition514MarkedExactFAtRoot parameters ell Q)
    (target : Definition514MarkedExactFAtRoot parameters ell Q') where
  /-- The molecule-data isomorphism. -/
  dataIso : MoleculeDataIso source.molecule.1.data target.molecule.1.data
  /-- The literal previous-label marking is transported. -/
  previous_mem_map : ∀ line,
    target.molecule.1.labels (dataIso.incidenceIso.lineEquiv line) ∈
        target.previousLabels ↔
      source.molecule.1.labels line ∈ source.previousLabels

namespace Definition514MarkedDataIso

variable {Q Q' : Finset ℕ}
  {source : Definition514MarkedExactFAtRoot parameters ell Q}
  {target : Definition514MarkedExactFAtRoot parameters ell Q'}
  (iso : Definition514MarkedDataIso source target)

/-- A printed marked isomorphism is one of these. -/
def ofMarkedIso {source target : Definition514MarkedExactFAtRoot parameters ell Q}
    (iso : Definition514MarkedExactFAtRootIso source target) :
    Definition514MarkedDataIso source target where
  dataIso := iso.moleculeIso.dataIso
  previous_mem_map := iso.previous_mem_map

/-- Exact equivalence of the two literal marked-label carriers, induced by the
line equivalence and the transported marking. -/
noncomputable def previousLabelEquiv :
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
        ⟨iso.dataIso.incidenceIso.lineEquiv line.1,
          (target.molecule.1.labels.mem_linesLabeledBy
            target.previousLabels _).mpr
            ((iso.previous_mem_map line.1).mpr
              ((source.molecule.1.labels.mem_linesLabeledBy
                source.previousLabels line.1).mp line.2))⟩
      invFun := fun line ↦
        ⟨iso.dataIso.incidenceIso.lineEquiv.symm line.1,
          (source.molecule.1.labels.mem_linesLabeledBy
            source.previousLabels _).mpr (by
            have htarget :=
              (target.molecule.1.labels.mem_linesLabeledBy
                target.previousLabels line.1).mp line.2
            let sourceLine := iso.dataIso.incidenceIso.lineEquiv.symm line.1
            have hmap : iso.dataIso.incidenceIso.lineEquiv sourceLine = line.1 :=
              iso.dataIso.incidenceIso.lineEquiv.apply_symm_apply line.1
            exact (iso.previous_mem_map sourceLine).mp (by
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

/-- Pull a cumulant on the source marked labels to the target carrier. -/
def pullbackCumulant (d : ℕ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ) :
    Definition514MarkedLabelConfiguration d target → ℝ :=
  fun targetZ ↦ EH (fun sourceLabel ↦ targetZ (iso.previousLabelEquiv sourceLabel))

@[simp] theorem lineOfPreviousLabel_previousLabelEquiv
    (label : {label : ℕ // label ∈ source.previousLabels}) :
    definition514MarkedLineOfPreviousLabel target (iso.previousLabelEquiv label) =
      iso.dataIso.incidenceIso.lineEquiv
        (definition514MarkedLineOfPreviousLabel source label) := by
  apply target.molecule.1.labels.injective
  rw [definition514MarkedLineOfPreviousLabel_label]
  unfold previousLabelEquiv
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  rfl

theorem markedLabelConfiguration_natural (d : ℕ)
    (targetZ : Boltzmann.Configuration d target.molecule.1.data.incidence.lineCount) :
    (fun sourceLabel ↦
      definition514MarkedLabelConfigurationOfFull d target targetZ
        (iso.previousLabelEquiv sourceLabel)) =
      definition514MarkedLabelConfigurationOfFull d source
        (iso.dataIso.configurationEquiv d targetZ) := by
  funext sourceLabel
  simp only [definition514MarkedLabelConfigurationOfFull,
    lineOfPreviousLabel_previousLabelEquiv,
    MoleculeDataIso.configurationEquiv_apply, MoleculeDataIso.lineFinEquiv_apply]
  rfl

/-- The (5.42) input is the pullback of the target input. -/
theorem markedEquation542Input_natural (d : ℕ)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (targetZ : Boltzmann.Configuration d target.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d target fA (iso.pullbackCumulant d EH) targetZ =
      definition514MarkedEquation542Input d source fA EH
        (iso.dataIso.configurationEquiv d targetZ) := by
  let lineEquiv := iso.dataIso.incidenceIso.lineEquiv
  have hproduct :
      (∏ line : source.molecule.1.data.incidence.Line,
        if source.molecule.1.labels line ∈ source.previousLabels then 1
        else fA ((iso.dataIso.configurationEquiv d targetZ) line.val)) =
        ∏ line : target.molecule.1.data.incidence.Line,
          if target.molecule.1.labels line ∈ target.previousLabels then 1
          else fA (targetZ line.val) := by
    apply Fintype.prod_equiv lineEquiv
    intro line
    have hmembership := iso.previous_mem_map line
    simp only [MoleculeDataIso.configurationEquiv_apply, MoleculeDataIso.lineFinEquiv_apply]
    by_cases hsource : source.molecule.1.labels line ∈ source.previousLabels
    · have htarget : target.molecule.1.labels (lineEquiv line) ∈ target.previousLabels :=
        hmembership.mpr hsource
      simp [hsource, htarget]
    · have htarget : target.molecule.1.labels (lineEquiv line) ∉ target.previousLabels :=
        fun h ↦ hsource (hmembership.mp h)
      have hline : Identity.equivFin.symm line.val = line :=
        Identity.equivFin.symm_apply_apply line
      simp [hsource, htarget, hline, lineEquiv]
  unfold definition514MarkedEquation542Input
  rw [← hproduct]
  unfold pullbackCumulant
  rw [iso.markedLabelConfiguration_natural d targetZ]

/-- The coordinate equivalence of the data isomorphism in the shape used by
the Penrose statement. -/
theorem configurationEquiv_eq (d : ℕ) :
    definition57MoleculeDataIsoConfigurationEquiv (d := d) iso.dataIso =
      iso.dataIso.configurationEquiv d := by
  apply Equiv.ext
  intro z
  funext index
  rw [definition57MoleculeDataIsoConfigurationEquiv_apply,
    MoleculeDataIso.configurationEquiv_apply, MoleculeDataIso.lineFinEquiv_apply]

variable {penrose : Definition57CarrierExactPenroseFamily d ell}

/-- The (5.42) integrand transported by a root-renaming marked isomorphism. -/
theorem markedEquation542Integrand_natural
    (h515 : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule source)
      (target := definition514MarkedOneLayerMolecule target) iso.dataIso)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (root : MoleculeRootConfiguration d target.molecule.1.data)
    (nonroot : MoleculeNonrootConfiguration d target.molecule.1.data) :
    penrose (definition514MarkedOneLayerMolecule target)
        (definition514MarkedEquation542Input d target fA (iso.pullbackCumulant d EH))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling target.molecule.1.data)
          (root, nonroot)) =
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
          (iso.dataIso.rootConfigurationMeasurableEquiv d root,
            iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
  have hinput :
      definition57RenameFunctionByMoleculeDataIso iso.dataIso
          (definition514MarkedEquation542Input d source fA EH) =
        definition514MarkedEquation542Input d target fA (iso.pullbackCumulant d EH) := by
    funext targetZ
    rw [definition57RenameFunctionByMoleculeDataIso_apply, iso.configurationEquiv_eq d]
    exact (iso.markedEquation542Input_natural d fA EH targetZ).symm
  have hstep : penrose (definition514MarkedOneLayerMolecule target)
        (definition514MarkedEquation542Input d target fA (iso.pullbackCumulant d EH))
        (assembleMoleculeConfiguration
          (MoleculeDataIso.canonicalNormalizedLineLabeling target.molecule.1.data)
          (root, nonroot)) =
      penrose (definition514MarkedOneLayerMolecule source)
        (definition514MarkedEquation542Input d source fA EH)
        (definition57MoleculeDataIsoConfigurationEquiv iso.dataIso
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling target.molecule.1.data)
            (root, nonroot))) := by
    rw [← hinput]
    exact h515.apply (definition514MarkedEquation542Input d source fA EH) _
  rw [hstep, iso.configurationEquiv_eq d,
    iso.dataIso.configurationEquiv_assemble_canonical_target]
  rfl

/-- **The (5.42) weight under a root-renaming marked isomorphism.**  The two
evaluation points are required to correspond, which is what "evaluated at
`z_r`" means on both sides of (5.62)-(5.63). -/
theorem uncheckedPenroseWeight_eq_of_rootAgreement
    (h515 : Definition57Equation515DataAtPair penrose
      (source := definition514MarkedOneLayerMolecule source)
      (target := definition514MarkedOneLayerMolecule target) iso.dataIso)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (EH : Definition514MarkedLabelConfiguration d source → ℝ)
    (z : Definition514RootLabelConfiguration d Q)
    (z' : Definition514RootLabelConfiguration d Q')
    (hroot : iso.dataIso.rootConfigurationMeasurableEquiv d
          (definition514RootConfigurationOfLabels d target z') =
        definition514RootConfigurationOfLabels d source z) :
    definition514MarkedEquation542UncheckedPenroseWeight penrose target epsilon fA
        (iso.pullbackCumulant d EH) z' =
      definition514MarkedEquation542UncheckedPenroseWeight penrose source epsilon fA EH z := by
  unfold definition514MarkedEquation542UncheckedPenroseWeight
  rw [iso.dataIso.associatedIntegralEpsilonFactor_eq d epsilon]
  congr 1
  calc
    (∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule target)
          (definition514MarkedEquation542Input d target fA (iso.pullbackCumulant d EH))
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling target.molecule.1.data)
            (definition514RootConfigurationOfLabels d target z', nonroot))) =
      ∫ nonroot : MoleculeNonrootConfiguration d target.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
            (definition514RootConfigurationOfLabels d source z,
              iso.dataIso.nonrootConfigurationMeasurableEquiv d nonroot)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun nonroot => ?_)
        rw [← hroot]
        exact iso.markedEquation542Integrand_natural h515 fA EH _ nonroot
    _ = ∫ nonroot : MoleculeNonrootConfiguration d source.molecule.1.data,
        penrose (definition514MarkedOneLayerMolecule source)
          (definition514MarkedEquation542Input d source fA EH)
          (assembleMoleculeConfiguration
            (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
            (definition514RootConfigurationOfLabels d source z, nonroot)) := by
        let sourceIntegrand : MoleculeNonrootConfiguration d source.molecule.1.data → ℝ :=
          fun sourceNonroot ↦
            penrose (definition514MarkedOneLayerMolecule source)
              (definition514MarkedEquation542Input d source fA EH)
              (assembleMoleculeConfiguration
                (MoleculeDataIso.canonicalNormalizedLineLabeling source.molecule.1.data)
                (definition514RootConfigurationOfLabels d source z, sourceNonroot))
        simpa only [sourceIntegrand] using
          (iso.dataIso.integral_comp_nonrootConfigurationMeasurableEquiv d sourceIntegrand)

end Definition514MarkedDataIso

end

end Boltzmann.HardSphere
