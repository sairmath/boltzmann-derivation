module

public import Boltzmann.HardSphere.RootedPenroseCanonicalComponentRestrictions
public import Boltzmann.Molecule.ComponentRestrictionComponentLineReader

/-!
# Literal external roots of an actual component restriction

Locked source: the COMPLETE Definition 5.7 and Proposition 5.10 context,
printed pages 41--47, especially the externally fixed physical roots [s]
in proof parts 1 and 4. A proper restriction keeps precisely those ORIGINAL
root labels whose base component is selected. They are not renumbered and
are not replaced by the molecule's intrinsic finish-layer root lines.

The local root carrier consists of actual target lines whose inherited
physical label belongs to [s]. It is equivalent to the independent original
root subtype. The inverse is the actual restriction line map, the forward
root label is literally the target label, and the component square uses the
same actual component equivalence, including the selection proof. Numeric
root-order comparisons therefore agree exactly; no order on the finite line
names is substituted for physical label order.

The generic primitive label-map premise is discharged for the unconditional
canonical restriction. Empty selections, rootless selections, and multiple
roots in one component require no extra hypotheses. No selected-forest,
AL-prime, intrinsic-rerooting, multiplier, or operator result is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- External physical root lines, without asserting intrinsic root status. -/
abbrev Definition510ExternalRootLine (M : LabeledMolecule) (s : ℕ) :=
  {line : M.data.incidence.Line // M.labels line ∈ Finset.Icc 1 s}

/-- Every surviving root is the SAME original member of [s]. -/
abbrev Definition510SelectedExternalRoot
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :=
  {root : Definition510Root s //
    definition510RootCluster base s_le_N root ∈ selected}

variable {N ell s : ℕ} {base : Definition55FullOneLayerCMolecule N ell}
    {target : LabeledMolecule} {s_le_N : s ≤ N}
    {selected : Finset base.1.data.incidence.MoleculeComponent}
    (restriction : ComponentRestrictionRealization base.1.data target.data selected)
    (labels : ∀ line, target.labels (restriction.lineEquiv line) =
      definition510BaseLineLabeling base line.1)

include labels in
/-- The actual inverse line decoder reads the literal source physical label. -/
theorem definition510RestrictionLineLabel_source
    (line : target.data.incidence.Line) :
    target.labels line = definition510BaseLineLabeling base
      (restriction.lineEquiv.symm line).1 := by
  have hlabel := labels (restriction.lineEquiv.symm line)
  simpa only [Equiv.apply_symm_apply] using hlabel

include restriction labels in
/-- A fixed ORIGINAL root label occurs locally exactly when its original
base component was selected. This is independent of the root equivalence. -/
theorem definition510RestrictionRootLabel_mem_iff
    (root : Definition510Root s) :
    root.1 ∈ target.labels.labelSet ↔
      definition510RootCluster base s_le_N root ∈ selected := by
  constructor
  · intro hmem
    obtain ⟨line, hlabel⟩ := (target.labels.mem_labelSet root.1).mp hmem
    have hline : (restriction.lineEquiv.symm line).1 =
        definition510RootLine base s_le_N root := by
      apply (definition510BaseLineLabeling base).injective
      calc
        definition510BaseLineLabeling base
            (restriction.lineEquiv.symm line).1 = target.labels line :=
          (definition510RestrictionLineLabel_source restriction labels line).symm
        _ = root.1 := hlabel
        _ = definition510BaseLineLabeling base
            (definition510RootLine base s_le_N root) :=
          (definition510RootLine_particleLabel base s_le_N root).symm
    have hselected := restriction.sourceComponentOf_targetLine_mem line
    rw [hline] at hselected
    exact hselected
  · intro hselected
    let sourceLine : ComponentRestrictionLine base.1.data
        restriction.sourceWellFormed.lineEndWellFormed selected :=
      ⟨definition510RootLine base s_le_N root, by
        rw [base.1.data.mem_linesInMoleculeComponents_iff]
        exact hselected⟩
    apply (target.labels.mem_labelSet root.1).mpr
    refine ⟨restriction.lineEquiv sourceLine, ?_⟩
    exact (labels sourceLine).trans
      (definition510RootLine_particleLabel base s_le_N root)

/-- Actual local externally-root-labeled lines correspond exactly to the
surviving ORIGINAL roots. The inverse uses the genuine restriction line map. -/
def definition510RestrictionExternalRootEquiv :
    Definition510ExternalRootLine target s ≃
      Definition510SelectedExternalRoot base s_le_N selected where
  toFun line :=
    ⟨⟨target.labels line.1, line.2⟩,
      (definition510RestrictionRootLabel_mem_iff (s_le_N := s_le_N) restriction labels
        ⟨target.labels line.1, line.2⟩).mp
          ((target.labels.mem_labelSet _).mpr ⟨line.1, rfl⟩)⟩
  invFun root := by
    let sourceLine : ComponentRestrictionLine base.1.data
        restriction.sourceWellFormed.lineEndWellFormed selected :=
      ⟨definition510RootLine base s_le_N root.1, by
        rw [base.1.data.mem_linesInMoleculeComponents_iff]
        exact root.2⟩
    refine ⟨restriction.lineEquiv sourceLine, ?_⟩
    have hlabel : target.labels (restriction.lineEquiv sourceLine) = root.1.1 :=
      (labels sourceLine).trans
        (definition510RootLine_particleLabel base s_le_N root.1)
    rw [hlabel]
    exact root.1.2
  left_inv line := by
    apply Subtype.ext
    apply target.labels.injective
    change target.labels (restriction.lineEquiv _) = target.labels line.1
    rw [labels]
    exact definition510RootLine_particleLabel base s_le_N
      ⟨target.labels line.1, line.2⟩
  right_inv root := by
    apply Subtype.ext
    apply Subtype.ext
    change target.labels (restriction.lineEquiv _) = root.1.1
    rw [labels]
    exact definition510RootLine_particleLabel base s_le_N root.1

/-- No root renumbering occurs: the original root is the actual physical label. -/
@[simp] theorem definition510RestrictionExternalRootEquiv_val
    (line : Definition510ExternalRootLine target s) :
    (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
      restriction labels line).1.1 =
      target.labels line.1 := rfl

/-- The SAME inverse line decoder yields the physical original root line. -/
theorem definition510RestrictionExternalRootEquiv_sourceLine
    (line : Definition510ExternalRootLine target s) :
    (restriction.lineEquiv.symm line.1).1 =
      definition510RootLine base s_le_N
        (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
          restriction labels line).1 := by
  apply (definition510BaseLineLabeling base).injective
  calc
    definition510BaseLineLabeling base
        (restriction.lineEquiv.symm line.1).1 = target.labels line.1 :=
      (definition510RestrictionLineLabel_source restriction labels line.1).symm
    _ = (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
        restriction labels line).1.1 := rfl
    _ = definition510BaseLineLabeling base
        (definition510RootLine base s_le_N
          (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
            restriction labels line).1) :=
      (definition510RootLine_particleLabel base s_le_N _).symm

/-- The component square holds in the selected ORIGINAL component subtype,
not merely after forgetting selection or replacing the actual root line. -/
theorem definition510RestrictionExternalRootEquiv_component
    (line : Definition510ExternalRootLine target s) :
    restriction.moleculeComponentEquivSelectedSource
        (target.data.incidence.moleculeComponentOfLine
          restriction.targetWellFormed.lineEndWellFormed line.1) =
      ⟨definition510RootCluster base s_le_N
          (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
            restriction labels line).1,
        (definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
          restriction labels line).2⟩ := by
  apply Subtype.ext
  rw [restriction.moleculeComponentEquivSelectedSource_moleculeComponentOfLine,
    definition510RestrictionExternalRootEquiv_sourceLine
      (s_le_N := s_le_N) restriction labels line]
  rfl

/-- Original root order is exactly the order of the local physical labels;
the raw finite line identities do not participate. -/
theorem definition510RestrictionExternalRootEquiv_lt_iff
    (first second : Definition510ExternalRootLine target s) :
    definition510RestrictionExternalRootEquiv (s_le_N := s_le_N) restriction labels first <
        definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
          restriction labels second ↔
      target.labels first.1 < target.labels second.1 := Iff.rfl

theorem definition510RestrictionExternalRootEquiv_le_iff
    (first second : Definition510ExternalRootLine target s) :
    definition510RestrictionExternalRootEquiv (s_le_N := s_le_N) restriction labels first ≤
        definition510RestrictionExternalRootEquiv (s_le_N := s_le_N)
          restriction labels second ↔
      target.labels first.1 ≤ target.labels second.1 := Iff.rfl

/-- The actual canonical restriction has precisely the surviving ORIGINAL
external roots, with no extra labeling, root-status, or coverage premise. -/
def definition510CanonicalRestrictionExternalRootEquiv
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent) :
    Definition510ExternalRootLine
        (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
          (definition510BaseLabeledMolecule base) selected) s ≃
      Definition510SelectedExternalRoot base s_le_N selected := by
  let h := ComponentRestrictionConstruction.canonicalRestrictionWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected
  let realization := ComponentRestrictionConstruction.realizationOfWellFormed
    (definition510BaseLabeledMolecule base).wellFormed selected h
  exact definition510RestrictionExternalRootEquiv (s_le_N := s_le_N) realization
    (fun line => ComponentRestrictionConstruction.componentRestrictionLabeling_naming
      (definition510BaseLabeledMolecule base) selected line)

/-- The canonical consumer also reads the literal local physical label. -/
@[simp] theorem definition510CanonicalRestrictionExternalRootEquiv_val
    {N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
    (s_le_N : s ≤ N)
    (selected : Finset base.1.data.incidence.MoleculeComponent)
    (line : Definition510ExternalRootLine
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected) s) :
    (definition510CanonicalRestrictionExternalRootEquiv base s_le_N selected line).1.1 =
      (ComponentRestrictionConstruction.canonicalComponentRestrictionLabeledMolecule
        (definition510BaseLabeledMolecule base) selected).labels line.1 := rfl

end

end Boltzmann.HardSphere
