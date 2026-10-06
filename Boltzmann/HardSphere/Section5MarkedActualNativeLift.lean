module

public import Boltzmann.HardSphere.Section5MarkedActualNativeLocal
public import Boltzmann.HardSphere.Definition514ComponentProductFlowConjugacy

/-!
# Actual marked local operators are the existing native component lifts

The literal component reader and replacement used in the accepted marked
input factorization agree with the actual physical component chart. This
connects the established actual operator composition to that input theorem;
no new input factorization or dynamical covariance is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
  (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
    parameters.Lambda split.source.2.1.1)
  (Hprev : Finset ℕ)
  (roots : Definition510Equation525PhysicalSourceHasPaperRoots split.source)

private abbrev retained := (canonicalSourceSplit split).retainedOwnerMolecule small
private abbrev Part := Option (Definition514SingleRoot (retained split small) Hprev)
private abbrev whole := markedActualRootedOneLayer split small
private abbrev localM (part : Part split small Hprev) :=
  definition514ActualComponentOneLayerMolecule (retained split small) Hprev part

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)


private abbrev localChart (part : Part split small Hprev) :=
  canonicalProductCoordinates (localM split small Hprev part)
    (markedActualComponentBounds split small Hprev roots part) d

private theorem chart_on (part : Part split small Hprev)
    (initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount)
    (frozen : Definition51ComplementConfiguration d
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small Hprev part).molecule)) :
    canonicalPhysicalInput (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part)
        ((localChart split small Hprev roots part).symm (initial, frozen)) = initial :=
  (canonicalProductCoordinates_fst (localM split small Hprev part) (markedActualComponentBounds split small Hprev roots part)
    ((localChart split small Hprev roots part).symm (initial, frozen))).symm.trans
    (congrArg Prod.fst ((localChart split small Hprev roots part).apply_symm_apply (initial, frozen)))

private theorem chart_outside (part : Part split small Hprev)
    (initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount)
    (output : Definition51FullConfiguration d N) (label : Definition46ParticleLabel N)
    (outside : label.1 ∉ (localM split small Hprev part).molecule.labels.labelSet) :
    (localChart split small Hprev roots part).symm
        (initial, (localChart split small Hprev roots part output).2) label = output label := by
  have absent : label ∉ definition510Equation517LabeledMoleculeParticleSubset N
      (localM split small Hprev part).molecule :=
    fun member => outside ((mem_definition510Equation517LabeledMoleculeParticleSubset_iff _ label).mp member)
  let frozenLabel : Definition51ComplementLabel
      (definition510Equation517LabeledMoleculeParticleSubset N (localM split small Hprev part).molecule) := ⟨label, absent⟩
  have read := congrArg (fun value => value.2 frozenLabel)
    ((localChart split small Hprev roots part).apply_symm_apply
      (initial, (localChart split small Hprev roots part output).2))
  exact read

private theorem different_label {part selected : Part split small Hprev} (different : selected ≠ part)
    (line : (localM split small Hprev selected).molecule.data.incidence.Line) :
    (localM split small Hprev selected).molecule.labels line ∉ (localM split small Hprev part).molecule.labels.labelSet := by
  intro inside
  obtain ⟨other, same⟩ := ((localM split small Hprev part).molecule.labels.mem_labelSet _).mp inside
  have global := (retained split small).1.labels.injective
    ((definition514ComponentLineEmbedding_label (retained split small) Hprev selected line).trans
      (same.symm.trans (definition514ComponentLineEmbedding_label (retained split small) Hprev part other).symm))
  exact different (congrArg Sigma.fst
    ((definition514ComponentLinesEquiv (retained split small) Hprev).injective global))

private theorem other_input {part selected : Part split small Hprev} (different : selected ≠ part)
    (initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount)
    (output : Definition51FullConfiguration d N) :
    canonicalPhysicalInput (localM split small Hprev selected) (markedActualComponentBounds split small Hprev roots selected)
        ((localChart split small Hprev roots part).symm (initial, (localChart split small Hprev roots part output).2)) =
      canonicalPhysicalInput (localM split small Hprev selected) (markedActualComponentBounds split small Hprev roots selected) output := by
  funext particle
  exact chart_outside split small Hprev roots part initial output _
    (different_label split small Hprev different (Identity.equivFin.symm particle))

private theorem replacement_read (part : Part split small Hprev)
    (initial : Configuration d (localM split small Hprev part).molecule.data.incidence.lineCount)
    (output : Definition51FullConfiguration d N) :
    canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots)
        ((localChart split small Hprev roots part).symm (initial, (localChart split small Hprev roots part output).2)) =
      definition514ExtendComponentConfiguration (retained split small) Hprev Identity.equivFin part Identity.equivFin
        (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output) initial := by
  apply (definition514ComponentConfigurationFamilyEquiv (d := d) (retained split small) Hprev Identity.equivFin
    (fun _ => Identity.equivFin)).injective
  funext selected
  change definition514ComponentConfigurationAt (retained split small) Hprev d Identity.equivFin selected Identity.equivFin
      (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots)
        ((localChart split small Hprev roots part).symm (initial, (localChart split small Hprev roots part output).2))) =
    definition514ReadComponentConfiguration (retained split small) Hprev Identity.equivFin d selected Identity.equivFin
      (definition514ReplaceComponentConfiguration (retained split small) Hprev Identity.equivFin d part Identity.equivFin initial
        ((definition51FullConfigurationEquiv d (retained split small).1.data.incidence.lineCount).symm
          (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output)))
  rw [← markedActualLocalInput_eq_componentRead split small Hprev roots selected]
  by_cases equal : selected = part
  · subst selected
    rw [definition514ReadComponentConfiguration_replace_self]
    exact chart_on split small Hprev roots part initial _
  · rw [definition514ReadComponentConfiguration_replace_other _ _ _ _ _ _ equal]
    exact (other_input split small Hprev roots equal initial output).trans
      (markedActualLocalInput_eq_componentRead split small Hprev roots selected output)

/-- On every physical output, the SAME actual local signed operator is the
existing lift in the original marked molecule's native coordinates. This
holds for every native input and includes the full frozen complement. -/
theorem markedActualLocalOperator_eq_nativeLift (part : Part split small Hprev)
    (density : Configuration d (retained split small).1.data.incidence.lineCount → ℝ)
    (output : Definition51FullConfiguration d N) :
    markedActualLocalOperator split small Hprev roots hd positive tau part
        (fun initial => density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) initial)) output =
      definition514LiftedComponentOperator (retained split small) Hprev d Identity.equivFin part Identity.equivFin
        (markedActualNativeLocalOperator split small Hprev roots hd positive tau part) density
        (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output) := by
  rw [markedActualLocalOperator_native_read split small Hprev roots hd positive tau part]
  change markedActualNativeLocalOperator split small Hprev roots hd positive tau part
      (fun initial => density (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots)
        ((localChart split small Hprev roots part).symm (initial, (localChart split small Hprev roots part output).2))))
      (localChart split small Hprev roots part output).1 =
    markedActualNativeLocalOperator split small Hprev roots hd positive tau part
      (fun initial => density (definition514ExtendComponentConfiguration (retained split small) Hprev Identity.equivFin part
        Identity.equivFin (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output) initial))
      (definition514ComponentConfigurationAt (retained split small) Hprev d Identity.equivFin part Identity.equivFin
        (canonicalPhysicalInput (whole split small) (markedActualRootedBounds split small roots) output))
  have inputs := funext (fun initial => congrArg density (replacement_read split small Hprev roots part initial output))
  rw [inputs, canonicalProductCoordinates_fst,
    markedActualLocalInput_eq_componentRead split small Hprev roots part output]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
