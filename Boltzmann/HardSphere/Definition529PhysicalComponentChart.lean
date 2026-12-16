module

public import Boltzmann.HardSphere.Definition529AllowedPrimeOwnerProduct
public import Boltzmann.HardSphere.Definition514PhysicalLocalityFrontier
public import Boltzmann.HardSphere.Definition514LiftedComponentOperators

/-!
# Actual physical-component charts for the retained allowed-prime multiplier

The equation-(5.29) boundary places the retained molecule in its actual
particle subset of the original physical carrier `[N]`. Its existing
`retainedPhaseEquiv` enumerates retained raw lines by `Identity.equivFin`.
The canonical Definition-5.14 component decoder and this SAME ambient chart
give an explicit equivalence from each actual component line carrier to
its inherited physical support, and hence an exact configuration chart.

The normalized component reader commutes with physical restriction through
these maps, coordinate by coordinate. Consequently the original allowed-
prime owner products become genuine functions of the normalized local
configuration, with exact recovery on every ambient input. Only coordinates
are changed: every original factor, its off-support value, selected-forest
index, and physical label remain unchanged. No local forest, new AL' index
set, dynamics identity, truncated-order factorization, or complete Penrose
operator identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- Actual component lines correspond to their exact physical labels in
the original `[N]`, through the retained boundary's ambient line chart. -/
def retainedComponentLineEquivSubset
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence.Line ≃
      Definition51SubsetLabel
        (realization.retainedComponentParticleSubset Hprev part) :=
  Equiv.ofBijective
    (fun line =>
      ⟨(realization.equation510Boundary.ambient.lineLabelEquiv
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part line)).1,
        Finset.mem_image.mpr ⟨line, Finset.mem_univ _, rfl⟩⟩)
    ⟨by
      intro first second heq
      apply (definition514ComponentLineEmbedding
        realization.retainedExactFAtRoot Hprev part).injective
      apply realization.equation510Boundary.ambient.lineLabelEquiv.injective
      exact Subtype.ext (congrArg
        (fun point : Definition51SubsetLabel
          (realization.retainedComponentParticleSubset Hprev part) => point.1) heq),
      by
        intro label
        obtain ⟨line, _, hline⟩ := Finset.mem_image.mp label.2
        exact ⟨line, Subtype.ext hline⟩⟩

/-- The physical-subset decoder preserves the actual inherited label. -/
@[simp]
theorem retainedComponentLineEquivSubset_apply_val
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (line : (definition514ComponentPart
      realization.retainedExactFAtRoot Hprev part).data.incidence.Line) :
    (realization.retainedComponentLineEquivSubset Hprev part line).1 =
      (realization.equation510Boundary.ambient.lineLabelEquiv
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part line)).1 :=
  rfl

/-- Exact configuration equivalence from a chosen normalized LOCAL chart
to the component's inherited subset of the ORIGINAL physical `[N]`. -/
def retainedComponentConfigurationEquiv
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence) :
    Configuration d
        (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence.lineCount ≃
      Definition51PartialConfiguration d
        (realization.retainedComponentParticleSubset Hprev part) :=
  (finiteLabelConfigurationEquiv (d := d)
    ((realization.retainedComponentLineEquivSubset Hprev part).symm.trans labels)).symm

/-- Forward configuration transport reads the same actual local line. -/
theorem retainedComponentConfigurationEquiv_apply_line
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence)
    (z : Configuration d
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence.lineCount)
    (line : (definition514ComponentPart
      realization.retainedExactFAtRoot Hprev part).data.incidence.Line) :
    realization.retainedComponentConfigurationEquiv Hprev part labels z
        (realization.retainedComponentLineEquivSubset Hprev part line) =
      z (labels line) := by
  change z (labels
    ((realization.retainedComponentLineEquivSubset Hprev part).symm
      (realization.retainedComponentLineEquivSubset Hprev part line))) = _
  rw [Equiv.symm_apply_apply]

/-- Inverse component transport after physical restriction has the literal
ambient coordinate reader, not merely a cardinality-equivalent carrier. -/
theorem retainedComponentConfigurationEquiv_symm_restrict_apply
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence)
    (z0 : Definition51FullConfiguration d N)
    (i : Fin (definition514ComponentPart
      realization.retainedExactFAtRoot Hprev part).data.incidence.lineCount) :
    (realization.retainedComponentConfigurationEquiv Hprev part labels).symm
        (definition51RestrictConfiguration
          (realization.retainedComponentParticleSubset Hprev part) z0) i =
      z0 ((realization.equation510Boundary.ambient.lineLabelEquiv
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part (labels.symm i))).1) :=
  rfl

/-- The existing retained chart reads an original physical label at its
own canonical normalized raw-line index. -/
theorem retainedPhaseEquiv_restrict_apply_line
    (z0 : Definition51FullConfiguration d N)
    (line : realization.retained.molecule.data.incidence.Line) :
    realization.retainedPhaseEquiv
        (definition51RestrictConfiguration
          realization.equation510Boundary.ambient.particleSet z0)
        (Identity.equivFin line) =
      z0 (realization.equation510Boundary.ambient.lineLabelEquiv line).1 := by
  change z0 ((realization.equation510Boundary.ambient.lineLabelEquiv
    (Identity.equivFin.symm (Identity.equivFin line))).1) = _
  rw [Equiv.symm_apply_apply]

/-- The EXISTING normalized Definition-5.14 reader commutes with actual
physical restriction through the retained equation-(5.29) chart. -/
theorem componentConfigurationAt_retainedPhaseEquiv_restrict
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence)
    (z0 : Definition51FullConfiguration d N) :
    definition514ComponentConfigurationAt realization.retainedExactFAtRoot
        Hprev d Identity.equivFin part labels
        (realization.retainedPhaseEquiv
          (definition51RestrictConfiguration
            realization.equation510Boundary.ambient.particleSet z0)) =
      (realization.retainedComponentConfigurationEquiv Hprev part labels).symm
        (definition51RestrictConfiguration
          (realization.retainedComponentParticleSubset Hprev part) z0) := by
  funext i
  change realization.retainedPhaseEquiv
      (definition51RestrictConfiguration
        realization.equation510Boundary.ambient.particleSet z0)
      (Identity.equivFin
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part (labels.symm i))) = _
  calc
    _ = z0 ((realization.equation510Boundary.ambient.lineLabelEquiv
        (definition514ComponentLineEmbedding realization.retainedExactFAtRoot
          Hprev part (labels.symm i))).1) :=
      realization.retainedPhaseEquiv_restrict_apply_line z0 _
    _ = _ := (realization.retainedComponentConfigurationEquiv_symm_restrict_apply
      Hprev part labels z0 i).symm

/-- The original owner-fiber multiplier in an arbitrary normalized LOCAL
chart. Every factor still refers to the original forest and physical subset. -/
def allowedPrimeOwnerNormalizedMultiplier
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence) :
    Configuration d
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence.lineCount → ℝ :=
  fun z => realization.allowedPrimeOwnerPartialMultiplier Hprev part
    (realization.retainedComponentConfigurationEquiv Hprev part labels z)

/-- Evaluation at the genuine retained component reader recovers the SAME
original owner multiplier on every physical ambient input. -/
theorem allowedPrimeOwnerNormalizedMultiplier_componentConfigurationAt
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence)
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeOwnerNormalizedMultiplier Hprev part labels
        (definition514ComponentConfigurationAt realization.retainedExactFAtRoot
          Hprev d Identity.equivFin part labels
          (realization.retainedPhaseEquiv
            (definition51RestrictConfiguration
              realization.equation510Boundary.ambient.particleSet z0))) =
      realization.allowedPrimeOwnerMultiplier Hprev part z0 := by
  unfold allowedPrimeOwnerNormalizedMultiplier
  rw [realization.componentConfigurationAt_retainedPhaseEquiv_restrict,
    Equiv.apply_symm_apply]
  exact realization.allowedPrimeOwnerPartialMultiplier_restrict Hprev part z0

/-- The COMPLETE original allowed-prime multiplier is a product of exact
local functions evaluated through existing normalized component readers.
This changes coordinates only; it does not identify any owner fiber with
the allowed-prime set of a newly selected local forest. -/
theorem allowedPrimeNoninteractionMultiplier_eq_normalizedOwnerProduct
    (labels : ∀ part : Option
        (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
      NormalizedLineLabeling
        (definition514ComponentPart realization.retainedExactFAtRoot Hprev part).data.incidence)
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : Option
          (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        realization.allowedPrimeOwnerNormalizedMultiplier Hprev part (labels part)
          (definition514ComponentConfigurationAt realization.retainedExactFAtRoot
            Hprev d Identity.equivFin part (labels part)
            (realization.retainedPhaseEquiv
              (definition51RestrictConfiguration
                realization.equation510Boundary.ambient.particleSet z0))) := by
  rw [realization.allowedPrimeNoninteractionMultiplier_eq_ownerProduct Hprev z0]
  apply Finset.prod_congr rfl
  intro part _
  exact (realization.allowedPrimeOwnerNormalizedMultiplier_componentConfigurationAt
    Hprev part (labels part) z0).symm

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
