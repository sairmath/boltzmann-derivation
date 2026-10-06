module

public import Boltzmann.HardSphere.Definition514AmbientComponentConfigurationSupports
public import Boltzmann.HardSphere.PartialDynamicsDisjointOperators

/-!
# Actual component-coordinate locality before physical factorization

For the actual residual/single supports, this file replaces one component
configuration while freezing its complement. The component itself reads the
new value and every other component reads the old value. Consequently the
pullback of every local scalar function satisfies the existing
`Definition51FunctionDependsOnlyOn` predicate, without assuming that predicate.
An arbitrary linear operator lifted from one component commutes with explicit
multiplication from another component: only linearity and the proved coordinate
identity are used, not a signed-sum interchange or a flow-locality premise.

The final component-flow consumer uses a specified existing certified family.
It does not construct that family or identify any member with the molecule's
prescribed full dynamics. Actual reduction split/glue, selected-prescription
compatibility, the individual Penrose interaction factors, and the relevant
signed-fiber summability/Fubini still have to be proved to obtain (5.14),
(5.59), and then (5.58)/(5.60). There is no assertion that arbitrary lifted
linear operators commute with one another. An empty residual is retained;
its scalar multiplier need not equal one.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem restrict_merge {d N : ℕ}
    (support : Definition51ParticleSubset N)
    (localZ : Definition51PartialConfiguration d support)
    (outside : Definition51ComplementConfiguration d support) :
    definition51RestrictConfiguration support
      (definition51MergeConfiguration support localZ outside) = localZ :=
  congrArg Prod.fst ((definition51SplitConfiguration support).apply_symm_apply
    (localZ, outside))

private theorem restrict_merge_of_disjoint {d N : ℕ}
    (selected changed : Definition51ParticleSubset N)
    (hdisjoint : Disjoint selected changed)
    (localZ : Definition51PartialConfiguration d changed)
    (z : Definition51FullConfiguration d N) :
    definition51RestrictConfiguration selected
      (definition51MergeConfiguration changed localZ
        (definition51RestrictComplementConfiguration changed z)) =
      definition51RestrictConfiguration selected z := by
  funext label
  have hnot : label.1 ∉ changed := fun h =>
    Finset.disjoint_left.mp hdisjoint label.2 h
  exact definition51MergeConfiguration_apply_not_mem changed localZ
    (definition51RestrictComplementConfiguration changed z) label.1 hnot

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence) (d : ℕ)

/-- Read one actual component in its specified normalized chart from the
literal one-based ambient configuration. Physical labels remain inherited. -/
def definition514ReadComponentConfiguration
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    Configuration d (definition514ComponentPart M Hprev part).data.incidence.lineCount :=
  (definition514ComponentConfigurationEquiv M Hprev ambientLabels d part labels).symm
    (definition51RestrictConfiguration
      (definition514ComponentParticleSubset M Hprev ambientLabels part) z)

/-- Replace exactly one actual component block, using its genuine restricted
coordinate equivalence and freezing all complementary ambient coordinates. -/
def definition514ReplaceComponentConfiguration
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    Definition51FullConfiguration d M.1.data.incidence.lineCount :=
  definition51MergeConfiguration
    (definition514ComponentParticleSubset M Hprev ambientLabels part)
    (definition514ComponentConfigurationEquiv M Hprev ambientLabels d part labels localZ)
    (definition51RestrictComplementConfiguration
      (definition514ComponentParticleSubset M Hprev ambientLabels part) z)

/-- The component reader uses the same actual line decoder and the literal
zero-to-one-based ambient chart, coordinate by coordinate. -/
theorem definition514ReadComponentConfiguration_apply
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount)
    (i : Fin (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    definition514ReadComponentConfiguration M Hprev ambientLabels d part labels z i =
      z ((definition46ParticleLabelEquivFin M.1.data.incidence.lineCount).symm
        (ambientLabels (definition514ComponentLineEmbedding M Hprev part
          (labels.symm i)))) := rfl

/-- Reading the replaced component returns the supplied local configuration,
including the case of an empty residual carrier. -/
theorem definition514ReadComponentConfiguration_replace_self
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ReadComponentConfiguration M Hprev ambientLabels d part labels
      (definition514ReplaceComponentConfiguration M Hprev ambientLabels d part
        labels localZ z) = localZ := by
  unfold definition514ReadComponentConfiguration definition514ReplaceComponentConfiguration
  rw [restrict_merge]
  exact Equiv.symm_apply_apply _ _

/-- Every different actual component is unchanged under a block replacement.
The disjointness is derived from the component-support decomposition, not supplied as a new premise. -/
theorem definition514ReadComponentConfiguration_replace_other
    (selected changed : Option (Definition514SingleRoot M Hprev))
    (hne : selected ≠ changed)
    (selectedLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev selected).data.incidence)
    (changedLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev changed).data.incidence)
    (localZ : Configuration d
      (definition514ComponentPart M Hprev changed).data.incidence.lineCount)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ReadComponentConfiguration M Hprev ambientLabels d selected selectedLabels
      (definition514ReplaceComponentConfiguration M Hprev ambientLabels d changed
        changedLabels localZ z) =
      definition514ReadComponentConfiguration M Hprev ambientLabels d selected selectedLabels z := by
  unfold definition514ReadComponentConfiguration definition514ReplaceComponentConfiguration
  rw [restrict_merge_of_disjoint _ _
    (definition514ComponentParticleSubset_disjoint M Hprev ambientLabels hne)]

/-- Replacing a component by its current actual coordinates restores the
whole original configuration, without an ambient nonemptiness hypothesis. -/
theorem definition514ReplaceComponentConfiguration_read
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    definition514ReplaceComponentConfiguration M Hprev ambientLabels d part labels
      (definition514ReadComponentConfiguration M Hprev ambientLabels d part labels z) z = z := by
  unfold definition514ReplaceComponentConfiguration definition514ReadComponentConfiguration
  rw [Equiv.apply_symm_apply, definition51Merge_restrictConfiguration]

/-- Every local scalar pullback satisfies the existing restricted-dynamics
coordinate-dependence interface, with the actual component support. This
includes any specified local indicator, but identifies no physical indicator. -/
theorem definition514ComponentFunction_dependsOnlyOn
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (g : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    Definition51FunctionDependsOnlyOn
      (definition514ComponentParticleSubset M Hprev ambientLabels part)
      (fun z => g (definition514ReadComponentConfiguration M Hprev ambientLabels d
        part labels z)) := by
  intro first second hrestriction
  exact congrArg (fun localZ => g
    ((definition514ComponentConfigurationEquiv M Hprev ambientLabels d part labels).symm localZ))
    hrestriction

/-- Exact evaluation of the existing restricted-coordinate lift of an arbitrary
component operator, using the proved replacement/reader rather than a new
operator realization. -/
theorem definition514ComponentLift_apply
    (part : Option (Definition514SingleRoot M Hprev))
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)
    (operator : Definition57LinearOperator (Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount))
    (f : Definition51FullConfiguration d M.1.data.incidence.lineCount → ℝ)
    (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    Definition510Equation529RetainedBoundary.liftPartialLinearOperator
      (definition514ComponentParticleSubset M Hprev ambientLabels part)
      (definition57ConjugateLinearOperator
        (definition514ComponentConfigurationEquiv M Hprev ambientLabels d part labels)
        operator) f z =
      operator (fun localZ => f (definition514ReplaceComponentConfiguration M Hprev
        ambientLabels d part labels localZ z))
        (definition514ReadComponentConfiguration M Hprev ambientLabels d part labels z) := rfl

/-- An arbitrary linear lift from one actual component commutes with an
explicit scalar multiplier from a different component. No two fiber sums
are interchanged and no physical operator locality is assumed. -/
theorem definition514ComponentLift_commutesWith_otherMultiplication
    (changed selected : Option (Definition514SingleRoot M Hprev))
    (hne : selected ≠ changed)
    (changedLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev changed).data.incidence)
    (selectedLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev selected).data.incidence)
    (operator : Definition57LinearOperator (Configuration d
      (definition514ComponentPart M Hprev changed).data.incidence.lineCount))
    (g : Configuration d
      (definition514ComponentPart M Hprev selected).data.incidence.lineCount → ℝ) :
    Definition57OperatorsCommute
      (Definition510Equation529RetainedBoundary.liftPartialLinearOperator
        (definition514ComponentParticleSubset M Hprev ambientLabels changed)
        (definition57ConjugateLinearOperator
          (definition514ComponentConfigurationEquiv M Hprev ambientLabels d changed changedLabels)
          operator))
      (definition57MultiplicationOperator (fun z => g
        (definition514ReadComponentConfiguration M Hprev ambientLabels d selected selectedLabels z))) := by
  apply LinearMap.ext
  intro f
  funext z
  simp only [LinearMap.comp_apply]
  change _ = g (definition514ReadComponentConfiguration M Hprev ambientLabels d
    selected selectedLabels z) * _
  rw [definition514ComponentLift_apply, definition514ComponentLift_apply]
  have hfunction :
      (fun localZ => (definition57MultiplicationOperator (fun z => g
        (definition514ReadComponentConfiguration M Hprev ambientLabels d selected selectedLabels z)))
        f (definition514ReplaceComponentConfiguration M Hprev ambientLabels d changed changedLabels localZ z)) =
      g (definition514ReadComponentConfiguration M Hprev ambientLabels d selected selectedLabels z) •
        (fun localZ => f (definition514ReplaceComponentConfiguration M Hprev ambientLabels d
          changed changedLabels localZ z)) := by
    funext localZ
    change g (definition514ReadComponentConfiguration M Hprev ambientLabels d selected selectedLabels
      (definition514ReplaceComponentConfiguration M Hprev ambientLabels d changed changedLabels localZ z)) * _ = _
    rw [definition514ReadComponentConfiguration_replace_other M Hprev ambientLabels d
      selected changed hne selectedLabels changedLabels]
    rfl
  rw [hfunction, map_smul]
  rfl

/-- Concrete consumption by the existing certified restricted-dynamics API:
a local component scalar is unchanged by evolving a different component.
The specified family is not asserted to realize the full molecule's rule. -/
theorem definition514ComponentFunction_extendedPartialFlow_other
    {epsilon : ℝ}
    {rule : Definition51ModifiedEvolutionRule d M.1.data.incidence.lineCount epsilon}
    (family : Definition51PartialDynamicsRealization d M.1.data.incidence.lineCount epsilon rule)
    (selected evolved : Option (Definition514SingleRoot M Hprev))
    (hne : selected ≠ evolved)
    (labels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev selected).data.incidence)
    (g : Configuration d
      (definition514ComponentPart M Hprev selected).data.incidence.lineCount → ℝ)
    (t : ℝ≥0) (z : Definition51FullConfiguration d M.1.data.incidence.lineCount) :
    g (definition514ReadComponentConfiguration M Hprev ambientLabels d selected labels
      (definition51ExtendedPartialFlowMap family
        (definition514ComponentParticleSubset M Hprev ambientLabels evolved) t z)) =
      g (definition514ReadComponentConfiguration M Hprev ambientLabels d selected labels z) :=
  definition51FunctionDependsOnlyOn_extendedPartialFlowMap family
    (definition514ComponentParticleSubset M Hprev ambientLabels selected)
    (definition514ComponentParticleSubset M Hprev ambientLabels evolved)
    (definition514ComponentParticleSubset_disjoint M Hprev ambientLabels hne) t _
    (definition514ComponentFunction_dependsOnlyOn M Hprev ambientLabels d selected labels g) z

end

end Boltzmann.HardSphere
