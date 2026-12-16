module

public import Boltzmann.HardSphere.Definition514MarkedUncheckedWeightFactorization
public import Boltzmann.HardSphere.Definition514RootNonrootCoordinateEvaluation

/-!
# The exact ambient phase of each canonical normalized single

The existing canonical normalized single root coordinate is evaluated at
the ambient label of its actual discarded root. This is the z_r in
(5.58)--(5.63); no relabeling covariance or operator property is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The actual ambient label of a discarded root belongs to the literal
external root finset. -/
def section5Equation561SingleRootExternalLabel
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    {label : ℕ // label ∈ Q} :=
  ⟨marked.molecule.1.labels root.1,
    (congrArg (fun labels : Finset ℕ => marked.molecule.1.labels root.1 ∈ labels)
      (definition57ExactFAtRoot_rootLabelSet_eq marked.molecule)).mp
        ((marked.molecule.1.labels.mem_rootLabelSet _ _).mpr ⟨root.1, root.2.1, rfl⟩)⟩

/-- Every root line of the actual normalized single is assigned exactly z_r
by the canonical ambient root-coordinate decomposition. -/
theorem section5Equation561CanonicalSingleRootPhase
    {d : ℕ} (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels)
    (line : RootLine (definition514NormalizedSingleComponent marked.molecule
      marked.previousLabels root).data.layers) :
    definition514RootConfigurationOfLabels d
      (definition514CanonicalSingleEmptyMarkedComponent marked root)
      (definition514CanonicalSingleRootLabelConfiguration d marked z root) line =
      z (section5Equation561SingleRootExternalLabel marked root) := by
  rw [definition514CanonicalSingleRootLabelConfiguration,
    definition514RootConfigurationOfLabels_markedRootConfigurationLabelEquiv]
  have coordinate := definition514RootConfigurationMeasurableEquiv_apply_inverseRootLine
    marked.molecule marked.previousLabels d
    (definition514CanonicalMarkedComponentRoots d marked z) (Sum.inr ⟨root, line⟩)
  rw [definition514RootConfigurationMeasurableEquiv_componentRoots] at coordinate
  refine coordinate.symm.trans ?_
  unfold definition514RootConfigurationOfLabels
  apply congrArg z
  apply Subtype.ext
  change marked.molecule.1.labels
      ((definition514RootLineEquivResidualAndNormalizedSingleComponents
        marked.molecule marked.previousLabels).symm (Sum.inr ⟨root, line⟩)).1 =
    marked.molecule.1.labels root.1
  rw [definition514RootLineEquivResidualAndNormalizedSingleComponents_symm_val,
    definition514LineEquivResidualAndSingleComponents_symm_label]
  have member := ((definition514SingleComponent marked.molecule
    marked.previousLabels root).labels.mem_rootLabelSet _ _).mpr
      ⟨line.1, line.2, rfl⟩
  have roots := definition514SingleComponent_rootLabelSet marked.molecule marked.previousLabels root
  have singletonMember : (definition514SingleComponent marked.molecule marked.previousLabels root).labels
      line.1 ∈ {marked.molecule.1.labels root.1} :=
    (congrArg (fun labels : Finset ℕ =>
      (definition514SingleComponent marked.molecule marked.previousLabels root).labels line.1 ∈ labels)
      roots).mp member
  exact Finset.mem_singleton.mp singletonMember

/-- On the literal singleton root-label carrier, the canonical single
configuration is the constant phase z_r, with r the actual ambient root. -/
theorem section5Equation561CanonicalSingleRootLabels_eq_constant
    {d : ℕ} (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (z : Definition514RootLabelConfiguration d Q)
    (root : Definition514SingleRoot marked.molecule marked.previousLabels) :
    definition514CanonicalSingleRootLabelConfiguration d marked z root =
      fun _ => z (section5Equation561SingleRootExternalLabel marked root) := by
  apply (definition514MarkedRootConfigurationLabelEquiv
    (d := d) (definition514CanonicalSingleEmptyMarkedComponent marked root)).symm.injective
  change definition514RootConfigurationOfLabels d
      (definition514CanonicalSingleEmptyMarkedComponent marked root)
      (definition514CanonicalSingleRootLabelConfiguration d marked z root) =
    definition514RootConfigurationOfLabels d
      (definition514CanonicalSingleEmptyMarkedComponent marked root)
      (fun _ => z (section5Equation561SingleRootExternalLabel marked root))
  funext line
  exact section5Equation561CanonicalSingleRootPhase marked z root line

end

end Boltzmann.HardSphere
