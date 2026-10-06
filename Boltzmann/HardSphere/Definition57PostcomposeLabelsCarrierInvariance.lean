module

public import Boltzmann.HardSphere.Definition57OrderPreservingLabelPostcomposition
public import Boltzmann.HardSphere.ExactPenrosePhysicalOneLayerCarriers
public import Boltzmann.HardSphere.ExactPenrosePhysicalEquation517RetainedFibers
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailSubsets

/-!
# Carrier invariance under ambient label postcomposition

The equation-(5.37) subset normalization moves a retained representative to
the one carried by the normalized tail subset, and the move is postcomposition
of the molecule's labels with an ambient permutation.  For that to be an
operation on retained representatives at all, the two defining predicates of
`Definition510Equation517PhysicalRetainedRepresentative` must survive it: the
representative predicate of `F_Lambda` or `F_Lambda^err`, and the ambient
label bound.

This module proves both.  The key structural fact is that postcomposition
leaves `M.data` untouched, so every condition that reads only the incidence,
layer, cluster, and component structure is literally unchanged; only the two
label-set conditions need an argument, and each reduces to the image of a
finite set under the permutation.

The two facts combine into the action of a root-fixing, bound-preserving
ambient permutation on retained representatives, and the physical retained
label set of the result is the image of the original one.  That last identity
is what the equation-(5.37) tail-subset projection reads.

This is the first structural step of the equation-(5.37) subset-normalization
route and nothing more.  It does not connect the action to the already
available normalization permutation, does not identify the tail subset the
action produces, and does not descend the action to the retained quotient.
Those steps remain open, and the aggregate covariance hypothesis
`subset_eq_normalized` is untouched.
-/

@[expose] public section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-! ## Label sets under postcomposition -/

/-- Postcomposition sends the label set to its image. -/
theorem LabeledMolecule.postcomposeLabels_labelSet (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) :
    (M.postcomposeLabels sigma).labels.labelSet =
      M.labels.labelSet.image sigma := by
  classical
  rw [LineLabeling.labelSet, LineLabeling.labelSet, Finset.image_image]
  rfl

/-- Postcomposition sends the root label set to its image. -/
theorem LabeledMolecule.postcomposeLabels_rootLabelSet (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ) :
    (M.postcomposeLabels sigma).labels.rootLabelSet
        (M.postcomposeLabels sigma).data.layers =
      (M.labels.rootLabelSet M.data.layers).image sigma := by
  classical
  rw [LineLabeling.rootLabelSet, LineLabeling.rootLabelSet,
    Finset.image_image]
  rfl

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The root-label initial segment -/

/-- An ambient permutation that fixes every root label preserves the
root-labels-are-an-initial-segment condition.

The hypothesis is stated linewise, which is exactly the form in which the
equation-(5.37) normalization permutation is available. -/
theorem Definition57RootLabelsAreInitialSegment.postcomposeLabels
    {s : ℕ} {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (initial : Definition57RootLabelsAreInitialSegment s M) :
    Definition57RootLabelsAreInitialSegment s (M.postcomposeLabels sigma) := by
  classical
  have pointwise : ∀ label ∈ M.labels.rootLabelSet M.data.layers,
      sigma label = label := by
    intro label hlabel
    rw [LineLabeling.rootLabelSet, Finset.mem_image] at hlabel
    obtain ⟨line, hline, hvalue⟩ := hlabel
    subst hvalue
    exact root_fixed line ((M.data.layers.mem_rootLines line).mp hline)
  have image_eq :
      (M.labels.rootLabelSet M.data.layers).image sigma =
        M.labels.rootLabelSet M.data.layers := by
    refine Finset.ext fun label ↦ ⟨?_, ?_⟩
    · intro hlabel
      obtain ⟨source, hsource, hvalue⟩ := Finset.mem_image.mp hlabel
      rw [← hvalue, pointwise source hsource]
      exact hsource
    · intro hlabel
      exact Finset.mem_image.mpr ⟨label, hlabel, pointwise label hlabel⟩
  rw [Definition57RootLabelsAreInitialSegment,
    LabeledMolecule.postcomposeLabels_rootLabelSet, image_eq]
  exact initial

/-! ## The two carrier predicates -/

/-- The physical `F_Lambda^err` representative predicate survives
postcomposition by a root-fixing ambient permutation.

Every conjunct except the root-label initial segment reads only `M.data`,
which postcomposition leaves definitionally unchanged. -/
theorem Definition57PhysicalExactIsFErrorRepresentative.postcomposeLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (isError : Definition57PhysicalExactIsFErrorRepresentative
      parameters ell s M) :
    Definition57PhysicalExactIsFErrorRepresentative parameters ell s
      (M.postcomposeLabels sigma) :=
  ⟨⟨⟨isError.1.1.1, isError.1.1.2.1,
      Definition57RootLabelsAreInitialSegment.postcomposeLabels root_fixed
        isError.1.1.2.2.1,
      isError.1.1.2.2.2.1, isError.1.1.2.2.2.2.1, isError.1.1.2.2.2.2.2⟩,
    isError.1.2⟩, isError.2⟩

/-- The physical `F_Lambda` representative predicate survives postcomposition
by a root-fixing ambient permutation, for the same reason. -/
theorem Definition57PhysicalExactIsFRepresentative.postcomposeLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (isRegular : Definition57PhysicalExactIsFRepresentative
      parameters ell s M) :
    Definition57PhysicalExactIsFRepresentative parameters ell s
      (M.postcomposeLabels sigma) :=
  ⟨⟨⟨isRegular.1.1.1, isRegular.1.1.2.1,
      Definition57RootLabelsAreInitialSegment.postcomposeLabels root_fixed
        isRegular.1.1.2.2.1,
      isRegular.1.1.2.2.2.1, isRegular.1.1.2.2.2.2.1,
      isRegular.1.1.2.2.2.2.2⟩,
    isRegular.1.2⟩, isRegular.2⟩

/-! ## The ambient label bound -/

/-- Postcomposition preserves the ambient label bound of a retained
representative whenever the permutation maps the bound into itself. -/
theorem definition510Equation517PhysicalRetained_labelSet_subset_postcomposeLabels
    {N : ℕ} {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (maps_to : ∀ label ∈ Finset.Icc 1 N, sigma label ∈ Finset.Icc 1 N)
    (bounded : M.labels.labelSet ⊆ Finset.Icc 1 N) :
    (M.postcomposeLabels sigma).labels.labelSet ⊆ Finset.Icc 1 N := by
  classical
  rw [LabeledMolecule.postcomposeLabels_labelSet]
  intro label hlabel
  obtain ⟨source, hsource, hvalue⟩ := Finset.mem_image.mp hlabel
  subst hvalue
  exact maps_to source (bounded hsource)

/-! ## The action on retained representatives -/

/-- Postcomposition by a root-fixing, bound-preserving ambient permutation is
an operation on the retained representatives of equation (5.17).

The underlying molecule data is untouched, so this changes only which physical
label each line carries. -/
def Definition510Equation517PhysicalRetainedRepresentative.postcomposeLabels
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : retained.1.data.incidence.Line,
      retained.1.data.layers.IsRootLine line →
        sigma (retained.1.labels line) = retained.1.labels line)
    (maps_to : ∀ label ∈ Finset.Icc 1 N, sigma label ∈ Finset.Icc 1 N) :
    Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters :=
  ⟨retained.1.postcomposeLabels sigma,
    retained.2.1.imp
      (fun isRegular ↦
        Definition57PhysicalExactIsFRepresentative.postcomposeLabels
          root_fixed isRegular)
      (fun isError ↦
        Definition57PhysicalExactIsFErrorRepresentative.postcomposeLabels
          root_fixed isError),
    definition510Equation517PhysicalRetained_labelSet_subset_postcomposeLabels
      maps_to retained.2.2⟩

@[simp]
theorem Definition510Equation517PhysicalRetainedRepresentative.postcomposeLabels_data
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : retained.1.data.incidence.Line,
      retained.1.data.layers.IsRootLine line →
        sigma (retained.1.labels line) = retained.1.labels line)
    (maps_to : ∀ label ∈ Finset.Icc 1 N, sigma label ∈ Finset.Icc 1 N) :
    (retained.postcomposeLabels sigma root_fixed maps_to).1.data =
      retained.1.data := rfl

/-! ## The physical retained label set of the moved representative -/

/-- The physical retained label set of a moved retained representative is the
image of the original retained label set.

The equation-(5.37) admissible tail subset is read off this set, so this is
the identity that will transport a tail subset along the normalization
permutation once the action is known to descend to retained classes. -/
theorem definition537PhysicalRetainedLabelSet_postcomposeLabels
    {N ell s : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedRepresentative
      N ell s parameters)
    (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : retained.1.data.incidence.Line,
      retained.1.data.layers.IsRootLine line →
        sigma (retained.1.labels line) = retained.1.labels line)
    (maps_to : ∀ label ∈ Finset.Icc 1 N, sigma label ∈ Finset.Icc 1 N) :
    definition537PhysicalRetainedLabelSet
        (definition510Equation517PhysicalRetainedClass
          (retained.postcomposeLabels sigma root_fixed maps_to)) =
      (definition537PhysicalRetainedLabelSet
        (definition510Equation517PhysicalRetainedClass retained)).image
        sigma := by
  classical
  rw [definition537PhysicalRetainedLabelSet_mk,
    definition537PhysicalRetainedLabelSet_mk]
  exact LabeledMolecule.postcomposeLabels_labelSet retained.1 sigma

end

end Boltzmann.HardSphere
