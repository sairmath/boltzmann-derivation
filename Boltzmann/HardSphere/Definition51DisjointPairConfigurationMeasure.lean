module

public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure

/-!
# Original physical coordinates for two disjoint particle subsets

Locked source: Definition 5.1(1)--(3), with the full bottom-coordinate
integration used for Definition 7.3. The original one-based physical label
carrier splits into the two supplied disjoint subsets and the complement
of their union. The chart is the existing union/complement split followed
by the inverse finite-union coordinate equivalence on the union block.

The complement is the EXISTING `Definition51ComplementConfiguration`,
indexed by original labels not in the union. It is retained, together with
its full phase volume. No cardinality-based relabeling, discarded coordinate,
additional measure hypothesis, dynamics comparison or almost-everywhere
contact statement is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory

noncomputable section

/-- Split the original physical configuration into the two literal subset
blocks and the unchanged complement of their union. -/
def definition51DisjointPairConfigurationMeasurableEquiv
    (d : ℕ) {N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) :
    Definition51FullConfiguration d N ≃ᵐ
      (Definition51PartialConfiguration d first ×
        Definition51PartialConfiguration d second) ×
      Definition51ComplementConfiguration d (first ∪ second) :=
  (definition51SplitConfigurationMeasurableEquiv d (first ∪ second)).trans
    ((MeasurableEquiv.piFinsetUnion
      (fun _ : Definition46ParticleLabel N => Boltzmann.PhasePoint d) hdisjoint).symm.prodCongr
      (MeasurableEquiv.refl
        (Definition51ComplementConfiguration d (first ∪ second))))

/-- All three chart coordinates are the ORIGINAL literal restriction maps. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_apply
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (z : Definition51FullConfiguration d N) :
    definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint z =
      ((definition51RestrictConfiguration first z,
        definition51RestrictConfiguration second z),
        definition51RestrictComplementConfiguration (first ∪ second) z) := by
  let unionChart := MeasurableEquiv.piFinsetUnion
    (fun _ : Definition46ParticleLabel N => Boltzmann.PhasePoint d) hdisjoint
  apply Prod.ext
  · apply unionChart.injective
    change unionChart (unionChart.symm
        (definition51RestrictConfiguration (first ∪ second) z)) =
      unionChart (definition51RestrictConfiguration first z,
        definition51RestrictConfiguration second z)
    calc
      _ = definition51RestrictConfiguration (first ∪ second) z :=
        unionChart.apply_symm_apply _
      _ = _ := by
        funext label
        rcases Finset.mem_union.mp label.2 with hfirst | hsecond
        · exact (Equiv.piFinsetUnion_left
            (fun _ : Definition46ParticleLabel N => Boltzmann.PhasePoint d) hdisjoint
            (f := definition51RestrictConfiguration first z)
            (g := definition51RestrictConfiguration second z) hfirst label.2).symm
        · exact (Equiv.piFinsetUnion_right
            (fun _ : Definition46ParticleLabel N => Boltzmann.PhasePoint d) hdisjoint
            (f := definition51RestrictConfiguration first z)
            (g := definition51RestrictConfiguration second z) hsecond label.2).symm
  · rfl

/-- The first chart block is restriction to the first actual physical set. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_first
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (z : Definition51FullConfiguration d N) :
    (definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint z).1.1 =
      definition51RestrictConfiguration first z :=
  congrArg (fun coordinates => coordinates.1.1)
    (definition51DisjointPairConfigurationMeasurableEquiv_apply first second hdisjoint z)

/-- The second chart block is restriction to the second actual physical set. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_second
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (z : Definition51FullConfiguration d N) :
    (definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint z).1.2 =
      definition51RestrictConfiguration second z :=
  congrArg (fun coordinates => coordinates.1.2)
    (definition51DisjointPairConfigurationMeasurableEquiv_apply first second hdisjoint z)

/-- The complete complementary block is retained without relabeling. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_complement
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (z : Definition51FullConfiguration d N) :
    (definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint z).2 =
      definition51RestrictComplementConfiguration (first ∪ second) z := rfl

/-- Reconstruction recovers the supplied first block on its original labels. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_symm_first
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (coordinates : (Definition51PartialConfiguration d first ×
      Definition51PartialConfiguration d second) ×
      Definition51ComplementConfiguration d (first ∪ second)) :
    definition51RestrictConfiguration first
        ((definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint).symm
          coordinates) = coordinates.1.1 := by
  have h := congrArg (fun output => output.1.1)
    ((definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint
      ).apply_symm_apply coordinates)
  rw [definition51DisjointPairConfigurationMeasurableEquiv_first] at h
  exact h

/-- Reconstruction recovers the supplied second block on its original labels. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_symm_second
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (coordinates : (Definition51PartialConfiguration d first ×
      Definition51PartialConfiguration d second) ×
      Definition51ComplementConfiguration d (first ∪ second)) :
    definition51RestrictConfiguration second
        ((definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint).symm
          coordinates) = coordinates.1.2 := by
  have h := congrArg (fun output => output.1.2)
    ((definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint
      ).apply_symm_apply coordinates)
  rw [definition51DisjointPairConfigurationMeasurableEquiv_second] at h
  exact h

/-- Reconstruction also recovers every supplied complementary coordinate. -/
theorem definition51DisjointPairConfigurationMeasurableEquiv_symm_complement
    {d N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second)
    (coordinates : (Definition51PartialConfiguration d first ×
      Definition51PartialConfiguration d second) ×
      Definition51ComplementConfiguration d (first ∪ second)) :
    definition51RestrictComplementConfiguration (first ∪ second)
        ((definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint).symm
          coordinates) = coordinates.2 := by
  have h := congrArg Prod.snd
    ((definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint
      ).apply_symm_apply coordinates)
  rw [definition51DisjointPairConfigurationMeasurableEquiv_complement] at h
  exact h

/-- Full original phase volume is exactly the product of BOTH subset
volumes and the entire complementary volume, with no scalar or extra measure premise. -/
theorem measurePreserving_definition51DisjointPairConfigurationMeasurableEquiv
    (d : ℕ) {N : ℕ} (first second : Definition51ParticleSubset N)
    (hdisjoint : Disjoint first second) :
    MeasurePreserving
      (definition51DisjointPairConfigurationMeasurableEquiv d first second hdisjoint)
      (volume : Measure (Definition51FullConfiguration d N))
      (((volume : Measure (Definition51PartialConfiguration d first)).prod
        (volume : Measure (Definition51PartialConfiguration d second))).prod
        (volume : Measure (Definition51ComplementConfiguration d (first ∪ second)))) := by
  letI : SigmaFinite (volume : Measure (Boltzmann.PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Boltzmann.Position d)).prod
      (volume : Measure (Boltzmann.Velocity d)))
    infer_instance
  letI : SigmaFinite
      (volume : Measure (Definition51PartialConfiguration d (first ∪ second))) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite
      (volume : Measure (Definition51ComplementConfiguration d (first ∪ second))) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have splitUnion := MeasurePreserving.symm
    (MeasurableEquiv.piFinsetUnion
      (fun _ : Definition46ParticleLabel N => Boltzmann.PhasePoint d) hdisjoint)
    (volume_preserving_piFinsetUnion
      (fun _ : Definition46ParticleLabel N => Boltzmann.PhasePoint d) hdisjoint)
  exact (splitUnion.prod (MeasurePreserving.id
    (volume : Measure (Definition51ComplementConfiguration d (first ∪ second))))).comp
      (measurePreserving_definition51SplitConfigurationMeasurableEquiv
        d (first ∪ second))

end

end Boltzmann.HardSphere
