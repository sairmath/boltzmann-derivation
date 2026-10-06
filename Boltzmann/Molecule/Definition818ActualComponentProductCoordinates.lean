module

public import Boltzmann.Molecule.Definition818ActualComponentCoordinates

/-!
# Ordinary associated coordinates grouped by actual complete component

The literal star-phase and signed-time partitions are paired component by
component. The resulting dependent product includes every actual complete
component, including isolated empty-edge components and components with no
atoms. It preserves exactly the ordinary full-real associated volume.

Fixed-end values remain external parameters. No fixed-end orientation,
fullness, C/O-kind or dimension assumption is added, and no singular source
factorization, physical restriction or native boundary volume is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualComponentProductCoordinates

open Classical MeasureTheory MeasureTheory.Measure Set ActualComponentCarrierPartition

noncomputable section

/-- Pair two genuinely dependent coordinate families at each common index.
Neither family is replaced by a uniform carrier. -/
def dependentPiProdMeasurableEquiv {ι : Type*} (A B : ι → Type*)
    [∀ index, MeasurableSpace (A index)] [∀ index, MeasurableSpace (B index)] :
    ((∀ index, A index) × (∀ index, B index)) ≃ᵐ
      (∀ index, A index × B index) where
  toEquiv := (Equiv.arrowProdEquivProdArrow ι A B).symm
  measurable_toFun := measurable_pi_lambda _ fun index =>
    ((measurable_pi_apply index).comp measurable_fst).prodMk
      ((measurable_pi_apply index).comp measurable_snd)
  measurable_invFun :=
    (measurable_pi_lambda _ fun index =>
      measurable_fst.comp (measurable_pi_apply index)).prodMk
    (measurable_pi_lambda _ fun index =>
      measurable_snd.comp (measurable_pi_apply index))

/-- Finite dependent regrouping preserves the product measures themselves.
The argument uses measurable rectangles and does not divide by any mass. -/
theorem measurePreserving_dependentPiProdMeasurableEquiv
    {ι : Type*} [Fintype ι] {A B : ι → Type*}
    [∀ index, MeasurableSpace (A index)] [∀ index, MeasurableSpace (B index)]
    (μ : ∀ index, Measure (A index)) (ν : ∀ index, Measure (B index))
    [∀ index, SigmaFinite (μ index)] [∀ index, SigmaFinite (ν index)] :
    MeasurePreserving (dependentPiProdMeasurableEquiv A B)
      ((Measure.pi μ).prod (Measure.pi ν))
      (Measure.pi fun index => (μ index).prod (ν index)) := by
  let inverse := (dependentPiProdMeasurableEquiv A B).symm
  refine MeasurePreserving.symm inverse ?_
  refine ⟨inverse.measurable, ?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun index => (μ index).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi (fun index => (ν index).toFiniteSpanningSetsIn))) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi
        (fun index => (μ index).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi
        (fun index => (ν index).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
    rw [MeasurableEquiv.map_apply]
    rw [show inverse ⁻¹' (univ.pi s ×ˢ univ.pi t) =
        (univ.pi fun index => s index ×ˢ t index) by
      change Equiv.arrowProdEquivProdArrow ι A B ⁻¹'
        (univ.pi s ×ˢ univ.pi t) = _
      ext
      simp [Set.mem_pi, forall_and]]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi,
      Finset.prod_mul_distrib]

variable (data : MoleculeData) (wellFormed : data.WellFormed)

local notation "Part" => fun component : data.incidence.MoleculeComponent =>
  MoleculeData.incidence (componentRestrictionData data wellFormed (singleton component))

/-- The actual whole associated carrier is equivalent to the dependent
family of associated carriers of its actual singleton components. -/
def associatedMeasurableEquiv (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence ≃ᵐ
      (∀ component, Definition73RealAssociatedVariables d (Part component)) :=
  (ActualComponentCoordinates.associatedMeasurableEquiv data wellFormed d).trans
    (dependentPiProdMeasurableEquiv
      (fun component => Definition73StarPhaseConfiguration d (Part component))
      (fun component => Definition73RealAtomTimes (Part component)))

/-- Each component phase is read at the SAME original integrated edge. -/
theorem associatedMeasurableEquiv_phase (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73StarEdge (Part component)) :
    (associatedMeasurableEquiv data wellFormed d input component).1 edge =
      input.1 (starSigmaEquiv data wellFormed ⟨component, edge⟩) := rfl

/-- Every component clock is its literal original real clock. -/
theorem associatedMeasurableEquiv_time (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (component : data.incidence.MoleculeComponent) (atom : (Part component).Atom) :
    (associatedMeasurableEquiv data wellFormed d input component).2 atom =
      input.2 (atomSigmaEquiv data wellFormed ⟨component, atom⟩) := rfl

/-- Reassembly restores each original integrated phase, including every
isolated empty edge, from its actual component coordinate. -/
theorem associatedMeasurableEquiv_symm_phase (d : ℕ)
    (input : ∀ component, Definition73RealAssociatedVariables d (Part component))
    (component : data.incidence.MoleculeComponent)
    (edge : Definition73StarEdge (Part component)) :
    ((associatedMeasurableEquiv data wellFormed d).symm input).1
        (starSigmaEquiv data wellFormed ⟨component, edge⟩) =
      (input component).1 edge :=
  congrArg (fun output => (output component).1 edge)
    ((associatedMeasurableEquiv data wellFormed d).apply_symm_apply input)

/-- Reassembly restores the signed time at every original atom. -/
theorem associatedMeasurableEquiv_symm_time (d : ℕ)
    (input : ∀ component, Definition73RealAssociatedVariables d (Part component))
    (component : data.incidence.MoleculeComponent) (atom : (Part component).Atom) :
    ((associatedMeasurableEquiv data wellFormed d).symm input).2
        (atomSigmaEquiv data wellFormed ⟨component, atom⟩) =
      (input component).2 atom :=
  congrArg (fun output => (output component).2 atom)
    ((associatedMeasurableEquiv data wellFormed d).apply_symm_apply input)

/-- Exact ordinary product volume on the actual component associated
carriers. Empty phase/time factors use their existing finite-product volume. -/
theorem measurePreserving_associatedMeasurableEquiv (d : ℕ) :
    MeasurePreserving (associatedMeasurableEquiv data wellFormed d)
      (definition73RealAssociatedLebesgueVolume d data.incidence)
      (Measure.pi fun component =>
        definition73RealAssociatedLebesgueVolume d (Part component)) :=
  (measurePreserving_dependentPiProdMeasurableEquiv
    (fun component =>
      (volume : Measure (Definition73StarPhaseConfiguration d (Part component))))
    (fun component =>
      (volume : Measure (Definition73RealAtomTimes (Part component))))).comp
    (ActualComponentCoordinates.measurePreserving_associatedMeasurableEquiv
      data wellFormed d)

end

end Boltzmann.Molecule.ActualComponentProductCoordinates
