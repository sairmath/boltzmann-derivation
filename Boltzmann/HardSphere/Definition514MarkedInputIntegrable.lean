module

public import Boltzmann.HardSphere.Definition514MarkedPenroseSummandNaturality
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of the tensor input `f^A ⊗ E_H` of equation (5.42)

Locked source: arXiv:2408.07818v3, equation (5.42) and Proposition 5.16,
printed pages 49-50.

The bracketed input of (5.42) is the tensor power of `f^A` on the lines
outside `H` times the cumulant `E_H` on the lines of `H`.  Splitting the
configuration into the `H`-lines and the others, the input is a product of a
function of the first block and a function of the second, each integrable
when `f^A` and `E_H` are; Fubini gives integrability of the input.  With
CYCLE 341 this discharges the tensor-input hypothesis of the (5.42)
integrability.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped BigOperators Classical

noncomputable section

variable {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  (marked : Definition514MarkedExactFAtRoot parameters ell Q)

/-- A coordinate index whose line carries a label of `H`. -/
def Definition514IsMarkedIndex (k : Fin marked.molecule.1.data.incidence.lineCount) : Prop :=
  marked.molecule.1.labels ⟨k⟩ ∈ marked.previousLabels

/-- The labels of `H` index the marked coordinates. -/
def definition514MarkedLabelIndexEquiv :
    {label : ℕ // label ∈ marked.previousLabels} ≃
      {k : Fin marked.molecule.1.data.incidence.lineCount // Definition514IsMarkedIndex marked k} where
  toFun label := ⟨(definition514MarkedLineOfPreviousLabel marked label).val, by
    show marked.molecule.1.labels ⟨(definition514MarkedLineOfPreviousLabel marked label).val⟩ ∈ _
    rw [show (⟨(definition514MarkedLineOfPreviousLabel marked label).val⟩ :
        marked.molecule.1.data.incidence.Line) =
        definition514MarkedLineOfPreviousLabel marked label from rfl,
      definition514MarkedLineOfPreviousLabel_label]
    exact label.2⟩
  invFun k := ⟨marked.molecule.1.labels ⟨k.1⟩, k.2⟩
  left_inv label := by
    apply Subtype.ext
    show marked.molecule.1.labels ⟨(definition514MarkedLineOfPreviousLabel marked label).val⟩ =
      label.1
    exact definition514MarkedLineOfPreviousLabel_label marked label
  right_inv k := by
    apply Subtype.ext
    show (definition514MarkedLineOfPreviousLabel marked ⟨marked.molecule.1.labels ⟨k.1⟩, k.2⟩).val =
      k.1
    have hlabel := definition514MarkedLineOfPreviousLabel_label marked
      ⟨marked.molecule.1.labels ⟨k.1⟩, k.2⟩
    have hline : definition514MarkedLineOfPreviousLabel marked
        ⟨marked.molecule.1.labels ⟨k.1⟩, k.2⟩ = ⟨k.1⟩ :=
      marked.molecule.1.labels.injective hlabel
    rw [hline]

/-- The split of a configuration into its marked and unmarked coordinates. -/
def definition514MarkedSplit :
    Boltzmann.Configuration d marked.molecule.1.data.incidence.lineCount ≃ᵐ
      ({k // Definition514IsMarkedIndex marked k} → Boltzmann.PhasePoint d) ×
        ({k // ¬ Definition514IsMarkedIndex marked k} → Boltzmann.PhasePoint d) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Boltzmann.PhasePoint d)
    (Definition514IsMarkedIndex marked)

theorem measurePreserving_definition514MarkedSplit :
    MeasurePreserving (definition514MarkedSplit (d := d) marked)
      (volume : Measure (Boltzmann.Configuration d marked.molecule.1.data.incidence.lineCount))
      ((volume : Measure ({k // Definition514IsMarkedIndex marked k} → Boltzmann.PhasePoint d)).prod
        (volume : Measure ({k // ¬ Definition514IsMarkedIndex marked k} →
          Boltzmann.PhasePoint d))) := by
  convert measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : Fin marked.molecule.1.data.incidence.lineCount => Boltzmann.PhasePoint d)
    (fun _ => (volume : Measure (Boltzmann.PhasePoint d))) (Definition514IsMarkedIndex marked)
    using 1 <;> rfl

/-- The cumulant factor as a function of the marked coordinates. -/
def definition514MarkedCumulantFactor (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (zH : {k // Definition514IsMarkedIndex marked k} → Boltzmann.PhasePoint d) : ℝ :=
  EH fun label => zH (definition514MarkedLabelIndexEquiv marked label)

/-- The tensor factor as a function of the unmarked coordinates. -/
def definition514MarkedTensorFactor (fA : Boltzmann.PhasePoint d → ℝ)
    (zR : {k // ¬ Definition514IsMarkedIndex marked k} → Boltzmann.PhasePoint d) : ℝ :=
  ∏ k : {k // ¬ Definition514IsMarkedIndex marked k}, fA (zR k)

/-- The input of (5.42) factors through the split. -/
theorem definition514MarkedEquation542Input_eq_split
    (fA : Boltzmann.PhasePoint d → ℝ) (EH : Definition514MarkedLabelConfiguration d marked → ℝ)
    (z : Boltzmann.Configuration d marked.molecule.1.data.incidence.lineCount) :
    definition514MarkedEquation542Input d marked fA EH z =
      definition514MarkedCumulantFactor marked EH (definition514MarkedSplit marked z).1 *
        definition514MarkedTensorFactor marked fA (definition514MarkedSplit marked z).2 := by
  unfold definition514MarkedEquation542Input definition514MarkedCumulantFactor
    definition514MarkedTensorFactor
  rw [mul_comm]
  congr 1
  let h : Fin marked.molecule.1.data.incidence.lineCount → ℝ := fun k =>
    if marked.molecule.1.labels ⟨k⟩ ∈ marked.previousLabels then 1 else fA (z k)
  have hlines : (∏ line : marked.molecule.1.data.incidence.Line,
      (if marked.molecule.1.labels line ∈ marked.previousLabels then 1 else fA (z line.val))) =
      ∏ k, h k :=
    Fintype.prod_equiv Identity.equivFin _ _ (fun line => rfl)
  rw [hlines, ← Fintype.prod_subtype_mul_prod_subtype (Definition514IsMarkedIndex marked) h]
  have hmarked : (∏ k : {k // Definition514IsMarkedIndex marked k}, h k.1) = 1 :=
    Finset.prod_eq_one fun k _ => ite_eq_left k.2
  rw [hmarked, one_mul]
  exact Finset.prod_congr rfl fun k _ => ite_eq_right k.2

/-- **The tensor input `f^A ⊗ E_H` is integrable** when `f^A` and `E_H` are. -/
theorem definition514MarkedEquation542Input_integrable
    {fA : Boltzmann.PhasePoint d → ℝ} (hfA : Integrable fA)
    {EH : Definition514MarkedLabelConfiguration d marked → ℝ} (hEH : Integrable EH) :
    Integrable (definition514MarkedEquation542Input d marked fA EH) := by
  have hG : Integrable (definition514MarkedCumulantFactor marked EH) := by
    have hmp := volume_measurePreserving_piCongrLeft (fun _ => Boltzmann.PhasePoint d)
      (definition514MarkedLabelIndexEquiv marked).symm
    refine ((hmp.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ => Boltzmann.PhasePoint d)
      (definition514MarkedLabelIndexEquiv marked).symm).measurableEmbedding).mpr hEH).congr
      (Filter.Eventually.of_forall fun zH => ?_)
    unfold definition514MarkedCumulantFactor
    show EH _ = EH _
    congr 1
    funext label
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hF : Integrable (definition514MarkedTensorFactor marked fA) := by
    unfold definition514MarkedTensorFactor
    exact Integrable.fintype_prod_dep fun _ => hfA
  have hprod := hG.mul_prod hF
  have hcomp := ((measurePreserving_definition514MarkedSplit marked).integrable_comp_emb
    (definition514MarkedSplit marked).measurableEmbedding).mpr hprod
  refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
  exact (definition514MarkedEquation542Input_eq_split marked fA EH z).symm

end

end Boltzmann.HardSphere

/-! The frozen-history extension below reuses every existing marked split
and input identity above. Ordinary input integrability is unchanged. -/
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory
open scoped BigOperators
noncomputable section

private theorem integrable_split_history
    {X Y Z R : Type*} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z] [MeasureSpace R]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [SigmaFinite (volume : Measure Z)] [SigmaFinite (volume : Measure R)]
    (split : X ≃ᵐ Y × Z) (preserving : MeasurePreserving split)
    (prior : Y × R → ℝ) (priorL1 : Integrable prior)
    (factor : Z → ℝ) (factorL1 : Integrable factor) :
    Integrable (fun input : X × R => prior ((split input.1).1, input.2) * factor (split input.1).2) := by
  let chart : X × R ≃ᵐ (Y × R) × Z :=
    ((split.prodCongr (MeasurableEquiv.refl R)).trans MeasurableEquiv.prodAssoc).trans
      (((MeasurableEquiv.refl Y).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
  have assoc : MeasurePreserving (MeasurableEquiv.prodAssoc : (Y × R) × Z ≃ᵐ Y × (R × Z)) :=
    volume_preserving_prodAssoc
  have chartMP : MeasurePreserving chart :=
    (assoc.symm MeasurableEquiv.prodAssoc).comp
      (((MeasurePreserving.id (volume : Measure Y)).prod
        (Measure.measurePreserving_swap (μ := (volume : Measure Z)) (ν := (volume : Measure R)))).comp
          (volume_preserving_prodAssoc.comp (preserving.prod (MeasurePreserving.id (volume : Measure R)))))
  exact chartMP.integrable_comp_of_integrable (priorL1.mul_prod factorL1)

/-- The literal original source input fA on new particles and the entire
prior kernel on H and its history is jointly integrable. This is the history
extension of the accepted equation-(5.42) tensor-input theorem, using the
same marked coordinates and original equation-(5.42) input definition. -/
theorem definition514MarkedEquation542Input_history_integrable
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d : ℕ} {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (fA : PhasePoint d → ℝ) (factorL1 : Integrable fA)
    (prior : Definition514MarkedLabelConfiguration d marked × R → ℝ) (priorL1 : Integrable prior) :
    Integrable (fun input : Configuration d marked.molecule.1.data.incidence.lineCount × R =>
      definition514MarkedEquation542Input d marked fA (fun root => prior (root, input.2)) input.1) := by
  haveI : SigmaFinite (volume : Measure (Configuration d marked.molecule.1.data.incidence.lineCount)) :=
    Measure.pi.sigmaFinite _
  let Marked := {k // Definition514IsMarkedIndex marked k} → PhasePoint d
  let Unmarked := {k // ¬ Definition514IsMarkedIndex marked k} → PhasePoint d
  haveI : SigmaFinite (volume : Measure Marked) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure Unmarked) := Measure.pi.sigmaFinite _
  let names := definition514MarkedLabelIndexEquiv marked
  let labelChart := MeasurableEquiv.piCongrLeft
    (fun _ : {label : ℕ // label ∈ marked.previousLabels} => PhasePoint d) names.symm
  have labelMP : MeasurePreserving labelChart := volume_measurePreserving_piCongrLeft _ names.symm
  let jointPrior : Marked × R → ℝ := fun input =>
    definition514MarkedCumulantFactor marked (fun root => prior (root, input.2)) input.1
  have jointPriorL1 : Integrable jointPrior := by
    have result := (labelMP.prod (MeasurePreserving.id (volume : Measure R))).integrable_comp_of_integrable priorL1
    apply result.congr
    filter_upwards [] with input
    apply congrArg prior
    apply Prod.ext
    · funext label
      change labelChart input.1 label = input.1 (names label)
      simpa only [Equiv.symm_apply_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply names.symm
          (β := fun _ : {label : ℕ // label ∈ marked.previousLabels} => PhasePoint d) input.1 (names label)
    · rfl
  have tensorL1 : Integrable (definition514MarkedTensorFactor marked fA) :=
    Integrable.fintype_prod_dep (fun _ => factorL1)
  have joint := integrable_split_history (definition514MarkedSplit (d := d) marked)
    (measurePreserving_definition514MarkedSplit marked) jointPrior jointPriorL1 _ tensorL1
  apply joint.congr
  filter_upwards [] with input
  exact (definition514MarkedEquation542Input_eq_split marked fA
    (fun root => prior (root, input.2)) input.1).symm


end
end Boltzmann.HardSphere
