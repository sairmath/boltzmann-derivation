module

public import Boltzmann.Molecule.Definition812CutOutputPartition

/-!
# Exact ordinary-cut integration carriers and variable volumes

Locked source: arXiv:2408.07818v3, Definition 8.3(1), Definition 8.12(2),
and the carrier/prefactor step of Proposition 8.14, printed pages 68--73.
The existing actual cut, relining and standalone component naming are used.
Its paper interpretation here is the C-only case, not the general O-segment
surgery of Definition 8.3(2). Algebraic carrier lemmas may require less than
C-only input; they do not identify that construction with the general cut.

Original integrated edges, inherited fixed parameters, empty edges, signed
real atom clocks and integer epsilon exponents are retained. A crossing
bond has exactly one integrated free copy; its fixed copy reads the same
phase and is NOT independently integrated. Ordinary Lebesgue coordinate
volume is not the singular contact distribution. No full operator Fubini,
whole-time-domain factorization, physical acceptance or Proposition 8.14
closure is asserted. See docs/CUT_INTEGRATION_CARRIERS_C540.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical MeasureTheory

noncomputable section

private theorem reindexEval {I J V : Type*} [MeasurableSpace V]
    (equiv : I ≃ J) (values : J → V) (index : I) :
    MeasurableEquiv.piCongrLeft (fun _ : I => V) equiv.symm values index = values (equiv index) := by
  simpa only [Equiv.symm_apply_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply equiv.symm
      (β := fun _ => V) values (equiv index)

private def regroup {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] :
    ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D)) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) MeasurableEquiv.prodAssoc.symm).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl D))).trans
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) MeasurableEquiv.prodAssoc).trans
          MeasurableEquiv.prodAssoc.symm)))

private theorem regroupVolume {A B C D : Type*}
    [MeasureSpace A] [MeasureSpace B] [MeasureSpace C] [MeasureSpace D]
    [SigmaFinite (volume : Measure A)] [SigmaFinite (volume : Measure B)]
    [SigmaFinite (volume : Measure C)] [SigmaFinite (volume : Measure D)] :
    MeasurePreserving (regroup : ((A × B) × (C × D)) ≃ᵐ ((A × C) × (B × D))) := by
  have first : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((A × B) × (C × D)) ≃ᵐ A × (B × (C × D))) :=
    volume_preserving_prodAssoc
  have second : MeasurePreserving
      ((MeasurableEquiv.prodAssoc : ((B × C) × D) ≃ᵐ B × (C × D)).symm) :=
    MeasurePreserving.symm _ volume_preserving_prodAssoc
  have swap : MeasurePreserving (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B) :=
    Measure.measurePreserving_swap
  have fourth : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((C × B) × D) ≃ᵐ C × (B × D)) :=
    volume_preserving_prodAssoc
  have fifth : MeasurePreserving
      ((MeasurableEquiv.prodAssoc : ((A × C) × (B × D)) ≃ᵐ A × (C × (B × D))).symm) :=
    MeasurePreserving.symm _ volume_preserving_prodAssoc
  exact fifth.comp (((MeasurePreserving.id (volume : Measure A)).prod fourth).comp
    (((MeasurePreserving.id (volume : Measure A)).prod
      (swap.prod (MeasurePreserving.id (volume : Measure D)))).comp
        (((MeasurePreserving.id (volume : Measure A)).prod second).comp first)))

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "Free" => MoleculeData.incidence (data.toyCutOutput wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (data.toyCutOutput wellFormed selection false)

/-- Split the original integrated phases into the actual free and fixed
OUTPUTS' integrated blocks,using the proved literal E-star partition. -/
def toyCutOutputPhaseMeasurableEquiv (d : ℕ) :
    Definition73StarPhaseConfiguration d data.incidence ≃ᵐ
      (Definition73StarPhaseConfiguration d Free × Definition73StarPhaseConfiguration d Fixed) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
      (data.toyCutOutputStarSumEquiv wellFormed selection).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Boltzmann.PhasePoint d))

/-- Each source atom's signed clock goes to the same atom of its actual
output,not to a renumbered or clamped time. -/
def toyCutOutputTimeMeasurableEquiv :
    Definition73RealAtomTimes data.incidence ≃ᵐ
      (Definition73RealAtomTimes Free × Definition73RealAtomTimes Fixed) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
      (data.toyCutOutputAtomSumEquiv wellFormed selection).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

/-- The genuine original full-real integration carrier splits into the two
actual output integration carriers. Supplied original fixed ends are not
integrated,and new fixed copies still use the dependent reader. -/
def toyCutOutputRealAssociatedMeasurableEquiv (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence ≃ᵐ
      (Definition73RealAssociatedVariables d Free × Definition73RealAssociatedVariables d Fixed) :=
  (MeasurableEquiv.prodCongr (data.toyCutOutputPhaseMeasurableEquiv wellFormed selection d)
    (data.toyCutOutputTimeMeasurableEquiv wellFormed selection)).trans regroup

/-- Jacobian-one ordinary phase-volume partition on the actual carriers. -/
theorem measurePreserving_toyCutOutputPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (data.toyCutOutputPhaseMeasurableEquiv wellFormed selection d)
      (volume : Measure (Definition73StarPhaseConfiguration d data.incidence))
      ((volume : Measure (Definition73StarPhaseConfiguration d Free)).prod
        (volume : Measure (Definition73StarPhaseConfiguration d Fixed))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)).comp
    (volume_measurePreserving_piCongrLeft
      (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
      (data.toyCutOutputStarSumEquiv wellFormed selection).symm)

/-- The same exact ordinary real time-volume partition,including empty
atom carriers and all signed real clocks. -/
theorem measurePreserving_toyCutOutputTimeMeasurableEquiv :
    MeasurePreserving (data.toyCutOutputTimeMeasurableEquiv wellFormed selection)
      (volume : Measure (Definition73RealAtomTimes data.incidence))
      ((volume : Measure (Definition73RealAtomTimes Free)).prod
        (volume : Measure (Definition73RealAtomTimes Fixed))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
      (data.toyCutOutputAtomSumEquiv wellFormed selection).symm)

set_option maxHeartbeats 800000 in
/-- Original dz_Estar dt is EXACTLY the product of the two actual output
integration volumes. This does NOT assert factorization of the singular
contact distribution or the whole strict-time indicator. -/
theorem measurePreserving_toyCutOutputRealAssociatedMeasurableEquiv (d : ℕ) :
    MeasurePreserving (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d)
      (definition73RealAssociatedLebesgueVolume d data.incidence)
      ((definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed)) := by
  have initial :=
    (data.measurePreserving_toyCutOutputPhaseMeasurableEquiv wellFormed selection d).prod
      (data.measurePreserving_toyCutOutputTimeMeasurableEquiv wellFormed selection)
  have finish := regroupVolume
    (A := Definition73StarPhaseConfiguration d Free)
    (B := Definition73StarPhaseConfiguration d Fixed)
    (C := Definition73RealAtomTimes Free) (D := Definition73RealAtomTimes Fixed)
  exact finish.comp initial

/-- Free-output phases read the exact original integrated edge. -/
theorem toyCutOutputRealAssociatedMeasurableEquiv_free_phase (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : Definition73StarEdge Free) :
    (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.1 edge =
      input.1 (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inl edge)) := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
    (data.toyCutOutputStarSumEquiv wellFormed selection).symm input.1 (Sum.inl edge) = _
  exact reindexEval _ _ _

/-- Fixed-remainder INTEGRATED phases read their original integrated edge;
the new FIXED parameters are not in this carrier. -/
theorem toyCutOutputRealAssociatedMeasurableEquiv_fixed_phase (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : Definition73StarEdge Fixed) :
    (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).2.1 edge =
      input.1 (data.toyCutOutputStarSumEquiv wellFormed selection (Sum.inr edge)) := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
    (data.toyCutOutputStarSumEquiv wellFormed selection).symm input.1 (Sum.inr edge) = _
  exact reindexEval _ _ _

/-- The free output keeps each same original atom's real time. -/
theorem toyCutOutputRealAssociatedMeasurableEquiv_free_time (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence) (atom : (Free).Atom) :
    (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).1.2 atom =
      input.2 (data.toyCutOutputAtoms wellFormed selection true atom).val := by
  change MeasurableEquiv.piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
    (data.toyCutOutputAtomSumEquiv wellFormed selection).symm input.2 (Sum.inl atom) = _
  exact reindexEval _ _ _

/-- The fixed remainder keeps each same original atom's real time. -/
theorem toyCutOutputRealAssociatedMeasurableEquiv_fixed_time (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence) (atom : (Fixed).Atom) :
    (data.toyCutOutputRealAssociatedMeasurableEquiv wellFormed selection d input).2.2 atom =
      input.2 (data.toyCutOutputAtoms wellFormed selection false atom).val := by
  change MeasurableEquiv.piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
    (data.toyCutOutputAtomSumEquiv wellFormed selection).symm input.2 (Sum.inr atom) = _
  exact reindexEval _ _ _

end
end Boltzmann.Molecule.MoleculeData
