module

public import Boltzmann.Molecule.Definition812GeneralCutOutputCarriers
public import Boltzmann.Molecule.Definition812GeneralCutPhaseVolume

/-!
# Actual general-cut output integration volumes

Locked source: Definition 8.3(2), Definition 8.12(3), Proposition 8.14,
printed pages 68--74. This uses the constructed GENERAL cut and its two
actual standalone outputs, not the ordinary C-only cut construction.
The exact summed output star carrier is composed with the independently
proved original-star equivalence. Every original signed atom clock is
retained. Product Lebesgue volume is then split into the actual free and
fixed output volumes, in that order, including empty carriers.

This removes an integration-carrier obligation; it is NOT a contact-measure
factorization. Inherited and new fixed parameters are not integrated.
Their dependent anchor prescription, original singular factors, whole
strict domain, SAME Q and the ordered operator identity remain separate.
Cross-side initial links are not silently assigned to an output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData.GeneralCutOutputVolume

open Classical MeasureTheory GeneralCutComponents GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutStarData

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

local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)

/-- Compose the actual standalone star-carrier partition with the proved
whole-cut ORIGINAL star-label equivalence. This is not the new incidence map. -/
def generalCutOutputOriginalStarSumEquiv :
    Definition73StarEdge Free ⊕ Definition73StarEdge Fixed ≃
      Definition73StarEdge data.incidence :=
  (generalCutOutputStarSumEquiv data wellFormed selection).trans
    (generalCutStarEdgeEquiv wellFormed.linePathWellFormed
      wellFormed.parentAcyclic selection)

/-- Split the original integrated phases into the actual free and fixed
OUTPUTS' integrated blocks,using the proved literal E-star partition. -/
def generalCutOutputPhaseMeasurableEquiv (d : ℕ) :
    Definition73StarPhaseConfiguration d data.incidence ≃ᵐ
      (Definition73StarPhaseConfiguration d Free × Definition73StarPhaseConfiguration d Fixed) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
      (generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Boltzmann.PhasePoint d))

/-- Each source atom's signed clock goes to the same atom of its actual
output,not to a clamped, shifted or otherwise substituted time. -/
def generalCutOutputTimeMeasurableEquiv :
    Definition73RealAtomTimes data.incidence ≃ᵐ
      (Definition73RealAtomTimes Free × Definition73RealAtomTimes Fixed) :=
  (MeasurableEquiv.piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
      (generalCutOutputAtomSumEquiv data wellFormed selection).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

/-- The genuine original full-real integration carrier splits into the two
actual output integration carriers. Supplied original fixed ends are not
integrated; new fixed copies are parameters, not additional independent
integration variables. -/
def generalCutOutputRealAssociatedMeasurableEquiv (d : ℕ) :
    Definition73RealAssociatedVariables d data.incidence ≃ᵐ
      (Definition73RealAssociatedVariables d Free × Definition73RealAssociatedVariables d Fixed) :=
  (MeasurableEquiv.prodCongr (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d)
    (generalCutOutputTimeMeasurableEquiv data wellFormed selection)).trans regroup

/-- Jacobian-one ordinary phase-volume partition on the actual carriers. -/
theorem measurePreserving_generalCutOutputPhaseMeasurableEquiv (d : ℕ) :
    MeasurePreserving (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d)
      (volume : Measure (Definition73StarPhaseConfiguration d data.incidence))
      ((volume : Measure (Definition73StarPhaseConfiguration d Free)).prod
        (volume : Measure (Definition73StarPhaseConfiguration d Fixed))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)).comp
    (volume_measurePreserving_piCongrLeft
      (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
      (generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm)

/-- The same exact ordinary real time-volume partition,including empty
atom carriers and all signed real clocks. -/
theorem measurePreserving_generalCutOutputTimeMeasurableEquiv :
    MeasurePreserving (generalCutOutputTimeMeasurableEquiv data wellFormed selection)
      (volume : Measure (Definition73RealAtomTimes data.incidence))
      ((volume : Measure (Definition73RealAtomTimes Free)).prod
        (volume : Measure (Definition73RealAtomTimes Fixed))) := by
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
      (generalCutOutputAtomSumEquiv data wellFormed selection).symm)

/-- Original dz_Estar dt is EXACTLY the product of the two actual output
integration volumes. This does NOT assert factorization of the singular
contact distribution or the whole strict-time indicator. -/
theorem measurePreserving_generalCutOutputRealAssociatedMeasurableEquiv (d : ℕ) :
    MeasurePreserving (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d)
      (definition73RealAssociatedLebesgueVolume d data.incidence)
      ((definition73RealAssociatedLebesgueVolume d Free).prod
        (definition73RealAssociatedLebesgueVolume d Fixed)) := by
  have initial :=
    (measurePreserving_generalCutOutputPhaseMeasurableEquiv data wellFormed selection d).prod
      (measurePreserving_generalCutOutputTimeMeasurableEquiv data wellFormed selection)
  have finish := regroupVolume
    (A := Definition73StarPhaseConfiguration d Free)
    (B := Definition73StarPhaseConfiguration d Fixed)
    (C := Definition73RealAtomTimes Free) (D := Definition73RealAtomTimes Fixed)
  exact finish.comp initial

/-- Free-output phases read the exact original integrated edge. -/
theorem generalCutOutputRealAssociatedMeasurableEquiv_free_phase (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : Definition73StarEdge Free) :
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1.1 edge =
      input.1 (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inl edge)) := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
    (generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm input.1 (Sum.inl edge) = _
  exact reindexEval _ _ _

/-- Fixed-remainder INTEGRATED phases read their original integrated edge;
the new FIXED parameters are not in this carrier. -/
theorem generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence)
    (edge : Definition73StarEdge Fixed) :
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2.1 edge =
      input.1 (generalCutOutputOriginalStarSumEquiv data wellFormed selection (Sum.inr edge)) := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge Free ⊕ Definition73StarEdge Fixed => Boltzmann.PhasePoint d)
    (generalCutOutputOriginalStarSumEquiv data wellFormed selection).symm input.1 (Sum.inr edge) = _
  exact reindexEval _ _ _

/-- The free output keeps each same original atom's real time. -/
theorem generalCutOutputRealAssociatedMeasurableEquiv_free_time (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence) (atom : (Free).Atom) :
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).1.2 atom =
      input.2 (generalCutOutputAtomEquiv data wellFormed selection true atom).val := by
  change MeasurableEquiv.piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
    (generalCutOutputAtomSumEquiv data wellFormed selection).symm input.2 (Sum.inl atom) = _
  exact reindexEval _ _ _

/-- The fixed remainder keeps each same original atom's real time. -/
theorem generalCutOutputRealAssociatedMeasurableEquiv_fixed_time (d : ℕ)
    (input : Definition73RealAssociatedVariables d data.incidence) (atom : (Fixed).Atom) :
    (generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d input).2.2 atom =
      input.2 (generalCutOutputAtomEquiv data wellFormed selection false atom).val := by
  change MeasurableEquiv.piCongrLeft (fun _ : (Free).Atom ⊕ (Fixed).Atom => ℝ)
    (generalCutOutputAtomSumEquiv data wellFormed selection).symm input.2 (Sum.inr atom) = _
  exact reindexEval _ _ _

end
end Boltzmann.Molecule.MoleculeData.GeneralCutOutputVolume
