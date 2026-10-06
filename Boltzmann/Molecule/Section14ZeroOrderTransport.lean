module

public import Boltzmann.Molecule.Section14ZeroOrderReduction

/-!
# The original zero-order transport operator

Collapse the actual prescribed-flow preimage series using the unique
inverse free trajectory and the proved original reduction indicator.
This is the transport step of the physical free input in (14.6).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical HardSphere
open scoped BigOperators NNReal
noncomputable section

variable {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (exactT : MoleculeData.ExactIsTRepresentative parameters M)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
  (atoms : M.data.incidence.atomCount = 0)
  {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity d}
  (realization : AssociatedIntegralRealization d epsilon tau fA M)

include exactT rhoZero atoms hd positive

/-- The unsigned original operator has exactly the inverse free-transport
value, for every target configuration of the actual zero-order molecule. -/
theorem section14_zeroOrder_absoluteTransport
    (input : Configuration d M.data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable realization.flow realization.reducesToM tau input)
    (target : Configuration d M.data.incidence.lineCount) :
    absoluteAssociatedTransportOperator realization.flow realization.reducesToM tau input summable target =
      input (fun particle => Kinetic.freeTransport (-(tau.val : ℝ)) (target particle)) := by
  let time := associatedTransportTime M.data tau.val
  letI := section14_zeroOrder_flowPreimageUnique exactT rhoZero atoms realization time target
  rw [absoluteAssociatedTransportOperator_eq_tsum, tsum_fintype]
  simp only [Finset.univ_unique, Finset.sum_singleton,
    section14_zeroOrder_reductionIndicator_eq_one exactT rhoZero atoms hd positive realization, one_mul]
  change input (fun particle => Kinetic.freeTransport (-(time : ℝ)) (target particle)) = _
  have duration : time = tau.val := by
    simp only [time, associatedTransportTime, associatedLayerCount, exactT.1, exactT.2.1,
      Nat.sub_self, zero_add, Nat.cast_one, one_mul]
  rw [duration]

/-- With no atoms the original overlap sign is one, so the signed
operator has the same physical inverse free-transport value. -/
theorem section14_zeroOrder_signedTransport
    (input : Configuration d M.data.incidence.lineCount → ℝ)
    (summable : AssociatedTransportSummable realization.flow realization.reducesToM tau input)
    (target : Configuration d M.data.incidence.lineCount) :
    associatedTransportOperator realization.flow realization.reducesToM tau input summable target =
      input (fun particle => Kinetic.freeTransport (-(tau.val : ℝ)) (target particle)) := by
  letI : IsEmpty M.data.incidence.Atom := ⟨fun atom => Fin.elim0 (Fin.cast atoms atom.val)⟩
  have overlaps : M.data.incidence.overlapAtoms = ∅ := Finset.eq_empty_of_isEmpty _
  rw [associatedTransportOperator,
    section14_zeroOrder_absoluteTransport exactT rhoZero atoms hd positive realization,
    overlapAtomSign, RawIncidence.overlapAtomNumber, overlaps, Finset.card_empty, pow_zero, one_mul]

end
end Boltzmann.Molecule
