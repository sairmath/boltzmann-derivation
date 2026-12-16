module

public import Boltzmann.HardSphere.Section5ExactComponentRegularState
public import Boltzmann.HardSphere.Section5TopologicalClusterAdmissibility

/-!
# Distinct original clocks of all actual component body reductions

The existing physical-input disjoint-witness time separation is shared
with an arbitrary exact component family. Each actual component reduction
already has injective C-clocks. The proved source/component atom partition
therefore gives injective clocks on the reconstructed ORIGINAL ambient
state. One input conull set precedes every actual witness family.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : ℝ≥0)
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k)
    (Definition55ExactComponentRealization N ell) ambient)

private theorem ae_componentWitnesses_times_ne :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (first second : Definition55ComponentLabel k), first ≠ second →
        ∀ (firstWitness : ActualMoleculeWitness hd positive Lambda Gamma tau (family.component first) initial)
          (secondWitness : ActualMoleculeWitness hd positive Lambda Gamma tau (family.component second) initial)
          (firstAtom : (family.component first).data.incidence.Atom)
          (secondAtom : (family.component second).data.incidence.Atom),
          firstWitness.reduction.events.eventTime firstAtom ≠ secondWitness.reduction.events.eventTime secondAtom := by
  rw [ae_all_iff]
  intro first
  rw [ae_all_iff]
  intro second
  by_cases equal : first = second
  · exact Filter.Eventually.of_forall (fun _ different => (different equal).elim)
  filter_upwards [ae_disjointWitnesses_atom_times_ne hd positive (tau := tau)
    (Lambda := Lambda) (Gamma := Gamma) (family.pair first second equal)] with initial separated
  intro _
  exact separated

/-- The reconstructed whole state's original atom clocks are injective on
one physical input conull set before ALL actual component BODY witnesses.
No global clock separation or reduced-trajectory premise is supplied. -/
theorem ae_exactComponentState_clock_injective
    (restrictions : ∀ index, ComponentRestrictionRealization ambient.1.data
      (family.component index).data {family.componentEquiv index}) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ witnesses : (index : Definition55ComponentLabel k) →
        ActualMoleculeWitness hd positive Lambda Gamma tau (family.component index) initial,
        Function.Injective ((exactComponentStateEquiv family restrictions d).symm
          (fun index => ((witnesses index).reduction.absoluteClockEdgePhase,
            (witnesses index).reduction.absoluteClockAtomTimes))).2 := by
  filter_upwards [ae_componentWitnesses_times_ne hd positive Lambda Gamma tau family]
    with initial separated
  intro witnesses
  let states := fun index => ((witnesses index).reduction.absoluteClockEdgePhase,
    (witnesses index).reduction.absoluteClockAtomTimes)
  let state := (exactComponentStateEquiv family restrictions d).symm states
  have clock (index : Definition55ComponentLabel k) (atom : (family.component index).data.incidence.Atom) :
      state.2 (exactComponentAtomFamilyEquiv family restrictions ⟨index, atom⟩) =
        (witnesses index).reduction.absoluteClockAtomTimes atom :=
    congrArg (fun localState => localState.2 atom)
      (exactComponentStateEquiv_symm_pullback family restrictions d states index)
  intro first second equal
  obtain ⟨⟨firstIndex, firstAtom⟩, rfl⟩ :=
    (exactComponentAtomFamilyEquiv family restrictions).surjective first
  obtain ⟨⟨secondIndex, secondAtom⟩, rfl⟩ :=
    (exactComponentAtomFamilyEquiv family restrictions).surjective second
  change state.2 _ = state.2 _ at equal
  rw [clock, clock] at equal
  by_cases sameIndex : firstIndex = secondIndex
  · subst secondIndex
    have sameAtom := (witnesses firstIndex).reduction.absoluteClockAtomTimes_injective_of_isCMolecule
      (family.component firstIndex).isCMolecule equal
    cases sameAtom
    rfl
  · exfalso
    apply separated firstIndex secondIndex sameIndex (witnesses firstIndex) (witnesses secondIndex)
      firstAtom secondAtom
    apply NNReal.coe_injective
    simp only [AssociatedTopologicalReduction.absoluteClockAtomTimes,
      AssociatedTopologicalReduction.realClockOrigin,
      (family.component firstIndex).lowestLayer_eq, (family.component secondIndex).lowestLayer_eq] at equal
    linarith

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
