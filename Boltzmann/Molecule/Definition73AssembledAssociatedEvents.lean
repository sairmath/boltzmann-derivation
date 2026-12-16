module

public import Boltzmann.Molecule.Definition73AssembledLocalDomain
public import Boltzmann.Molecule.Definition73AssembledCollisionOccurrences

/-!
# Actual associated atom events of the inverse-clock assembled trajectory

Locked source: arXiv:2408.07818v3, Definition 3.8(1)--(2), Definition 3.22,
Remark 3.24 and Definition 7.3, printed pages 28, 32--33 and 64--67.
The original complete regular C-state in the whole real domain D supplies
an actual atom/event correspondence after the simultaneous inverse clock
change. Each original atom is inside the actual local horizon by the
proved domain bounds, so the existing occurrence-to-atom equivalence can
be inverted without an additional window-membership assumption.

The collision-atom subtype contains every original atom because the
molecule is C-only; the original overlap-atom subtype is empty. Neither
an event correspondence nor a cardinality equality is supplied. The
event time is literally the original time minus the clock origin, viewed
as a nonnegative real using the derived strict lower bound, not a clamp.
The exact original local layer-window membership is also proved.

Time injectivity remains explicit and is not inferred from D. Empty atom
carriers and all original line labels are retained. This does not produce
a maximal-piece equivalence, a full associated topological reduction,
a prescribed governing rule, a physical indicator, the printed minus
input-weight bridge, or Proposition 7.5. No positivity of the lowest layer
or dimension bound is needed for this event-carrier construction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LinePathWellFormed

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

variable {data : MoleculeData} {d : ℕ}
variable (hpath : data.incidence.LinePathWellFormed)
variable (labels : NormalizedLineLabeling data.incidence)
variable (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
variable (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
variable (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
variable (hC : data.incidence.IsCMolecule)
variable (hregular : ∀ atom,
  state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
variable (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
variable (hinjective : Function.Injective state.2)

/-- The actual original atom/event correspondence for the inverse-clock
assembled trajectory, with no supplied event or carrier equivalence. -/
def definition73AssembledAssociatedAtomEvents :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    AssociatedAtomEventCorrespondence data epsilon
      (hpath.definition73AssembledTrajectory labels shifted.1 shifted.2) tau.1 := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  have hwindow (atom : data.incidence.Atom) :
      0 ≤ shifted.2 atom ∧ shifted.2 atom ≤ (associatedTransportTime data tau.1 : ℝ) := by
    have hbounds := definition73AllEdgeClockOrigin_symm_time_mem_localWindows
      data tau state hD atom
    exact ⟨hbounds.2.1.le, hbounds.2.2.le⟩
  have hshifted_regular : ∀ atom,
      shifted ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
    intro atom
    apply ((presentations atom).definition73RegularContactStateSet_clockOrigin_iff
      epsilon origin shifted).mp
    simpa only [shifted, MeasurableEquiv.apply_symm_apply] using hregular atom
  have hshifted_order : ∀ parent child, data.incidence.Parent parent child →
      shifted.2 child < shifted.2 parent := by
    intro parent child hparent
    change state.2 child - origin < state.2 parent - origin
    exact sub_lt_sub_right (hD.2 parent child hparent) origin
  have hshifted_injective : Function.Injective shifted.2 := by
    intro first second equal
    apply hinjective
    change state.2 first - origin = state.2 second - origin at equal
    linarith
  let atomChart : data.incidence.CollisionAtom ≃
      {atom : data.incidence.Atom //
        0 ≤ shifted.2 atom ∧ shifted.2 atom ≤ (associatedTransportTime data tau.1 : ℝ)} :=
    { toFun := fun atom ↦ ⟨atom.1, hwindow atom.1⟩
      invFun := fun atom ↦ ⟨atom.1, hC atom.1⟩
      left_inv := fun atom ↦ Subtype.ext rfl
      right_inv := fun atom ↦ Subtype.ext rfl }
  let occurrenceChart := hpath.definition73AssembledCollisionOccurrenceEquiv
    labels presentations hepsilon shifted hC hshifted_regular hshifted_order
    hshifted_injective (associatedTransportTime data tau.1)
  have noOverlap (atom : data.incidence.OverlapAtom) : False := by
    have hkind := atom.2
    rw [hC atom.1] at hkind
    cases hkind
  exact
    { eventTime := fun atom ↦ ⟨shifted.2 atom, (hwindow atom).1⟩
      collisionEquiv := atomChart.trans occurrenceChart.symm
      overlapEmbedding :=
        { toFun := fun atom ↦ False.elim (noOverlap atom)
          inj' := by intro atom; exact False.elim (noOverlap atom) }
      collision_time := fun atom ↦
        (hpath.definition73AssembledCollisionOccurrenceEquiv_symm_time
          labels presentations hepsilon shifted hC hshifted_regular hshifted_order
          hshifted_injective (associatedTransportTime data tau.1) (atomChart atom)).symm
      overlap_time := fun atom ↦ False.elim (noOverlap atom) }

/-- The constructed nonnegative event time has exactly the original
real time minus the local clock origin. No truncation occurs. -/
theorem definition73AssembledAssociatedAtomEvents_eventTime
    (atom : data.incidence.Atom) :
    ((hpath.definition73AssembledAssociatedAtomEvents labels presentations tau hepsilon
      state hC hregular hD hinjective).eventTime atom : ℝ) =
      state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) := rfl

/-- Every actual event belongs to its original associated local layer
window; this is the literal nonnegative closed-window predicate. -/
theorem definition73AssembledAssociatedAtomEvents_layer_time
    (atom : data.incidence.Atom) :
    (hpath.definition73AssembledAssociatedAtomEvents labels presentations tau hepsilon
      state hC hregular hD hinjective).eventTime atom ∈
      associatedLayerTimeWindow data tau.1 (data.layers.atomLayer atom) := by
  have hbounds := (definition73AllEdgeClockOrigin_symm_time_mem_localWindows
    data tau state hD atom).1
  change state.2 atom - ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ) ∈
    Set.Ioo _ _ at hbounds
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · apply NNReal.coe_le_coe.mp
    rw [definition73AssembledAssociatedAtomEvents_eventTime]
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hbounds.1.le
  · apply NNReal.coe_le_coe.mp
    rw [definition73AssembledAssociatedAtomEvents_eventTime]
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hbounds.2.le

end

end Boltzmann.Molecule.RawIncidence.LinePathWellFormed
