module

public import Boltzmann.Molecule.ActualRootClockDomain
public import Boltzmann.Molecule.ActualRootClockVolume

/-!
# Original rooted one-layer clock volume

Locked arXiv:2408.07818v3, printed90--91, equation(9.86). All atoms
are literal descendants of the given root, and all original atom layers
are the same layer. Restricting the full real clock tuple to descendants
is therefore a measurable equivalence of finite coordinate products.
Its scalar-one Lebesgue-volume preservation is proved by reindexing;
it is not an assumed clock-volume or source identity.

The exact original strict domain(7.5) is transported to the descendant
domain, whose volume was calculated by actual root Fubini and induction.
The original interval has width tau, and the denominator retains the
descendant counts of the original RawIncidence atoms. No unused clock
coordinates, binary-child hypothesis, new layer assignment, projected
domain or general forest reduction is introduced.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOriginalRootClockVolume

open Classical MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- Equation(9.86) on the original full real atom-time carrier and the
unchanged strict associated domain in a rooted single-layer molecule. -/
theorem volume_realAssociatedTimeDomain_eq_descendant_count_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer) :
    definition73RealAtomTimeLebesgueVolume M
        (definition73RealAssociatedTimeDomain layers tau) =
      ENNReal.ofReal
        ((tau.1 : ℝ) ^ Fintype.card M.Atom /
          ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) := by
  have allMember (atom : M.Atom) : atom ∈ M.descendantsOf root := by
    rw [allDescendants]
    exact Finset.mem_univ atom
  let atomEquiv : {atom : M.Atom // atom ∈ M.descendantsOf root} ≃ M.Atom :=
    Equiv.subtypeUnivEquiv allMember
  let chart : Definition73RealAtomTimes M ≃ᵐ ((atom : M.descendantsOf root) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : M.Atom => ℝ) atomEquiv).symm
  have measurePreserving : MeasurePreserving chart volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : M.Atom => ℝ) atomEquiv).symm
  let lower : ℝ := ((layer : ℝ) - 1) * (tau.1 : ℝ)
  let upper : ℝ := (layer : ℝ) * (tau.1 : ℝ)
  have width : upper - lower = (tau.1 : ℝ) := by
    dsimp only [upper, lower]
    ring
  have ordered : lower ≤ upper := by
    apply sub_nonneg.mp
    rw [width]
    exact NNReal.coe_nonneg tau.1
  have preimage :
      chart ⁻¹' ActualRootClockFubini.descendantClockDomain M root lower upper =
        definition73RealAssociatedTimeDomain layers tau := by
    calc
      _ = ActualRootClockDomain.rootClockDomain M root lower upper := by
        ext times
        change (fun atom : M.descendantsOf root => times atom.1) ∈
            ActualRootClockFubini.descendantClockDomain M root lower upper ↔
          times ∈ ActualRootClockDomain.rootClockDomain M root lower upper
        exact ActualRootClockFubini.mem_descendantClockDomain_iff M root lower upper times
      _ = _ := ActualRootClockDomain.rootClockDomain_eq_realAssociatedTimeDomain_of_single_layer
        M layers tau root allDescendants layer singleLayer
  calc
    definition73RealAtomTimeLebesgueVolume M
        (definition73RealAssociatedTimeDomain layers tau) =
        volume (ActualRootClockFubini.descendantClockDomain M root lower upper) := by
      change volume (definition73RealAssociatedTimeDomain layers tau) = _
      rw [← preimage]
      exact measurePreserving.measure_preimage
        (ActualRootClockFubini.measurableSet_descendantClockDomain M root lower upper).nullMeasurableSet
    _ = ENNReal.ofReal
        ((upper - lower) ^ (M.descendantsOf root).card /
          ∏ atom ∈ M.descendantsOf root, ((M.descendantsOf atom).card : ℝ)) :=
      ActualRootClockVolume.volume_descendantClockDomain_eq_descendant_count_quotient
        M acyclic oneParent root lower upper ordered
    _ = _ := by simp only [width, allDescendants, Finset.card_univ]

end

end Boltzmann.Molecule.ActualOriginalRootClockVolume
