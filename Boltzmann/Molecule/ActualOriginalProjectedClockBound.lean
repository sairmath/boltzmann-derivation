module

public import Boltzmann.Molecule.ActualProjectedClockDomain
public import Boltzmann.Molecule.ActualProjectedClockBound

/-!
# Original rooted one-layer projected clock bound

Locked arXiv:2408.07818v3, printed91--92, equation(9.91). The omitted
coordinates are an arbitrary finite set of the original atoms. Both
projected domains are literal images of the same full clock constraints;
no omitted clock is assigned a fixed value or replaced by a marginal.

When all original atoms descend from the root, the retained descendant
carrier and the original retained carrier differ only by their membership
proofs. Their value-preserving coordinate equivalence preserves Lebesgue
volume with scalar one. The exact image equality is proved before using
the descendant projected-volume estimate. Original layers, tau, omitted
labels and every original descendant count are unchanged.

This is the rooted single-layer case only, including empty retained
carriers. No general forest reduction, source law, assumed volume
transport, or complete Proposition9.8 is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOriginalProjectedClockBound

open Classical MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

/-- The actual original projected-domain bound(9.91), with unchanged
retained atom labels and the literal original layer width tau. -/
theorem volume_projectedDomain_le_descendant_factorial_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allDescendants : M.descendantsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer)
    (omitted : Finset M.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
      ENNReal.ofReal
        ((tau.1 : ℝ) ^ (Fintype.card M.Atom - omitted.card) /
          (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) *
          ((Fintype.card M.Atom).factorial : ℝ) /
          ((Fintype.card M.Atom - omitted.card).factorial : ℝ)) := by
  have sameMembership (atom : M.Atom) :
      atom ∈ M.descendantsOf root \ omitted ↔
        atom ∈ (Finset.univ : Finset M.Atom) \ omitted := by
    rw [allDescendants]
  let atomEquiv : ↥(M.descendantsOf root \ omitted) ≃
      ↥((Finset.univ : Finset M.Atom) \ omitted) :=
    Equiv.subtypeEquivRight sameMembership
  let chart : (↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ) ≃ᵐ
      (↥(M.descendantsOf root \ omitted) → ℝ) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : ↥((Finset.univ : Finset M.Atom) \ omitted) => ℝ) atomEquiv).symm
  have chartApply (times : ↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ)
      (atom : ↥(M.descendantsOf root \ omitted)) :
      chart times atom = times (atomEquiv atom) := rfl
  have measurePreserving : MeasurePreserving chart volume volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : ↥((Finset.univ : Finset M.Atom) \ omitted) => ℝ) atomEquiv).symm
  let lower : ℝ := ((layer : ℝ) - 1) * (tau.1 : ℝ)
  let upper : ℝ := (layer : ℝ) * (tau.1 : ℝ)
  have width : upper - lower = (tau.1 : ℝ) := by
    dsimp only [upper, lower]
    ring
  have ordered : lower ≤ upper := by
    apply sub_nonneg.mp
    rw [width]
    exact NNReal.coe_nonneg tau.1
  have originalDomain : ActualRootClockDomain.rootClockDomain M root lower upper =
      definition73RealAssociatedTimeDomain layers tau :=
    ActualRootClockDomain.rootClockDomain_eq_realAssociatedTimeDomain_of_single_layer
      M layers tau root allDescendants layer singleLayer
  have preimage :
      chart ⁻¹' ActualProjectedRootClockSections.projectedRootDomain M root omitted lower upper =
        ActualProjectedClockDomain.projectedDomain layers tau omitted := by
    ext retained
    constructor
    · rintro ⟨times, member, equal⟩
      refine ⟨times, originalDomain ▸ member, ?_⟩
      funext atom
      have read : times (atomEquiv.symm atom).1 =
          chart retained (atomEquiv.symm atom) :=
        congrFun equal (atomEquiv.symm atom)
      rw [chartApply, atomEquiv.apply_symm_apply] at read
      exact read
    · rintro ⟨times, member, equal⟩
      refine ⟨times, originalDomain.symm ▸ member, ?_⟩
      funext atom
      change times atom.1 = chart retained atom
      rw [chartApply]
      exact congrFun equal (atomEquiv atom)
  calc
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) =
        volume (ActualProjectedRootClockSections.projectedRootDomain M root omitted lower upper) := by
      rw [← preimage]
      exact measurePreserving.measure_preimage
        (ActualProjectedRootClockSections.measurableSet_projectedRootDomain
          M root omitted lower upper).nullMeasurableSet
    _ ≤ ENNReal.ofReal
        ((upper - lower) ^ ((M.descendantsOf root).card -
            (M.descendantsOf root ∩ omitted).card) /
          (∏ atom ∈ M.descendantsOf root, ((M.descendantsOf atom).card : ℝ)) *
          ((M.descendantsOf root).card.factorial : ℝ) /
          (((M.descendantsOf root).card - (M.descendantsOf root ∩ omitted).card).factorial : ℝ)) :=
      ActualProjectedClockBound.volume_projectedRootDomain_le_descendant_factorial_quotient
        M acyclic oneParent root omitted lower upper ordered
    _ = _ := by simp only [width, allDescendants, Finset.card_univ, Finset.univ_inter]

end

end Boltzmann.Molecule.ActualOriginalProjectedClockBound
