module

public import Boltzmann.Molecule.ActualAncestorProjectedClockBound
public import Boltzmann.Molecule.ActualProjectedClockDomain

/-!
# Original one-layer upside-down clock bounds

Locked arXiv:2408.07818v3, printed92, proof of Proposition9.8 part2.
Connect the proved native ancestor clock formula and literal projected
image bound to the SAME original associated time domain. Only membership
proofs of atom subtypes change; finite Pi reindexing has scalar one.
Original parent inequalities, layer labels, width tau, omitted coordinates
and ancestor-count factorials are preserved. A full witness is retained
in both directions of the projection identity. This is the rooted
upside-down single-layer case, not general forest or layer assembly.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOriginalAncestorClockBounds

open Classical MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

private theorem restriction_mem_ancestorClockDomain_iff
    (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allAncestors : M.ancestorsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer)
    (times : Definition73RealAtomTimes M) :
    (fun atom : M.ancestorsOf root => times atom.1) ∈
        ActualAncestorClockVolume.ancestorClockDomain M root
          (((layer : ℝ) - 1) * (tau.1 : ℝ)) ((layer : ℝ) * (tau.1 : ℝ)) ↔
      times ∈ definition73RealAssociatedTimeDomain layers tau := by
  have allMember (atom : M.Atom) : atom ∈ M.ancestorsOf root := by
    rw [allAncestors]
    exact Finset.mem_univ atom
  constructor
  · rintro ⟨bounds, ordered⟩
    refine ⟨?_, ?_⟩
    · intro atom
      simpa only [singleLayer atom] using bounds ⟨atom, allMember atom⟩
    · intro parent child related
      exact ordered ⟨parent, allMember parent⟩ ⟨child, allMember child⟩ related
  · rintro ⟨bounds, ordered⟩
    refine ⟨?_, ?_⟩
    · intro atom
      simpa only [singleLayer atom.1] using bounds atom.1
    · intro parent child related
      exact ordered parent.1 child.1 related

/-- Original strict one-layer time volume for an upside-down rooted
incidence, with the exact product of original ancestor counts. -/
theorem volume_realAssociatedTimeDomain_eq_ancestor_count_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allAncestors : M.ancestorsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer) :
    definition73RealAtomTimeLebesgueVolume M
        (definition73RealAssociatedTimeDomain layers tau) =
      ENNReal.ofReal ((tau.1 : ℝ) ^ Fintype.card M.Atom /
        ∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) := by
  have allMember (atom : M.Atom) : atom ∈ M.ancestorsOf root := by
    rw [allAncestors]
    exact Finset.mem_univ atom
  let atomEquiv : ↥(M.ancestorsOf root) ≃ M.Atom := Equiv.subtypeUnivEquiv allMember
  let chart : (↥(M.ancestorsOf root) → ℝ) ≃ᵐ Definition73RealAtomTimes M :=
    MeasurableEquiv.piCongrLeft (fun _ : M.Atom => ℝ) atomEquiv
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : M.Atom => ℝ) atomEquiv
  let lower : ℝ := ((layer : ℝ) - 1) * (tau.1 : ℝ)
  let upper : ℝ := (layer : ℝ) * (tau.1 : ℝ)
  have width : upper - lower = (tau.1 : ℝ) := by dsimp only [upper, lower]; ring
  have ordered : lower ≤ upper := by
    apply sub_nonneg.mp
    rw [width]
    exact NNReal.coe_nonneg tau.1
  have preimage : chart ⁻¹' definition73RealAssociatedTimeDomain layers tau =
      ActualAncestorClockVolume.ancestorClockDomain M root lower upper := by
    ext times
    have h := restriction_mem_ancestorClockDomain_iff
      M layers tau root allAncestors layer singleLayer (chart times)
    have read : (fun atom : M.ancestorsOf root => chart times atom.1) = times := by
      funext atom
      rfl
    rw [read] at h
    exact h.symm
  calc
    definition73RealAtomTimeLebesgueVolume M
        (definition73RealAssociatedTimeDomain layers tau) =
        volume (ActualAncestorClockVolume.ancestorClockDomain M root lower upper) := by
      change volume (definition73RealAssociatedTimeDomain layers tau) = _
      rw [← preimage]
      exact (preserving.measure_preimage
        (isOpen_definition73RealAssociatedTimeDomain layers tau).measurableSet.nullMeasurableSet).symm
    _ = _ := by
      rw [ActualAncestorClockVolume.volume_ancestorClockDomain_eq_ancestor_count_quotient
        M acyclic oneChild root lower upper ordered]
      simp only [width, allAncestors, Finset.card_univ]

/-- Literal original projected-domain estimate for an upside-down rooted
one-layer incidence, including the empty retained-coordinate carrier. -/
theorem volume_projectedDomain_le_ancestor_factorial_quotient
    (M : RawIncidence) (acyclic : M.ParentAcyclic)
    (oneChild : ∀ {parent first second : M.Atom},
      M.Parent parent first → M.Parent parent second → first = second)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (root : M.Atom) (allAncestors : M.ancestorsOf root = Finset.univ)
    (layer : ℕ) (singleLayer : ∀ atom : M.Atom, (layers.atomLayer atom).1 = layer)
    (omitted : Finset M.Atom) :
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) ≤
      ENNReal.ofReal ((tau.1 : ℝ) ^ (Fintype.card M.Atom - omitted.card) /
        (∏ atom : M.Atom, ((M.ancestorsOf atom).card : ℝ)) *
        ((Fintype.card M.Atom).factorial : ℝ) /
        ((Fintype.card M.Atom - omitted.card).factorial : ℝ)) := by
  have allMember (atom : M.Atom) : atom ∈ M.ancestorsOf root := by
    rw [allAncestors]
    exact Finset.mem_univ atom
  have sameMembership (atom : M.Atom) :
      atom ∈ M.ancestorsOf root \ omitted ↔
        atom ∈ (Finset.univ : Finset M.Atom) \ omitted := by rw [allAncestors]
  let atomEquiv : ↥(M.ancestorsOf root \ omitted) ≃
      ↥((Finset.univ : Finset M.Atom) \ omitted) := Equiv.subtypeEquivRight sameMembership
  let chart : (↥(M.ancestorsOf root \ omitted) → ℝ) ≃ᵐ
      (↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ) :=
    MeasurableEquiv.piCongrLeft
      (fun _ : ↥((Finset.univ : Finset M.Atom) \ omitted) => ℝ) atomEquiv
  have preserving : MeasurePreserving chart volume volume :=
    volume_measurePreserving_piCongrLeft
      (fun _ : ↥((Finset.univ : Finset M.Atom) \ omitted) => ℝ) atomEquiv
  let lower : ℝ := ((layer : ℝ) - 1) * (tau.1 : ℝ)
  let upper : ℝ := (layer : ℝ) * (tau.1 : ℝ)
  have width : upper - lower = (tau.1 : ℝ) := by dsimp only [upper, lower]; ring
  have ordered : lower ≤ upper := by
    apply sub_nonneg.mp
    rw [width]
    exact NNReal.coe_nonneg tau.1
  have preimage : chart ⁻¹' ActualProjectedClockDomain.projectedDomain layers tau omitted =
      ActualAncestorProjectedClockBound.projectedAncestorClockDomain
        M root omitted lower upper := by
    ext retained
    constructor
    · rintro ⟨times, member, equal⟩
      refine ⟨(fun atom => times atom.1),
        (restriction_mem_ancestorClockDomain_iff
          M layers tau root allAncestors layer singleLayer times).mpr member, ?_⟩
      funext atom
      have read := congrFun equal (atomEquiv atom)
      change times atom.1 = retained atom at read
      exact read
    · rintro ⟨native, member, equal⟩
      let times : Definition73RealAtomTimes M := fun atom => native ⟨atom, allMember atom⟩
      have restriction : (fun atom : M.ancestorsOf root => times atom.1) = native := by
        funext atom
        rfl
      refine ⟨times, ?_, ?_⟩
      · apply (restriction_mem_ancestorClockDomain_iff
          M layers tau root allAncestors layer singleLayer times).mp
        rw [restriction]
        exact member
      · funext atom
        have read := congrFun equal (atomEquiv.symm atom)
        change times atom.1 = chart retained atom
        exact read
  calc
    volume (ActualProjectedClockDomain.projectedDomain layers tau omitted) =
        volume (ActualAncestorProjectedClockBound.projectedAncestorClockDomain
          M root omitted lower upper) := by
      rw [← preimage]
      exact (preserving.measure_preimage
        (ActualProjectedClockDomain.measurableSet_projectedDomain
          layers tau omitted).nullMeasurableSet).symm
    _ ≤ ENNReal.ofReal ((upper - lower) ^ ((M.ancestorsOf root).card -
            (M.ancestorsOf root ∩ omitted).card) /
          (∏ atom ∈ M.ancestorsOf root, ((M.ancestorsOf atom).card : ℝ)) *
          ((M.ancestorsOf root).card.factorial : ℝ) /
          (((M.ancestorsOf root).card - (M.ancestorsOf root ∩ omitted).card).factorial : ℝ)) :=
      ActualAncestorProjectedClockBound.volume_projectedAncestorClockDomain_le_ancestor_factorial_quotient
        M acyclic oneChild root omitted lower upper ordered
    _ = _ := by simp only [width, allAncestors, Finset.card_univ, Finset.univ_inter]

end

end Boltzmann.Molecule.ActualOriginalAncestorClockBounds
