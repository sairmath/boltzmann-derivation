module

public import Boltzmann.Molecule.AllLineAtomPrefixRestrictedInjectivityReduction

/-!
# An actual original-bounds prefix before the first repeated atom time

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.7--3.8,
3.22 and 7.3(3), with Remarks 3.24 and 7.4, printed pages 27--28,
32--33 and 64--65. The whole original real time domain orders parent
paths strictly but need not separate unrelated atom times.

Starting with an actually NONINJECTIVE original clock, the finite atom
carrier supplies two distinct atoms at its first repeated time. The
selected atoms are literally those strictly before that time. Original
parent-path order derives descendant closure, including reflexivity;
the first-repeated-time property derives injectivity on this selected
set and hence on the actual restricted target clock. None of these
properties is supplied as a target alignment or selection premise.

For complete regular source data with the existing dimension, positive
lowest layer and diameter hypotheses, this literal prefix has a genuine
AssociatedTopologicalReduction of its actual inverse-clock assembly.
The construction keeps the FULL ORIGINAL layer bounds, every original
particle line and initial link, and the ORIGINAL associated horizon.
The first repeated time is not converted into a nonnegative history
terminal here. No shortened Footnote 6 certificate, governing oracle,
source-global time injectivity, tie-nullity or measure identity follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The literal strict past of an actual first repeated atom time is
descendant closed, and its genuine restricted clock is injective. -/
theorem exists_definition73FirstTiePrefix
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (notInjective : ¬ Function.Injective state.2) :
    ∃ first second : data.incidence.Atom,
      first ≠ second ∧ state.2 first = state.2 second ∧
        let selected : AtomSubmolecule data :=
          Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
        (∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
          data.incidence.IsDescendant descendant ancestor → descendant ∈ selected) ∧
        Set.InjOn state.2 (selected : Set data.incidence.Atom) ∧
        Function.Injective
          (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 := by
  obtain ⟨first, second, different, equal, pastInjective⟩ :=
    exists_definition73FirstRepeatedAtomTime state.2 notInjective
  let selected : AtomSubmolecule data :=
    Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
  have membership (atom : data.incidence.Atom) :
      atom ∈ selected ↔ state.2 atom < state.2 first := by
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
  have closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ selected := by
    intro ancestor descendant ancestorMember descendantOf
    rcases (data.incidence.isDescendant_iff_eq_or_precedes descendant ancestor).mp
        descendantOf with rfl | precedes
    · exact ancestorMember
    · exact (membership descendant).mpr
        ((definition73RealAssociatedTimeDomain_time_lt_of_precedes hD precedes).trans
          ((membership ancestor).mp ancestorMember))
  have selectedInjective : Set.InjOn state.2 (selected : Set data.incidence.Atom) := by
    intro lower lowerMember other otherMember sameTime
    exact pastInjective ((membership lower).mp lowerMember)
      ((membership other).mp otherMember) sameTime
  exact ⟨first, second, different, equal, closed, selectedInjective,
    data.allLineAtomPrefixRealAssociatedState_time_injective_of_injOn
      hWF selected state selectedInjective⟩

/-- Even with an actual original time tie, the literal first-tie prefix
has a complete actual reduction on the original layer horizon. The
selected set, its closure and both injectivity properties are derived. -/
theorem exists_definition73FirstTiePrefixOriginalBoundsAssociatedReduction
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (hd : 2 ≤ d) (hlowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (notInjective : ¬ Function.Injective state.2) :
    ∃ first second : data.incidence.Atom,
      first ≠ second ∧ state.2 first = state.2 second ∧
        let selected : AtomSubmolecule data :=
          Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
        ∃ hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
            data.incidence.IsDescendant descendant ancestor → descendant ∈ selected,
          Set.InjOn state.2 (selected : Set data.incidence.Atom) ∧
          Function.Injective
            (data.allLineAtomPrefixRealAssociatedState hWF selected state).2 ∧
          Nonempty (
            let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
              (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
            AssociatedTopologicalReduction
              (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed) epsilon
              (data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels shifted)
              tau.1) := by
  obtain ⟨first, second, different, equal, closed, selectedInjective, targetInjective⟩ :=
    data.exists_definition73FirstTiePrefix hWF tau state hD notInjective
  let selected : AtomSubmolecule data :=
    Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
  refine ⟨first, second, different, equal, closed, selectedInjective, targetInjective, ?_⟩
  exact ⟨data.allLineAtomPrefixOriginalBoundsAssociatedReduction_of_injOn
    hWF hd hlowest selected closed labels presentations tau hepsilon state
      (fun atom _ ↦ hregular atom) hD selectedInjective⟩

end

end Boltzmann.Molecule.MoleculeData
