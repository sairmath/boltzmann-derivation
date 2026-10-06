module

public import Boltzmann.Molecule.Definition73FirstTiePrefix
public import Boltzmann.Molecule.AllLineAtomPrefixHistoryFreeContinuation
public import Boltzmann.Molecule.Definition73AssembledLocalDomain

/-!
# The actual closed history before the first repeated local event time

Locked source: arXiv:2408.07818v3, Definitions 3.5, 3.7--3.8,
3.22 and 7.3, with Remarks 3.24 and 7.4(1), printed pages 27--28,
32--33 and 64--65. The first repeated original atom time has a
strictly positive LOCAL time after the exact inverse clock change.
The whole original domain places that local time strictly inside the
original associated horizon; no nonnegative clamp or new clock is used.

The actual strict-past selection therefore assembles exactly the source
closed trajectory history followed by its terminal free continuation.
This holds with NONINJECTIVE original times, since the history identity
does not require an associated reduction for the entire source.
Retained-only injectivity constructs a complete associated reduction
of this actual history continuation when the usual regularity hypotheses
are supplied. Its horizon remains the FULL ORIGINAL horizon, not the
first-tie terminal. No shortened prescribed reduction, governing oracle,
adaptive stopped-kernel identity or singular time-tie nullity follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Classical Set Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- The first actual repeated time yields a genuine positive local history
terminal and the exact all-line strict-past trajectory. No regularity,
dimension bound or globally injective original clock is needed here. -/
theorem exists_definition73FirstTiePrefixHistory
    {d : ℕ} (data : MoleculeData) (hWF : data.WellFormed)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (notInjective : ¬ Function.Injective state.2) :
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    ∃ first second : data.incidence.Atom, ∃ terminal : ℝ≥0,
      first ≠ second ∧ state.2 first = state.2 second ∧
      0 < terminal ∧ terminal < associatedTransportTime data tau.1 ∧
      (terminal : ℝ) = shifted.2 first ∧ (terminal : ℝ) = shifted.2 second ∧
      let selected : AtomSubmolecule data :=
        Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
      ∃ hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
          data.incidence.IsDescendant descendant ancestor → descendant ∈ selected,
        Set.InjOn state.2 (selected : Set data.incidence.Atom) ∧
        data.allLineAtomPrefixAssembledTrajectory hWF selected hclosed labels shifted =
          historyFreeContinuation (restrictTrajectory
            (hWF.linePathWellFormed.definition73AssembledTrajectory
              labels shifted.1 shifted.2) terminal) := by
  let origin : ℝ := ((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ)
  let shifted := (definition73AllEdgeClockOriginMeasurableEquiv origin).symm state
  obtain ⟨first, second, different, equal, closed, pastInjective, _⟩ :=
    data.exists_definition73FirstTiePrefix hWF tau state hD notInjective
  let selected : AtomSubmolecule data :=
    Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
  have bounds : shifted.2 first ∈ Set.Ioo 0 (associatedTransportTime data tau.1 : ℝ) :=
    (definition73AllEdgeClockOrigin_symm_time_mem_localWindows data tau state hD first).2
  let terminal : ℝ≥0 := ⟨shifted.2 first, bounds.1.le⟩
  have secondTime : (terminal : ℝ) = shifted.2 second := by
    change state.2 first - origin = state.2 second - origin
    rw [equal]
  have membership (atom : data.incidence.Atom) :
      atom ∈ selected ↔ shifted.2 atom < (terminal : ℝ) := by
    change atom ∈ selected ↔ state.2 atom - origin < state.2 first - origin
    simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, sub_lt_sub_iff_right]
  refine ⟨first, second, terminal, different, equal, bounds.1, bounds.2,
    rfl, secondTime, closed, pastInjective, ?_⟩
  exact data.allLineAtomPrefixAssembledTrajectory_eq_historyFreeContinuation hWF
    selected closed labels shifted terminal membership

/-- The actual first-tie closed history continuation has a complete
associated reduction on the ORIGINAL horizon, even though the original
whole source tuple is noninjective. No shortened terminal is substituted. -/
theorem exists_definition73FirstTieHistoryOriginalBoundsAssociatedReduction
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
    let shifted := (definition73AllEdgeClockOriginMeasurableEquiv
      (((data.layers.bounds.ellLo : ℝ) - 1) * (tau.1 : ℝ))).symm state
    ∃ first second : data.incidence.Atom, ∃ terminal : ℝ≥0,
      first ≠ second ∧ state.2 first = state.2 second ∧
      0 < terminal ∧ terminal < associatedTransportTime data tau.1 ∧
      (terminal : ℝ) = shifted.2 first ∧ (terminal : ℝ) = shifted.2 second ∧
      let selected : AtomSubmolecule data :=
        Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
      ∃ hclosed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ selected →
          data.incidence.IsDescendant descendant ancestor → descendant ∈ selected,
        Nonempty (AssociatedTopologicalReduction
          (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected hclosed) epsilon
          (historyFreeContinuation (restrictTrajectory
            (hWF.linePathWellFormed.definition73AssembledTrajectory
              labels shifted.1 shifted.2) terminal)) tau.1) := by
  obtain ⟨first, second, terminal, different, equal, positive, before,
    firstTime, secondTime, closed, pastInjective, history⟩ :=
      data.exists_definition73FirstTiePrefixHistory hWF labels tau state hD notInjective
  let selected : AtomSubmolecule data :=
    Finset.univ.filter (fun atom ↦ state.2 atom < state.2 first)
  refine ⟨first, second, terminal, different, equal, positive, before,
    firstTime, secondTime, closed, ?_⟩
  let reduction := data.allLineAtomPrefixOriginalBoundsAssociatedReduction_of_injOn
    hWF hd hlowest selected closed labels presentations tau hepsilon state
      (fun atom _ ↦ hregular atom) hD pastInjective
  exact ⟨Eq.mp (congrArg (fun trajectory : RawTrajectory d data.incidence.lineCount ↦
    AssociatedTopologicalReduction
      (data.allLineAtomPrefixOriginalBoundsMolecule hWF selected closed) epsilon
      trajectory tau.1) history) reduction⟩

end

end Boltzmann.Molecule.MoleculeData
