module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Boltzmann.Molecule.Submolecule
public import Boltzmann.Molecule.Definition73AssembledStrictCollisionOccurrences

/-!
# Exact time criterion for the retained original layer bound

Locked source: Definition 3.17 with COMPLETE Footnote 6, Definition 7.3
and its strict domain (7.5), and Definition 8.1(3), arXiv:2408.07818v3,
printed pages 30, 64--65 and 68.

For the ORIGINAL real atom times in the WHOLE strict domain D, all atoms
strictly retained before query have layer at most ell exactly when there
is no original atom time in the open interval (ell*tau, query). Both
directions use the literal original upper and lower layer windows. No
nonempty carrier, positive ell, layer-count band, lowest-layer normalization
or query positivity is assumed. In particular ell=0, empty retained sets,
and a query exactly on the grid are included without an endpoint change.

For the actual original regular C-only assembly, the existing exact strict
collision-occurrence equivalence turns the SAME condition into absence of
genuine physical collisions in that open interval. Its event time readers
are used in both directions; no collision correspondence is supplied.
The regular-contact equations, physical labels, injective original clocks
and whole D remain explicit. Negative atom clocks are not clamped: they
cannot belong to this interval because its lower endpoint is nonnegative.

This diagnoses the layer bound required by the legacy uncapped relative
certificate. It does not classify outsideAmbient, exclude another decoder,
change that certificate, choose a Footnote interface or validate an oracle.
It also does not identify the incoming terminal continuation with an
arbitrary future extension or assert a physical prescription indicator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere Classical
open scoped NNReal

noncomputable section

private theorem layer_le_iff_not_time_above
    (tau : PositiveLayerWidth) (layer ell : ℕ) (time : ℝ)
    (window : ((layer : ℝ) - 1) * (tau.1 : ℝ) < time ∧
      time < (layer : ℝ) * (tau.1 : ℝ)) :
    layer ≤ ell ↔ ¬ (ell : ℝ) * (tau.1 : ℝ) < time := by
  have widthNonnegative : 0 ≤ (tau.1 : ℝ) := tau.1.2
  constructor
  · intro bound after
    have castBound : (layer : ℝ) ≤ (ell : ℝ) := by exact_mod_cast bound
    have upper := window.2.trans_le (mul_le_mul_of_nonneg_right castBound widthNonnegative)
    exact (lt_asymm upper after)
  · intro notAfter
    by_contra notBound
    have successor : ell + 1 ≤ layer := by omega
    have castSuccessor : (ell : ℝ) + 1 ≤ (layer : ℝ) := by exact_mod_cast successor
    have lower : (ell : ℝ) ≤ (layer : ℝ) - 1 := by linarith
    exact notAfter
      ((mul_le_mul_of_nonneg_right lower widthNonnegative).trans_lt window.1)

/-- The exact original retained-layer bound is equivalent to absence of
an original atom clock in the indicated OPEN interval, including ell=0. -/
theorem definition73RetainedLayerBound_iff_noAtomTime
    (data : MoleculeData) (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes data.incidence)
    (hD : times ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (ell : ℕ) (query : ℝ) :
    (∀ atom : RetainedSubmoleculeAtom data
      (Finset.univ.filter (fun atom => times atom < query)),
        (data.layers.atomLayer atom.1).1 ≤ ell) ↔
      ¬ ∃ atom : data.incidence.Atom,
        (ell : ℝ) * (tau.1 : ℝ) < times atom ∧ times atom < query := by
  constructor
  · intro bound
    rintro ⟨atom, after, before⟩
    have retained : atom ∈ Finset.univ.filter (fun atom => times atom < query) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ atom, before⟩
    exact ((layer_le_iff_not_time_above tau (data.layers.atomLayer atom).1 ell
      (times atom) (hD.1 atom)).mp (bound ⟨atom, retained⟩)) after
  · intro noTime atom
    apply (layer_le_iff_not_time_above tau (data.layers.atomLayer atom.1).1 ell
      (times atom.1) (hD.1 atom.1)).mpr
    intro after
    exact noTime ⟨atom.1, after, (Finset.mem_filter.mp atom.2).2⟩

namespace MoleculeData.WellFormed

/-- On the genuine original C-only assembly, the SAME retained-layer
criterion is absence of an actual collision in (ell*tau, query). The
existing strict event equivalence supplies both directions with exact times. -/
theorem definition73RetainedLayerBound_iff_noCollision
    {data : MoleculeData} {d : ℕ}
    (hWF : data.WellFormed) (hC : data.IsCMolecule)
    (labels : NormalizedLineLabeling data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (hregular : ∀ atom,
      state ∈ (presentations atom).definition73RegularContactStateSet epsilon)
    (hD : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (hinjective : Function.Injective state.2) (ell : ℕ) (query : ℝ≥0) :
    (∀ atom : RetainedSubmoleculeAtom data
      (Finset.univ.filter (fun atom => state.2 atom < (query : ℝ))),
        (data.layers.atomLayer atom.1).1 ≤ ell) ↔
      ¬ ∃ time : ℝ≥0, (ell : ℝ≥0) * tau.1 < time ∧ time < query ∧
        CollisionAt epsilon
          (hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2)
          time := by
  rw [definition73RetainedLayerBound_iff_noAtomTime data tau state.2 hD ell (query : ℝ)]
  apply not_congr
  let gamma := hWF.linePathWellFormed.definition73AssembledTrajectory labels state.1 state.2
  let equivalence := hWF.linePathWellFormed.definition73AssembledStrictCollisionOccurrenceEquiv
    labels presentations hepsilon state hregular hD.2 hinjective query
  constructor
  · rintro ⟨atom, after, before⟩
    have nonnegative : 0 ≤ state.2 atom :=
      (mul_nonneg (Nat.cast_nonneg ell) tau.1.2).trans after.le
    let retained : {atom : data.incidence.CollisionAtom //
        0 ≤ state.2 atom.1 ∧ state.2 atom.1 < (query : ℝ)} :=
      ⟨⟨atom, hC atom⟩, nonnegative, before⟩
    let event := equivalence.symm retained
    have clock : (event.1.time : ℝ) = state.2 atom := by
      exact congrArg (fun time : ℝ≥0 => (time : ℝ))
        (hWF.linePathWellFormed.definition73AssembledStrictCollisionOccurrenceEquiv_symm_time
          labels presentations hepsilon state hregular hD.2 hinjective query retained)
    have eventAfter : (ell : ℝ) * (tau.1 : ℝ) < (event.1.time : ℝ) := by
      rw [clock]
      exact after
    refine ⟨event.1.time, ?_, event.2, event.1.collisionAt⟩
    exact_mod_cast eventAfter
  · rintro ⟨time, after, before, collision⟩
    let event : {event : CollisionOccurrenceOn epsilon gamma query // event.time < query} :=
      ⟨⟨time, ⟨zero_le, before.le⟩, collision⟩, before⟩
    let atom := equivalence event
    have clock : state.2 atom.1.1 = (time : ℝ) :=
      hWF.linePathWellFormed.definition73AssembledStrictCollisionOccurrenceEquiv_time
        labels presentations hepsilon state hregular hD.2 hinjective query event
    refine ⟨atom.1.1, ?_, atom.2.2⟩
    rw [clock]
    exact_mod_cast after

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
