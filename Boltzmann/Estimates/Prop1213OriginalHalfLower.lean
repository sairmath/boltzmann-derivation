module

public import Boltzmann.Estimates.Prop1213OriginalHalfUpper

/-!
# Execute the original lower stopping rules after the half-rho selection

Use the literal surviving atoms in [z,zU). On admissible actual fibers
this is exactly the printed [z,z0] region, proved below. The first-layer
stop is layerOne=1, not layerBelow=the lowest physical layer. Otherwise
perform the original smallness test at (1,0), whose thin count is one,
and maximize the remaining finite threshold candidates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Literal surviving atoms at or above z and strictly below zU. -/
noncomputable def q1213HalfLowerRegion {M : LabeledMolecule} (R : M.data.layers.Refinement)
    (z upper : ThinLayer M.data.layers.bounds) : Finset M.data.incidence.Atom :=
  (R.atomsThinIio upper).filter fun atom => z.Le (R.thinLayer atom)

/-- The original connected-to-cycle or other-boundary-line exceptions. -/
noncomputable def q1213HalfConnectedLines {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (z : ThinLayer M.data.layers.bounds) : Finset M.data.incidence.Line := by
  classical
  exact upper.lineSet.filter fun p =>
    M.data.incidence.LineConnectedToCycleWithin M.wellFormed.bondOrientation
        (q1213HalfLowerRegion R z upper.zetaU) p ∨
      ∃ q ∈ q1213BoundaryLines M upper.boundary, q ≠ p ∧
        M.data.incidence.LinesConnectedVia (q1213HalfLowerRegion R z upper.zetaU) p q

/-- The vStar reader counts this actual exception set. -/
noncomputable def q1213HalfVStar {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (z : ThinLayer M.data.layers.bounds) : ℕ := (q1213HalfConnectedLines upper z).card

/-- The direct interval reader equals the original closed [z,z0] reader
where the lower stopping process runs; no lower thin fiber is removed. -/
theorem q1213_half_lower_region_original {M : LabeledMolecule} (R : M.data.layers.Refinement)
    {gamma : ℕ} {below : AtomLayer M.data.layers.bounds} {upper : ThinLayer M.data.layers.bounds}
    (adjacent : below.val + 1 = upper.layer.val) (cap : ∀ atom, R.index atom ≤ gamma + 1)
    (z : ThinLayer M.data.layers.bounds) :
    q1213HalfLowerRegion R z upper = R.atomsThinIcc z (layerSelectionZetaZero gamma below upper) := by
  ext atom
  rw [q1213HalfLowerRegion, Finset.mem_filter, R.mem_atomsThinIio, R.mem_atomsThinIcc]
  constructor
  · rintro ⟨⟨alive, high⟩, low⟩
    exact ⟨alive, low, layerSelection_le_zetaZero_of_lt adjacent
      (Nat.lt_succ_of_le (cap atom)) high⟩
  · rintro ⟨alive, low, high⟩
    exact ⟨⟨alive, ThinLayer.lt_of_le_of_lt high (layerSelectionZetaZero_lt gamma adjacent)⟩, low⟩

/-- Exact equality to the original vStar, with the same selected lines
and original boundary lines, whenever that physical predecessor exists. -/
theorem q1213_half_vStar_original {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K)
    (below : AtomLayer M.data.layers.bounds) (boundary : upper.boundary = some below)
    (cap : ∀ atom, R.index atom ≤ gamma + 1) (z : ThinLayer M.data.layers.bounds) :
    q1213HalfVStar upper z = definition1212VStar R M.wellFormed.bondOrientation
      upper.lineSet (M.data.layers.linesCrossingAt below) z
      (layerSelectionZetaZero gamma below upper.zetaU) := by
  have adjacent : below.val + 1 = upper.zetaU.layer.val := by
    have relation := upper.adjacent
    rw [boundary] at relation
    exact relation
  unfold q1213HalfVStar q1213HalfConnectedLines definition1212VStar
  rw [q1213_half_lower_region_original R adjacent cap z, boundary]
  rfl

/-- The original two stopping tests and maximal lower-threshold rule.
All fields describe the selected actual thin layer; no final count or
gain is included. -/
structure q1213OriginalHalfLower {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (upper : q1213OriginalHalfUpper M R gamma K) where
  zetaD : Option (ThinLayer M.data.layers.bounds)
  stopping : zetaD = none ↔ upper.layerOne.val = 1 ∨
    (q1213HalfVStar upper (layerSelectionLowestThin M.data.layers.bounds) : ℝ) ≤
      K.cFive⁻¹ * (upper.rhoSecond : ℝ)
  index_lt : ∀ z, zetaD = some z → z.index < gamma + 2
  below : ∀ z, zetaD = some z → z.Lt upper.zetaU
  v_ge : ∀ z, zetaD = some z →
    K.cFive⁻¹ ^ layerSelectionThinCount M.data.layers.bounds gamma z * (upper.rhoSecond : ℝ) ≤
      (q1213HalfVStar upper z : ℝ)
  v_lt : ∀ z, zetaD = some z → ∀ xi, xi.index < gamma + 2 → z.Lt xi → xi.Lt upper.zetaU →
    (q1213HalfVStar upper xi : ℝ) <
      K.cFive⁻¹ ^ layerSelectionThinCount M.data.layers.bounds gamma xi * (upper.rhoSecond : ℝ)

/-- Execute the genuine first-layer and smallness stopping rules, then
the finite maximum. The original upper choice is unchanged. -/
theorem q1213_original_half_lower_exists {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} (lower : M.data.layers.bounds.ellLo = 1)
    (upper : q1213OriginalHalfUpper M R gamma K) : Nonempty (q1213OriginalHalfLower upper) := by
  classical
  by_cases stop : upper.layerOne.val = 1 ∨
      (q1213HalfVStar upper (layerSelectionLowestThin M.data.layers.bounds) : ℝ) ≤
        K.cFive⁻¹ * (upper.rhoSecond : ℝ)
  · exact ⟨{
      zetaD := none
      stopping := ⟨fun _ => stop, fun _ => rfl⟩
      index_lt := fun _ impossible => by cases impossible
      below := fun _ impossible => by cases impossible
      v_ge := fun _ impossible => by cases impossible
      v_lt := fun _ impossible => by cases impossible }⟩
  · have first := (not_or.mp stop).1
    have small := lt_of_not_ge (not_or.mp stop).2
    let candidates := (layerSelectionAdmissibleThin M.data.layers.bounds gamma).filter
      (fun z => z.Lt upper.zetaU ∧
        K.cFive⁻¹ ^ layerSelectionThinCount M.data.layers.bounds gamma z * (upper.rhoSecond : ℝ) ≤
          (q1213HalfVStar upper z : ℝ))
    have lowBelow : (layerSelectionLowestThin M.data.layers.bounds).Lt upper.zetaU := by
      apply Or.inl
      have low := AtomLayer.lower_le upper.layerOne
      change M.data.layers.bounds.ellLo < upper.layerOne.val
      omega
    have lowMember : layerSelectionLowestThin M.data.layers.bounds ∈ candidates := by
      apply Finset.mem_filter.mpr
      refine ⟨(layerSelection_mem_admissibleThin _ gamma _).mpr (Nat.zero_lt_succ _), lowBelow, ?_⟩
      rw [layerSelectionThinCount_lowestThin, pow_one]
      exact small.le
    obtain ⟨z, member, maximal⟩ := Finset.exists_max_image candidates
      (layerSelectionThinCount M.data.layers.bounds gamma) ⟨_, lowMember⟩
    obtain ⟨admissible, below, threshold⟩ := Finset.mem_filter.mp member
    have later : ∀ xi : ThinLayer M.data.layers.bounds,
        xi.index < gamma + 2 → z.Lt xi → xi.Lt upper.zetaU →
        (q1213HalfVStar upper xi : ℝ) <
          K.cFive⁻¹ ^ layerSelectionThinCount M.data.layers.bounds gamma xi * (upper.rhoSecond : ℝ) := by
      intro xi index larger bounded
      by_contra failure
      have next : xi ∈ candidates := Finset.mem_filter.mpr
        ⟨(layerSelection_mem_admissibleThin _ gamma xi).mpr index, bounded, le_of_not_gt failure⟩
      exact (not_le_of_gt (layerSelectionThinCount_lt _ gamma larger index)) (maximal xi next)
    refine ⟨{
      zetaD := some z
      stopping := by
        constructor
        · intro impossible
          cases impossible
        · intro impossible
          exact False.elim (stop impossible)
      index_lt := ?_
      below := ?_
      v_ge := ?_
      v_lt := ?_ }⟩
    · intro xi same
      cases Option.some.inj same
      exact (layerSelection_mem_admissibleThin _ gamma z).mp admissible
    · intro xi same
      cases Option.some.inj same
      exact below
    · intro xi same
      cases Option.some.inj same
      exact threshold
    · intro xi same
      cases Option.some.inj same
      exact later

/-- The original density is the actual chosen exception count or |S|
when the lower choice is absent. -/
noncomputable def q1213OriginalHalfLower.rhoThird {M : LabeledMolecule} {R : M.data.layers.Refinement}
    {gamma : ℕ} {K : LayerSelectionConstants} {upper : q1213OriginalHalfUpper M R gamma K}
    (sel : q1213OriginalHalfLower upper) : ℕ :=
  match sel.zetaD with
  | none => upper.rhoSecond
  | some z => q1213HalfVStar upper z

end Boltzmann.HardSphere
