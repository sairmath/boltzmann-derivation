module

public import Boltzmann.Molecule.Layering
public import Boltzmann.Molecule.Recollision
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-!
# Section 11.6: exact layer-selection thresholds and atom carriers

Locked source: arXiv:2408.07818v3, printed pages 121--123,
Definition 11.23, Proposition 11.24, equations (11.18)--(11.20).

The paper's implicit constants are made explicit by positive real numbers
`C` and `C'`. A threshold is written `rho ≤ C ^ j * count j`, equivalent to
`C ^ (-j) * rho ≤ count j`. The selected index is the actual greatest physical
layer satisfying this threshold; no arbitrary index with asserted conclusions
is substituted for the selection operation.

The existence hypotheses below expose the numerical inputs used by the paper:
a crossing reaches the threshold, the top crossing does not, and the bottom
connection count reaches its threshold. This file does not derive those inputs
from Proposition 10.4. In particular it does not claim Proposition 10.4 closed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace LayerData

variable {M : RawIncidence}

/-- The exact `s_j = |r(M_j)|` in Definition 11.23, on physical layers. -/
def toyCrossingCount (data : LayerData M) (layer : AtomLayer data.bounds) : ℕ :=
  (data.linesCrossingAt layer).card

/-- The actual atom carrier `M_(ellD:ellU]` in Definition 11.23(4). -/
def toyUpperAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) : Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lower.1 < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ upper.1

/-- The actual carrier `M_[ellD:ellU]`, before any cutting operation. -/
def toySelectedAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) : Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lower.1 ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ upper.1

/-- The actual open middle carrier `M_(ellD:ellU)` in Definition 11.23(3). -/
def toyMiddleAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) : Finset M.Atom :=
  M.atomFinset.filter fun atom =>
    lower.1 < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < upper.1

@[simp] theorem mem_toyUpperAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (atom : M.Atom) :
    atom ∈ data.toyUpperAtoms lower upper ↔
      lower.1 < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ upper.1 := by
  simp [toyUpperAtoms]

@[simp] theorem mem_toySelectedAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (atom : M.Atom) :
    atom ∈ data.toySelectedAtoms lower upper ↔
      lower.1 ≤ (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 ≤ upper.1 := by
  simp [toySelectedAtoms]

@[simp] theorem mem_toyMiddleAtoms (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (atom : M.Atom) :
    atom ∈ data.toyMiddleAtoms lower upper ↔
      lower.1 < (data.atomLayer atom).1 ∧ (data.atomLayer atom).1 < upper.1 := by
  simp [toyMiddleAtoms]

/-- Definition 11.23(4): `M_[ellD:ellU] = MU ∪ MD`, retaining the actual
atom identities and the closed/open endpoints in the paper. -/
theorem toySelectedAtoms_eq_upper_union_lower (data : LayerData M)
    (lower upper : AtomLayer data.bounds) (horder : lower.1 ≤ upper.1) :
    data.toySelectedAtoms lower upper =
      data.toyUpperAtoms lower upper ∪ data.atomsAt lower := by
  ext atom
  simp only [mem_toySelectedAtoms, Finset.mem_union, mem_toyUpperAtoms,
    mem_atomsAt]
  constructor
  · intro h
    rcases lt_or_eq_of_le h.1 with hlt | heq
    · exact Or.inl ⟨hlt, h.2⟩
    · exact Or.inr (Subtype.ext heq.symm)
  · rintro (h | h)
    · exact ⟨le_of_lt h.1, h.2⟩
    · rw [h]
      exact ⟨le_rfl, horder⟩

/-- The two layer-selection atom carriers are disjoint. -/
theorem toyUpperAtoms_disjoint_lower (data : LayerData M)
    (lower upper : AtomLayer data.bounds) :
    Disjoint (data.toyUpperAtoms lower upper) (data.atomsAt lower) := by
  apply Finset.disjoint_left.mpr
  intro atom hupper hlower
  have hlt := (data.mem_toyUpperAtoms lower upper atom).mp hupper
  have heq := (data.mem_atomsAt lower atom).mp hlower
  rw [heq] at hlt
  exact (lt_irrefl lower.1) hlt.1

/-- The direction assertion of Proposition 11.24: no atom of `MD` is a
parent of an atom of `MU`. The sole input is the existing parent/layer
compatibility, with the non-strict same-layer convention preserved. -/
theorem toyLower_not_parent_upper (data : LayerData M)
    (hmonotone : data.ParentLayersMonotone)
    (lower upper : AtomLayer data.bounds) {parent child : M.Atom}
    (hparent : parent ∈ data.atomsAt lower)
    (hchild : child ∈ data.toyUpperAtoms lower upper) :
    ¬ M.Parent parent child := by
  intro hrelation
  have hle := hmonotone hrelation
  have heq := (data.mem_atomsAt lower parent).mp hparent
  have hlt := ((data.mem_toyUpperAtoms lower upper child).mp hchild).1
  rw [heq] at hle
  exact (not_lt_of_ge hle) hlt

/-- The top root crossing count is literally the root-line cardinality. -/
theorem toyCrossingCount_top (data : LayerData M) :
    data.toyCrossingCount data.bounds.top = data.rootLines.card := by
  rw [toyCrossingCount, data.linesCrossingAt_top_eq_rootLines]

end LayerData

namespace ToyLayerSelection

noncomputable section

local instance {bounds : LayerBounds} : LinearOrder (AtomLayer bounds) :=
  inferInstanceAs (LinearOrder {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi})

/-- The threshold candidates in equation (11.20), including the actual
physical layer indices and an explicit allowed subset. -/
def candidates {bounds : LayerBounds} (allowed : Finset (AtomLayer bounds))
    (count : AtomLayer bounds → ℕ) (C rho : ℝ) : Finset (AtomLayer bounds) :=
  allowed.filter fun layer => rho ≤ C ^ layer.1 * count layer

@[simp] theorem mem_candidates {bounds : LayerBounds}
    (allowed : Finset (AtomLayer bounds)) (count : AtomLayer bounds → ℕ)
    (C rho : ℝ) (layer : AtomLayer bounds) :
    layer ∈ candidates allowed count C rho ↔
      layer ∈ allowed ∧ rho ≤ C ^ layer.1 * count layer := by
  classical
  simp [candidates]

/-- Equation (11.20)'s maximum, constructed from the threshold candidate set. -/
def choose {bounds : LayerBounds} (allowed : Finset (AtomLayer bounds))
    (count : AtomLayer bounds → ℕ) (C rho : ℝ)
    (hne : (candidates allowed count C rho).Nonempty) : AtomLayer bounds :=
  (candidates allowed count C rho).max' hne

/-- A selected layer belongs to the allowed physical-layer set. -/
theorem choose_mem_allowed {bounds : LayerBounds}
    (allowed : Finset (AtomLayer bounds)) (count : AtomLayer bounds → ℕ)
    (C rho : ℝ) (hne : (candidates allowed count C rho).Nonempty) :
    choose allowed count C rho hne ∈ allowed :=
  ((mem_candidates allowed count C rho _).mp (Finset.max'_mem _ hne)).1

/-- The selected layer satisfies its precise power threshold. -/
theorem choose_threshold {bounds : LayerBounds}
    (allowed : Finset (AtomLayer bounds)) (count : AtomLayer bounds → ℕ)
    (C rho : ℝ) (hne : (candidates allowed count C rho).Nonempty) :
    rho ≤ C ^ (choose allowed count C rho hne).1 *
      count (choose allowed count C rho hne) :=
  ((mem_candidates allowed count C rho _).mp (Finset.max'_mem _ hne)).2

/-- Every allowed layer strictly above the maximum fails the threshold. -/
theorem above_choose_below_threshold {bounds : LayerBounds}
    (allowed : Finset (AtomLayer bounds)) (count : AtomLayer bounds → ℕ)
    (C rho : ℝ) (hne : (candidates allowed count C rho).Nonempty)
    {layer : AtomLayer bounds} (hallowed : layer ∈ allowed)
    (habove : (choose allowed count C rho hne).1 < layer.1) :
    C ^ layer.1 * count layer < rho := by
  by_contra hnot
  have hmem : layer ∈ candidates allowed count C rho :=
    (mem_candidates allowed count C rho layer).mpr ⟨hallowed, le_of_not_gt hnot⟩
  have hle := Finset.le_max' (candidates allowed count C rho) layer hmem
  exact (not_le_of_gt habove) hle

/-- Quantified gap in (11.18)/(11.19): every later allowed count is smaller
by the explicit factor `C`; no sum identity is used to infer a pointwise bound. -/
theorem above_choose_gap {bounds : LayerBounds}
    (allowed : Finset (AtomLayer bounds)) (count : AtomLayer bounds → ℕ)
    {C rho : ℝ} (hC : 1 ≤ C)
    (hne : (candidates allowed count C rho).Nonempty)
    {layer : AtomLayer bounds} (hallowed : layer ∈ allowed)
    (habove : (choose allowed count C rho hne).1 < layer.1) :
    C * count layer < count (choose allowed count C rho hne) := by
  have hpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hpowpos : 0 < C ^ (choose allowed count C rho hne).1 := pow_pos hpos _
  have hpow : C ^ ((choose allowed count C rho hne).1 + 1) ≤ C ^ layer.1 :=
    pow_le_pow_right₀ hC (Nat.succ_le_of_lt habove)
  have hweight := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (count layer))
  have hlt := above_choose_below_threshold allowed count C rho hne hallowed habove
  have hthreshold := choose_threshold allowed count C rho hne
  have hcomp : C ^ (choose allowed count C rho hne).1 * (C * count layer) <
      C ^ (choose allowed count C rho hne).1 * count (choose allowed count C rho hne) := by
    calc
      _ = C ^ ((choose allowed count C rho hne).1 + 1) * count layer := by
        rw [pow_succ, mul_assoc]
      _ ≤ C ^ layer.1 * count layer := hweight
      _ < rho := hlt
      _ ≤ _ := hthreshold
  exact (mul_lt_mul_iff_right₀ hpowpos).mp hcomp

/-- The selected count is comparable to `rho` with explicit constant
`C ^ ellHi`. This retains the layer-bound dependence of (11.20). -/
theorem rho_le_global_factor_choose {bounds : LayerBounds}
    (allowed : Finset (AtomLayer bounds)) (count : AtomLayer bounds → ℕ)
    {C rho : ℝ} (hC : 1 ≤ C)
    (hne : (candidates allowed count C rho).Nonempty) :
    rho ≤ C ^ bounds.ellHi * count (choose allowed count C rho hne) := by
  exact (choose_threshold allowed count C rho hne).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC (AtomLayer.le_upper _)) (Nat.cast_nonneg _))

/-- If the top layer fails the threshold, the maximum has a genuine physical
successor. This is the existence of `ellU` from `ellU - 1` in (11.20). -/
def upperSuccessor {M : RawIncidence} (data : LayerData M) (C rho : ℝ)
    (hne : (candidates Finset.univ data.toyCrossingCount C rho).Nonempty)
    (htop : C ^ data.bounds.ellHi * data.toyCrossingCount data.bounds.top < rho) :
    AtomLayer data.bounds := by
  let selected := choose Finset.univ data.toyCrossingCount C rho hne
  have hlt : selected.1 < data.bounds.ellHi := by
    have hle := AtomLayer.le_upper selected
    have hthreshold := choose_threshold Finset.univ data.toyCrossingCount C rho hne
    by_contra hnot
    have heq : selected = data.bounds.top := Subtype.ext (by dsimp [LayerBounds.top]; omega)
    change rho ≤ C ^ selected.1 * data.toyCrossingCount selected at hthreshold
    rw [heq] at hthreshold
    exact (not_le_of_gt htop) hthreshold
  exact ⟨selected.1 + 1, Finset.mem_Icc.mpr
    ⟨(AtomLayer.lower_le selected).trans (Nat.le_succ _), Nat.succ_le_of_lt hlt⟩⟩

/-- The upper physical layer has exactly the selected predecessor index. -/
@[simp] theorem upperSuccessor_index {M : RawIncidence} (data : LayerData M)
    (C rho : ℝ)
    (hne : (candidates Finset.univ data.toyCrossingCount C rho).Nonempty)
    (htop : C ^ data.bounds.ellHi * data.toyCrossingCount data.bounds.top < rho) :
    (upperSuccessor data C rho hne htop).1 =
      (choose Finset.univ data.toyCrossingCount C rho hne).1 + 1 := rfl

/-- Physical layers strictly below `ellU`, exactly the domain of the second
maximum in equation (11.20). -/
def belowUpper {bounds : LayerBounds} (upper : AtomLayer bounds) :
    Finset (AtomLayer bounds) :=
  Finset.univ.filter fun layer => layer.1 < upper.1

@[simp] theorem mem_belowUpper {bounds : LayerBounds}
    (upper layer : AtomLayer bounds) :
    layer ∈ belowUpper upper ↔ layer.1 < upper.1 := by
  classical
  simp [belowUpper]

/-- The bottom identity `v*_bottom = rho'` makes the second threshold set
nonempty when `C' ≥ 1`. This does not discharge the upstream bottom identity. -/
theorem lower_candidates_nonempty {bounds : LayerBounds}
    (upper : AtomLayer bounds) (count : AtomLayer bounds → ℕ)
    {C' : ℝ} (hC' : 1 ≤ C') (hupper : bounds.ellLo < upper.1) :
    (candidates (belowUpper upper) count C' (count bounds.bottom)).Nonempty := by
  refine ⟨bounds.bottom, (mem_candidates _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
  · exact (mem_belowUpper upper bounds.bottom).mpr hupper
  · have hpow : 1 ≤ C' ^ bounds.bottom.1 := one_le_pow₀ hC'
    have hmul := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (count bounds.bottom))
    simpa using hmul

/-- The two constants occur in the exact order from printed page 122:
`C * s_ellU < (C')^ellHi * rho''`. The lower selection is performed only
after the upper selection, so its counting function may depend on `ellU`. -/
theorem two_stage_separation {M : RawIncidence} (data : LayerData M)
    {C C' rho : ℝ} (hC : 1 ≤ C) (hC' : 1 ≤ C')
    (hupperNonempty : (candidates Finset.univ data.toyCrossingCount C rho).Nonempty)
    (htop : C ^ data.bounds.ellHi * data.toyCrossingCount data.bounds.top < rho)
    (connectionCount : AtomLayer data.bounds → ℕ)
    (hlowerNonempty : (candidates
      (belowUpper (upperSuccessor data C rho hupperNonempty htop))
      connectionCount C'
      (data.toyCrossingCount (choose Finset.univ data.toyCrossingCount C rho hupperNonempty))).Nonempty) :
    C * data.toyCrossingCount (upperSuccessor data C rho hupperNonempty htop) <
      C' ^ data.bounds.ellHi * connectionCount
        (choose (belowUpper (upperSuccessor data C rho hupperNonempty htop))
          connectionCount C'
          (data.toyCrossingCount (choose Finset.univ data.toyCrossingCount C rho hupperNonempty))
          hlowerNonempty) := by
  have hupper := above_choose_gap Finset.univ data.toyCrossingCount hC
    hupperNonempty (Finset.mem_univ (upperSuccessor data C rho hupperNonempty htop))
    (by rw [upperSuccessor_index]; exact Nat.lt_succ_self _)
  exact hupper.trans_le (rho_le_global_factor_choose
    (belowUpper (upperSuccessor data C rho hupperNonempty htop))
    connectionCount hC' hlowerNonempty)

end
end ToyLayerSelection
end Boltzmann.Molecule
