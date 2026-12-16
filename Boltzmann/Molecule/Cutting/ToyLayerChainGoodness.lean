module

public import Boltzmann.Molecule.Cutting.ToyLayerChainTimes
public import Boltzmann.Molecule.Cutting.ToyLayerChainFixture
public import Boltzmann.Molecule.Cutting.ToyGoodnessSeparation

/-!
# Nonempty reader goodness on the original chain and strict source times

The reader uses exactly `chainTimes`, already proved to satisfy the strict
layer windows and oriented parent inequalities of (7.5). Each original
edge receives a distinct velocity on coordinate zero, spaced by the same
positive atom-time gap. The support is the singleton of this explicit
all-edge reader. The existing separation criterion proves all-33 goodness
whenever `epsilon ^ upsilon` is at most that exact gap.

This is a statement about the existing reader carrier and its nonempty
support. It does not assert collision compatibility, a physical trajectory,
nonempty actual kernel support, or provenance from a splitting subcase of
the source Q. It does not change the original incidence or selected counts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyLayerChainFixture

open scoped NNReal

noncomputable section

/-- The original edge index is placed on the first existing Euclidean
coordinate, with the positive spacing of the actual chain atom times. -/
def chainGoodnessVelocity (n : ℕ) (tau : PositiveLayerWidth) (d : ℕ)
    (hd : 1 ≤ d) (edge : (raw n).Edge) : Boltzmann.Velocity d :=
  EuclideanSpace.single (⟨0, hd⟩ : Fin d)
    ((tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) * (edge.val.val : ℝ))

/-- Distinct actual edges have velocities separated by the same positive
spacing as the original chain time tuple. -/
theorem chainGoodnessVelocity_separated (n : ℕ) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) {first second : (raw n).Edge} (hne : first ≠ second) :
    (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) ≤
      dist (chainGoodnessVelocity n tau d hd first) (chainGoodnessVelocity n tau d hd second) := by
  have htau : (0 : ℝ) < tau.1 := tau.2
  have hstep : (0 : ℝ) < (tau.1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
  have hindex : first.val.val ≠ second.val.val := by
    intro heq
    exact hne (Identity.equivFin.injective (Fin.ext heq))
  have hgap : (1 : ℝ) ≤ |(first.val.val : ℝ) - (second.val.val : ℝ)| := by
    rcases lt_or_gt_of_ne hindex with hlt | hgt
    · have hle : first.val.val + 1 ≤ second.val.val := hlt
      have hle' : (first.val.val : ℝ) + 1 ≤ (second.val.val : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : second.val.val + 1 ≤ first.val.val := hgt
      have hle' : (second.val.val : ℝ) + 1 ≤ (first.val.val : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]
      linarith
  simp only [chainGoodnessVelocity, PiLp.dist_single_same, Real.dist_eq]
  rw [← mul_sub, abs_mul, abs_of_pos hstep]
  simpa using mul_le_mul_of_nonneg_left hgap (le_of_lt hstep)

/-- An explicit original all-edge reader. Its time coordinates are the
existing inclusion of the strict, nonnegative `chainTimes` tuple. -/
def chainGoodnessReader (n : ℕ) (tau : PositiveLayerWidth) (d : ℕ) (hd : 1 ≤ d) :
    Definition73AllEdgeRealAssociatedVariables d (raw n) :=
  ⟨fun edge => ⟨0, chainGoodnessVelocity n tau d hd edge⟩,
    definition73AtomTimeCoe (raw n) (chainTimes n tau)⟩

/-- The reader retains the original concrete time tuple atom by atom. -/
theorem chainGoodnessReader_times (n : ℕ) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) :
    (chainGoodnessReader n tau d hd).2 =
      definition73AtomTimeCoe (raw n) (chainTimes n tau) := rfl

/-- A nonempty singleton of literal original edge phases and atom times.
This set is not asserted to be an actual source integration support. -/
def chainGoodnessSupport (n : ℕ) (tau : PositiveLayerWidth) (d : ℕ) (hd : 1 ≤ d) :
    Set (Definition73AllEdgeRealAssociatedVariables d (raw n)) :=
  {chainGoodnessReader n tau d hd}

/-- The exhibited reader is an element of the support, so none of the
subsequent goodness inequalities use empty-support quantification. -/
theorem chainGoodnessSupport_nonempty (n : ℕ) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) : (chainGoodnessSupport n tau d hd).Nonempty :=
  Set.singleton_nonempty _

/-- Every supported reader has exactly the already certified strict source
time tuple, using the existing real/nonnegative representation map. -/
theorem chainGoodnessSupport_time_domain (n : ℕ) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d)
    (z : Definition73AllEdgeRealAssociatedVariables d (raw n))
    (hz : z ∈ chainGoodnessSupport n tau d hd) :
    definition73AtomTimeToNNReal (raw n) z.2 ∈
      definition73AssociatedTimeDomain (layers n) tau := by
  have hz' : z = chainGoodnessReader n tau d hd := Set.mem_singleton_iff.mp hz
  subst z
  rw [chainGoodnessReader_times, definition73AtomTimeToNNReal_coe]
  exact chainTimes_mem_domain n tau

/-- At the exact bound `epsilon ^ upsilon <= tau / (2 * (n + 1))`, the
explicit nonempty singleton support satisfies the complete existing
all-33-good predicate. Fixed ends, same-atom end pairs and support-wide
quantifier order are inherited from the proved geometric criterion. -/
theorem chainGoodnessSupport_good (n : ℕ) (hn : 0 < n) (tau : PositiveLayerWidth)
    (d : ℕ) (hd : 1 ≤ d) (epsilon : ℝ)
    (hsmall : initialLinkFarFactor d epsilon ≤ (tau.1 : ℝ) / (2 * ((n : ℝ) + 1))) :
    (chainGoodnessSupport n tau d hd).Nonempty ∧
      (raw n).ToyAllThirtyThreeGood (layers n) d epsilon (chainGoodnessSupport n tau d hd) := by
  apply (raw n).toy_allThirtyThreeGood_of_separation
    (linePathWellFormed n hn) (cmolecule n) (parentAcyclic n) (twoTop n) (twoBottom n)
    (layers n) d epsilon (chainGoodnessSupport n tau d hd)
    (chainGoodnessSupport_nonempty n tau d hd)
  · intro first second hne z hz
    have hz' : z = chainGoodnessReader n tau d hd := Set.mem_singleton_iff.mp hz
    subst z
    exact hsmall.trans (chainTimes_separated n tau hne)
  · intro first second hne z hz
    have hz' : z = chainGoodnessReader n tau d hd := Set.mem_singleton_iff.mp hz
    subst z
    exact hsmall.trans (chainGoodnessVelocity_separated n tau d hd hne)

end
end Boltzmann.Molecule.ToyLayerChainFixture
