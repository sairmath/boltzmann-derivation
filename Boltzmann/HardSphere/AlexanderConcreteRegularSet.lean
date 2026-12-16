module

public import Boltzmann.HardSphere.AlexanderOneCollisionNullPullback
public import Boltzmann.HardSphere.AlexanderFirstEvent

/-!
# A single conull set stable under actual defined rational branches

The exceptional set is the explicit countable union from Alexander's
argument, instantiated with the proved-null geometric bad set and actual
one-collision formulas. Its complement is stable under every defined
rational branch. This permits state-dependent choices without introducing
a measurability or regularity oracle for the choices themselves.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open MeasureTheory Set

/-- Exact domain of a concatenated chronological word, retaining the test
of the second domain at the state reached by the first word. -/
theorem alexanderRationalWordDomain_append {X Branch : Type*}
    (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X)
    (u v : AlexanderRationalWord Branch) :
    alexanderRationalWordDomain domain step (u ++ v) =
      alexanderRationalWordDomain domain step u ∩
        alexanderRationalWordMap step u ⁻¹' alexanderRationalWordDomain domain step v := by
  induction u with
  | nil => simp [alexanderRationalWordDomain, alexanderRationalWordMap]
  | cons a u ih =>
      ext x
      simp only [List.cons_append, alexanderRationalWordDomain, ih,
        Set.mem_inter_iff, Set.mem_preimage, alexanderRationalWordMap_cons]
      tauto

/-- The complement of the actual local-word exceptional set is invariant
under each word on its genuine domain, not just outside the base bad set. -/
theorem alexanderLocalWordMap_notMem_exceptional {X Branch : Type*}
    (domain : Branch → ℚ → Set X) (step : Branch → ℚ → X → X) (bad : Set X)
    (u : AlexanderRationalWord Branch) {x : X}
    (regular : x ∉ alexanderLocalExceptionalSet domain step bad)
    (defined : x ∈ alexanderRationalWordDomain domain step u) :
    alexanderRationalWordMap step u x ∉ alexanderLocalExceptionalSet domain step bad := by
  intro hbad
  obtain ⟨v, hv, hd⟩ := Set.mem_iUnion.mp hbad
  apply regular
  refine Set.mem_iUnion.mpr ⟨u ++ v, ?_, ?_⟩
  · simpa only [Set.mem_preimage, alexanderRationalWordMap_append] using hv
  · rw [alexanderRationalWordDomain_append]
    exact ⟨defined, hd⟩

/-- The explicit exceptional set used for all subsequent actual dynamics:
all defined rational words leading to initial contact, multiple contact,
or grazing in their next free-flight geometry. -/
def alexanderDynamicalExceptionalSet (d N : ℕ) (epsilon : ℝ) :
    Set (Boltzmann.Configuration d N) :=
  alexanderLocalExceptionalSet (alexanderConcreteBranchDomain epsilon)
    (alexanderConcreteBranch epsilon) (alexanderLinearExceptionalSet d N epsilon)

/-- The complete dynamical exceptional set is null, with no trajectory
existence or branch-preservation hypothesis. -/
theorem volume_alexanderDynamicalExceptionalSet {d N : ℕ} {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    volume (alexanderDynamicalExceptionalSet d N epsilon) = 0 :=
  volume_alexanderConcreteLocalExceptionalSet hepsilon
    (volume_alexanderLinearExceptionalSet hepsilon)

/-- A good dynamical restart state has the actual unique/nongrazing
first-event geometry, since the empty word belongs to the union. -/
theorem notMem_linearExceptionalSet_of_dynamical
    {d N : ℕ} {epsilon : ℝ} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∉ alexanderDynamicalExceptionalSet d N epsilon) :
    Z ∉ alexanderLinearExceptionalSet d N epsilon := by
  intro hbad
  apply hZ
  exact Set.mem_iUnion.mpr ⟨[], hbad, Set.mem_univ Z⟩

/-- Any actual defined rational restart branch preserves the single good
set. The branch index may have been selected using the full past history. -/
theorem alexanderConcreteBranch_notMem_dynamicalExceptionalSet
    {d N : ℕ} {epsilon : ℝ} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∉ alexanderDynamicalExceptionalSet d N epsilon)
    (b : AlexanderCollisionChoice N) (q : ℚ)
    (defined : Z ∈ alexanderConcreteBranchDomain epsilon b q) :
    alexanderConcreteBranch epsilon b q Z ∉ alexanderDynamicalExceptionalSet d N epsilon := by
  exact alexanderLocalWordMap_notMem_exceptional (alexanderConcreteBranchDomain epsilon)
    (alexanderConcreteBranch epsilon) (alexanderLinearExceptionalSet d N epsilon)
    [(b, q)] hZ ⟨defined, Set.mem_univ _⟩

/-- Rational free flight is the no-reflection branch on its full domain. -/
theorem configurationFreeTransport_notMem_dynamicalExceptionalSet
    {d N : ℕ} {epsilon : ℝ} {Z : Boltzmann.Configuration d N}
    (hZ : Z ∉ alexanderDynamicalExceptionalSet d N epsilon) (q : ℚ) :
    configurationFreeTransport (q : ℝ) Z ∉ alexanderDynamicalExceptionalSet d N epsilon :=
  alexanderConcreteBranch_notMem_dynamicalExceptionalSet hZ none q (Set.mem_univ Z)

end Boltzmann.HardSphere
