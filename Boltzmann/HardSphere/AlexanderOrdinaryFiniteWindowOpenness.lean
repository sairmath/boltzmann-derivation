module

public import Boltzmann.HardSphere.AlexanderOrdinaryFiniteWindowDomain
public import Boltzmann.HardSphere.AlexanderOriginalFiniteIntervalTransition

/-!
# Openness of the entire literal ordinary finite-window existence domain

The domain is unchanged: existence of a literal original on an open
interval strictly containing the whole closed two-sided real-time window,
with an actual incoming initial class. It includes initial collisions.
Finite physical continuation of a given witness constructs open past and
future transitions. Their actual target/source intersection is an open
neighborhood of the initial class. Incoming uniqueness and phase-level
overlap gluing give a genuine full-window original for every point there.

Thus it is the entire literal existence domain that is open, not a free
or nonsimultaneous sufficient subdomain. The local gluing helper accepts
internal interval-transition witnesses; the final openness theorem
constructs both from the given original and assumes no such certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set Topology
open scoped NNReal

/-- Genuine past and future interval witnesses at the same incoming
class glue to a literal full two-sided original. Both actual partial-map
carriers are retained, and equality of phases is derived before gluing. -/
theorem OriginalIntervalTransition.mem_ordinaryFiniteWindowDomain_of_target_source
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε} {T : ℝ≥0}
    {e f : OpenPartialHomeomorph (AlexanderCollisionQuotient d N ε hε)
      (AlexanderCollisionQuotient d N ε hε)}
    (past : OriginalIntervalTransition hε (-(T : ℝ)) 0 e)
    (future : OriginalIntervalTransition hε 0 (T : ℝ) f)
    {q : AlexanderCollisionQuotient d N ε hε}
    (target : q ∈ e.target) (source : q ∈ f.source) :
    q ∈ alexanderOrdinaryFiniteWindowDomain d N hε T := by
  obtain ⟨Γ, a, b, original, start, cut, za, z, _atStart, atCut,
    _initial, atClass⟩ := past (e.symm q) (e.map_target target)
  obtain ⟨Δ, c, v, other, cut', final, z', zv, atCut', _atFinal,
    atClass', _finalClass⟩ := future q source
  have incoming : AllActiveContactsStrictIncoming ε z.1.1 := by
    rw [← atCut]
    exact original.allActiveContactsStrictIncoming hε cut
  have incoming' : AllActiveContactsStrictIncoming ε z'.1.1 := by
    rw [← atCut']
    exact other.allActiveContactsStrictIncoming hε cut'
  have represents : alexanderCollisionQuotientMk hε z = q :=
    atClass.trans (e.right_inv target)
  have ordinaryEquality : z = z' :=
    alexanderCollisionQuotientMk_injOn_strictIncoming hε incoming incoming'
      (represents.trans atClass'.symm)
  have phase : Γ 0 = Δ 0 := atCut.trans
    ((congrArg (fun state : AlexanderOrdinaryConfiguration d N ε => state.1.1)
      ordinaryEquality).trans atCut'.symm)
  have overlap := original.eqOn_inter_of_eq_at other hε cut cut' phase
  have glued := originalOnOpenInterval_glue_of_overlap original other cut cut' overlap
  refine ⟨originalRealPathGlue Γ Δ 0, a, v, start.1, final.2, glued, z, ?_, represents⟩
  rw [originalRealPathGlue, ite_eq_left le_rfl]
  exact atCut

/-- The full unchanged two-sided original existence domain is open in
the genuine ordinary collision quotient. Positive diameter is the only
physical parameter restriction needed for this local continuation result;
the separate density and conullness theorems retain `2 ≤ d`. -/
theorem isOpen_alexanderOrdinaryFiniteWindowDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    IsOpen (alexanderOrdinaryFiniteWindowDomain d N hε T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q member
  obtain ⟨Γ, a, b, left, right, original, z, initial, represents⟩ := member
  have nonnegative : (0 : ℝ) ≤ T := T.property
  have pastTime : -(T : ℝ) ∈ Ioo a b := by
    constructor
    · exact left
    · linarith only [right, nonnegative]
  have futureTime : (T : ℝ) ∈ Ioo a b := by
    constructor
    · linarith only [left, nonnegative]
    · exact right
  have zeroTime : (0 : ℝ) ∈ Ioo a b := by
    constructor <;> linarith only [left, right, nonnegative]
  have zeroClass : original.alexanderCollisionQuotientTrajectory hε ⟨0, zeroTime⟩ = q := by
    have state : original.alexanderOrdinaryConfigurationAt hε ⟨0, zeroTime⟩ = z := by
      apply Subtype.ext
      apply Subtype.ext
      exact initial
    change alexanderCollisionQuotientMk hε
      (original.alexanderOrdinaryConfigurationAt hε ⟨0, zeroTime⟩) = q
    rw [state]
    exact represents
  obtain ⟨e, past, _pastSmooth, pastSource, pastValue⟩ :=
    original.exists_finite_interval_transition hε pastTime zeroTime (by linarith only [nonnegative])
  obtain ⟨f, future, _futureSmooth, futureSource, _futureValue⟩ :=
    original.exists_finite_interval_transition hε zeroTime futureTime nonnegative
  have inPastTarget : q ∈ e.target := by
    rw [← zeroClass, ← pastValue]
    exact e.map_source pastSource
  have inFutureSource : q ∈ f.source := by
    rw [← zeroClass]
    exact futureSource
  have openNeighborhood : IsOpen (e.target ∩ f.source) := e.open_target.inter f.open_source
  have neighborhood := openNeighborhood.mem_nhds ⟨inPastTarget, inFutureSource⟩
  exact Filter.mem_of_superset neighborhood fun _ point =>
    past.mem_ordinaryFiniteWindowDomain_of_target_source future point.1 point.2

end Boltzmann.HardSphere
