module

public import Boltzmann.Molecule.Definition73OriginalSharpDomainAmbientNorm

/-!
# The printed position, velocity and layer support is compact


Locked Proposition 9.3, printed78, retains the position/velocity support
from Proposition 9.1 and the literal time domain (7.5). The finite product
of closed phase balls and original closed layer intervals is compact.
Thus the printed support implies compact support on the ORIGINAL all-edge
phase and real-clock carrier, including fixed ends and empty carriers.
No continuity, physical source law or extra bound on the number of layers
is needed. The radius can be any real number; an impossible support simply
forces the corresponding values of Q to vanish.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalPaperSupportCompactness

open Classical Set HardSphere

noncomputable section

/-- The literal finite phase boxes and original layer windows supply the
compact-support premise used by the common-profile distribution limit. -/
theorem hasCompactSupport_of_original_phase_box
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (centers : M.Edge → Position d) (R : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau ∧
      (∀ edge : M.Edge, ‖(state.1 edge).1 - centers edge‖ ≤ R) ∧
      (∀ edge : M.Edge, ‖(state.1 edge).2‖ ≤ R)) :
    HasCompactSupport Q := by
  let phases : Set (Definition73AllEdgePhaseConfiguration d M) :=
    Set.pi Set.univ (fun edge =>
      Metric.closedBall (centers edge) R ×ˢ Metric.closedBall (0 : Velocity d) R)
  let clocks : Set (Definition73RealAtomTimes M) :=
    Set.pi Set.univ (fun atom => Set.Icc
      (definition75AtomLayerLowerTime layers tau atom)
      (definition75AtomLayerUpperTime layers tau atom))
  have compactPhases : IsCompact phases :=
    isCompact_univ_pi (fun edge =>
      (isCompact_closedBall (centers edge) R).prod
        (isCompact_closedBall (0 : Velocity d) R))
  have compactClocks : IsCompact clocks :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply HasCompactSupport.of_support_subset_isCompact (compactPhases.prod compactClocks)
  intro state nonzero
  obtain ⟨timeDomain, positionBound, velocityBound⟩ := support state nonzero
  constructor
  · intro edge _
    constructor
    · simpa only [Metric.mem_closedBall, dist_eq_norm] using positionBound edge
    · simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using velocityBound edge
  · intro atom _
    exact ⟨(timeDomain.1 atom).1.le, (timeDomain.1 atom).2.le⟩

end

end Boltzmann.Molecule.OriginalPaperSupportCompactness
