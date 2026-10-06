module

public import Boltzmann.Basic.PhaseSpace

/-!
# M0 spike: collision-localized measure kernels

Definition 7.3 uses Dirac notation informally. This alias tests a rigorous
kernel-valued replacement without asserting the final equivalence theorem.
-/

@[expose] public section

namespace Boltzmann.Spikes

abbrev CollisionKernelPrototype (d : ℕ) :=
  ProbabilityTheory.Kernel (Boltzmann.PhasePoint d) (Boltzmann.PhasePoint d)

end Boltzmann.Spikes
