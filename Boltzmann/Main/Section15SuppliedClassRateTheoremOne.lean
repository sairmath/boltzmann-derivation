module

public import Boltzmann.Main.Proposition63ProducerSuppliedClassRate
public import Boltzmann.Estimates.Section15SuppliedClassRateProof

/-!
# Theorem 1 from the Section 15 supplied-class rate

Locked source: arXiv:2408.07818v3, Theorem 1 (the explicit-rate Boltzmann–Grad limit), its proof
assuming Propositions 6.1–6.3 (printed p. 62), and the proof of Proposition 6.3 assuming
Proposition 15.1 (printed pp. 177–179).

`Proposition63ProducerSuppliedClassRate.theoremOneClassicalExplicitRateStatement_of_suppliedClassRate_atSection15Gamma`
reduces Theorem 1 (at `Γ = section15GammaThreshold d`) to the per-class rate
`Section15SuppliedClassRate`. That rate is proved for every `Γ` above the threshold by
`Section15SuppliedClassRateProof.section15SuppliedClassRate_holds`. Their composition is
Theorem 1 for every dimension `d ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Main.Section15SuppliedClassRateTheoremOne

open Boltzmann.Molecule

/-- **Theorem 1** (explicit-rate classical statement) for every dimension `d ≥ 2`. -/
theorem theoremOneClassicalExplicitRateStatement_holds (d : ℕ) (hd : 2 ≤ d) :
    TheoremOneClassicalExplicitRateStatement d :=
  Boltzmann.Main.Proposition63ProducerSuppliedClassRate.theoremOneClassicalExplicitRateStatement_of_suppliedClassRate_atSection15Gamma
    d hd
    (fun T beta A B0 nonnegativeT positiveBeta nonnegativeA nonnegativeB0 =>
      Boltzmann.Estimates.Section15SuppliedClassRateProof.section15SuppliedClassRate_holds d
        (section15GammaThreshold d) le_rfl T beta A B0 nonnegativeT positiveBeta nonnegativeA
        nonnegativeB0)

end Boltzmann.Main.Section15SuppliedClassRateTheoremOne
