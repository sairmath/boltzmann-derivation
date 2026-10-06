module

public import Boltzmann.Molecule.InitialGainDecoration
public import Boltzmann.Molecule.AssociatedIntegral

/-!
# Complete initial weight with isolated-vertex gains

Each selected bottom-end gain contributes one epsilon^upsilon, independently
of the old pair-distance factors. The gain is stored in the physical source
decoration. The complete weight and actual equation-(3.13) input below retain
the original fA, times and coordinates. Empty gains recover the old input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open scoped BigOperators
noncomputable section

namespace InitialGainSet

variable {data : MoleculeData}

/-- One factor per actual isolated initial bottom end. -/
def factor (gain : InitialGainSet data) (d : ℕ) (epsilon : ℝ) : ℝ :=
  initialLinkFarFactor d epsilon ^ gain.ends.card

theorem factor_eq_rpow (gain : InitialGainSet data) (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) :
    gain.factor d epsilon = Real.rpow epsilon (initialLinkUpsilon d * gain.ends.card) := by
  unfold factor initialLinkFarFactor
  simpa only [Real.rpow_eq_pow] using
    (Real.rpow_mul_natCast positive.le (initialLinkUpsilon d) gain.ends.card).symm

theorem factor_pos (gain : InitialGainSet data) (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) : 0 < gain.factor d epsilon :=
  pow_pos (initialLinkFarFactor_pos positive) _

theorem factor_le_one (gain : InitialGainSet data) (d : ℕ) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1) : gain.factor d epsilon ≤ 1 := by
  apply pow_le_one₀ (initialLinkFarFactor_pos positive).le
  exact Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le

@[simp] theorem empty_factor (data : MoleculeData) (d : ℕ) (epsilon : ℝ) :
    (empty data).factor d epsilon = 1 := by simp [factor, empty]

/-- Complete initial forest weight: selected vertex gains times all old links. -/
def fullInitialFactor (gain : InitialGainSet data) {d : ℕ}
    (wellFormed : data.WellFormed) (labels : NormalizedLineLabeling data.incidence)
    (boundary : data.incidence.Link → InitialLinkBoundaryConvention) (epsilon : ℝ)
    (phases : Boltzmann.Configuration d data.incidence.lineCount) : ℝ :=
  gain.factor d epsilon * initialLinkFactor wellFormed labels boundary epsilon phases

/-- Corrected actual Q input. The old admissible link factor is retained;
the isolated-vertex contribution is supplied exactly once. -/
def associatedInputQ (gain : InitialGainSet data) {d : ℕ}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (phases : Boltzmann.Configuration d data.incidence.lineCount) : ℝ :=
  gain.factor d epsilon * Boltzmann.Molecule.associatedInputQ lowest labels tau fA links phases

@[simp] theorem empty_associatedInputQ {d : ℕ}
    {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (phases : Boltzmann.Configuration d data.incidence.lineCount) :
    (empty data).associatedInputQ lowest labels tau fA links phases =
      Boltzmann.Molecule.associatedInputQ lowest labels tau fA links phases := by
  simp only [associatedInputQ, empty_factor, one_mul]

theorem factor_map {target : MoleculeData} (gain : InitialGainSet data)
    (iso : MoleculeDataIso data target) (d : ℕ) (epsilon : ℝ) :
    (gain.map iso).factor d epsilon = gain.factor d epsilon := by
  simp only [factor, map_card]

end InitialGainSet
end
end Boltzmann.Molecule
