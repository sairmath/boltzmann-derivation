module

public import Boltzmann.Molecule.Section10.Proposition101Molecule
public import Boltzmann.Molecule.Section10.InitialLinkSmallness
public import Boltzmann.Molecule.Section10.InitialLinkFamilyLogBound

/-!
# Uniform small-epsilon input for the actual Proposition 10.1 sum

Locked source: arXiv:2408.07818v3, printed page 96, the triangle argument
and Remark 10.2. One epsilon threshold works simultaneously for all actual
regular/error molecules whose exact initial support obeys the fixed
logarithmic bound, all normalized labelings, and all configurations.
The quantitative support bound remains explicit; it is not an assertion
of Proposition 7.2 or a change to exact membership.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-- Actual equation (10.1), uniformly in the molecule and physical input,
with finite-size smallness proved from the displayed logarithmic bound. -/
theorem exists_uniform_proposition101_of_log_support_bound
    (d : ℕ) (constant logPower : ℝ) :
    ∃ threshold : ℝ, 0 < threshold ∧ threshold ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ threshold →
      ∀ (M : LabeledMolecule) (parameters : MoleculeData.Definition320Parameters)
        (member : MoleculeData.ExactIsFRepresentative parameters M ∨
          MoleculeData.ExactIsFErrorRepresentative parameters M),
        ((initialLinkLabelSet M).card : ℝ) ≤ constant * |Real.log epsilon| ^ logPower →
        ∀ (labels : NormalizedLineLabeling M.data.incidence)
          (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
          (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
            InitialLinkBoundaryConvention)
          (z : Boltzmann.Configuration d M.data.incidence.lineCount),
          initialLinkFactor M.wellFormed labels oldBoundary epsilon z ≤
            ∑ candidate : InitialLinkReplacement
                (Equation571InitialVertex (initialLinkLabelSet M)),
              initialLinkReplacementFactor M (member.elim (fun h => h.1) (fun h => h.1))
                labels newBoundary epsilon z candidate := by
  obtain ⟨radius, radiusPositive, uniform⟩ :=
    exists_small_initialLinkSupport_of_log_bound d constant logPower
  refine ⟨min radius 1, lt_min radiusPositive zero_lt_one, min_le_right _ _, ?_⟩
  intro epsilon positive small M parameters member sizeBound labels oldBoundary newBoundary z
  exact initialLinkFactor_le_replacement_sum_of_exactF_or_error M member labels
    oldBoundary newBoundary positive (small.trans (min_le_right _ _))
    (uniform epsilon positive (small.trans (min_le_left _ _)) _ sizeBound) z

end

end Boltzmann.Molecule.Section10
