module

public import Boltzmann.Estimates.Section15QuantitativeTreeAssemblyStatement
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialBranch
public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeBranch

/-!
# Section 15 tree, file 12: the joint constants of the assembly

Locked source: arXiv:2408.07818v3, printed page 178 (the class count
`C^{|M|} |log ε|^{C*ρ}` and the analog (15.2) of (9.51)) and Definition 1.6's
convention that constants are fixed before `ε`.

The two named premises come with their own constants: GAIN's caps statement
(`Section15CapsGainStatement`) and cc's DOWN branch (`DownBranchStatement`),
each with one case base before `L` and, per `L`, constants and `ε₀`. The
joint constants are
* case base `max(C_GAIN, C_DOWN)`, fixed before `L`;
* per `L`: `C* = max(C*_GAIN · (2Γ + 2), C*_DOWN)`,
  `C13 = max(C13_GAIN, C13_DOWN)`, and `ε₀ = min(ε₀_GAIN, ε₀_DOWN, e⁻¹)`.
They satisfy the transport relations `TransportConstants` against GAIN's
constants, so the artificial-root and particle-large producers hold at them
(`artificialRootBranchProducer_of_caps`, `particleLargeBranchProducer_of_caps`).
The DOWN producer is moved to them by monotonicity: its ledger lower bound
`υ/2 + (d − 1)κ` does not read the constants, and its leaf count
`C^{|M|} |log ε|^{C*(1 + ρ' + κ)}` only grows with `C` and `C*` since
`|log ε| ≥ 1` on every actual record.

Nonclaims: the two premises are not proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeAssembly

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeTransport
open Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-! ## Monotonicity in the constants -/

/-- `|log ε| ≥ 1` on every actual record: `1 ≤ A_L ≤ |log ε|`. -/
theorem one_le_abs_log_of_parameters (parameters : Proposition325Parameters) :
    1 ≤ |Real.log parameters.epsilon| := by
  have terminal : (1 : ℝ) ≤ (parameters.A parameters.L : ℝ) := by
    exact_mod_cast parameters.A_positive parameters.L le_rfl
  exact le_trans terminal parameters.A_terminal_cast_le_log

/-- The page-178 leaf count only grows with the case base and `C*`. -/
theorem leafCountBound_mono {constants constants' : Constants} {word : Word source d}
    (bound : LeafCountBound constants epsilon word)
    (caseBase_le : constants.caseBase ≤ constants'.caseBase)
    (cStar_le : constants.cStar ≤ constants'.cStar) (logOne : 1 ≤ |Real.log epsilon|) :
    LeafCountBound constants' epsilon word := by
  unfold LeafCountBound at bound ⊢
  have base : constants.caseBase ^ source.molecule.data.incidence.atomCount ≤
      constants'.caseBase ^ source.molecule.data.incidence.atomCount :=
    pow_le_pow_left₀ (le_trans zero_le_one constants.caseBase_one) caseBase_le _
  have nonneg : 0 ≤ 1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ) := by
    positivity
  have exponent : constants.cStar *
        (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) ≤
      constants'.cStar *
        (1 + (truncationLowerRho source : ℝ) + (truncationTopKappa source : ℝ)) :=
    mul_le_mul_of_nonneg_right cStar_le nonneg
  have power := Real.rpow_le_rpow_of_exponent_le logOne exponent
  calc
    (Fintype.card (Leaf word) : ℝ) ≤ constants.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon|
          (constants.cStar * (1 + (truncationLowerRho source : ℝ) +
            (truncationTopKappa source : ℝ))) := bound
    _ ≤ constants'.caseBase ^ source.molecule.data.incidence.atomCount *
        Real.rpow |Real.log epsilon|
          (constants'.cStar * (1 + (truncationLowerRho source : ℝ) +
            (truncationTopKappa source : ℝ))) :=
      mul_le_mul base power (Real.rpow_nonneg (abs_nonneg _) _)
        (pow_nonneg (le_trans zero_le_one constants'.caseBase_one) _)

/-- One whole sequence keeps its word, legality, classification and ledger
under larger constants and a smaller lower bound. -/
def branchOutputMono {constants constants' : Constants}
    {input : QualifiedSourceInput source family d epsilon} {lower lower' : ℝ}
    (out : BranchOutput constants input lower)
    (caseBase_le : constants.caseBase ≤ constants'.caseBase)
    (cStar_le : constants.cStar ≤ constants'.cStar) (logOne : 1 ≤ |Real.log epsilon|)
    (lower_le : lower' ≤ lower) : BranchOutput constants' input lower' where
  word := out.word
  legal := out.legal
  leafCount := leafCountBound_mono out.leafCount caseBase_le cStar_le logOne
  classified := out.classified
  paidOnce := out.paidOnce
  estimate leaf := lower_le.trans (out.estimate leaf)

/-- The DOWN producer at larger constants and a smaller `ε₀`. -/
theorem downBranchProducer_mono {Gamma L : ℕ} {constants constants' : Constants}
    {epsilonZero epsilonZero' : ℝ} (down : DownBranchProducer d Gamma L constants epsilonZero)
    (caseBase_le : constants.caseBase ≤ constants'.caseBase)
    (cStar_le : constants.cStar ≤ constants'.cStar) (epsilon_le : epsilonZero' ≤ epsilonZero) :
    DownBranchProducer d Gamma L constants' epsilonZero' := by
  intro parameters compatible sameL sameGamma small ell source qualified large links provenance
    input aligned
  obtain ⟨out⟩ := down parameters compatible sameL sameGamma (lt_of_lt_of_le small epsilon_le) ell
    source qualified large links provenance input aligned
  exact ⟨branchOutputMono out caseBase_le cStar_le (one_le_abs_log_of_parameters parameters) le_rfl⟩

/-- GAIN's caps producer at a smaller `ε₀`. -/
theorem section15CapsProducer_mono {Gamma L : ℕ} {constants : Constants}
    {epsilonZero epsilonZero' : ℝ} (caps : Section15CapsProducer d Gamma L constants epsilonZero)
    (epsilon_le : epsilonZero' ≤ epsilonZero) :
    Section15CapsProducer d Gamma L constants epsilonZero' := by
  intro parameters compatible sameL sameGamma small ell carrier member roots input aligned
  exact caps parameters compatible sameL sameGamma (lt_of_lt_of_le small epsilon_le) ell carrier
    member roots input aligned

/-! ## The joint constants -/

/-- The joint constants of GAIN's caps statement and cc's DOWN branch. -/
def jointConstants (Gamma : ℕ) (gain down : Constants) : Constants where
  caseBase := max gain.caseBase down.caseBase
  caseBase_one := le_trans gain.caseBase_one (le_max_left _ _)
  cStar := max (gain.cStar * (2 * (Gamma : ℝ) + 2)) down.cStar
  cStar_one := le_trans down.cStar_one (le_max_right _ _)
  cThirteen := max gain.cThirteen down.cThirteen
  cThirteen_pos := lt_of_lt_of_le gain.cThirteen_pos (le_max_left _ _)

/-- The joint constants satisfy the transport relations against GAIN's. -/
theorem jointConstants_transport (Gamma : ℕ) (gain down : Constants) {epsilonZero : ℝ}
    (small : epsilonZero ≤ Real.exp (-1)) :
    TransportConstants Gamma gain (jointConstants Gamma gain down) epsilonZero :=
  ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, small⟩

/-- **The three branch producers at one set of joint constants**: one case
base before `L`; per `L` the joint constants and `ε₀ = min(ε₀_GAIN, ε₀_DOWN, e⁻¹)`,
for which the DOWN, artificial-root and particle-large producers all hold. -/
theorem jointProducers (d Gamma : ℕ) (caps : Section15CapsGainStatement d Gamma)
    (down : DownBranchStatement d Gamma) :
    ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
      ∃ constants : Constants, constants.caseBase = caseBase ∧
        ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
          DownBranchProducer d Gamma L constants epsilonZero ∧
          ArtificialRootBranchProducer d Gamma L constants epsilonZero ∧
          ParticleLargeBranchProducer d Gamma L constants epsilonZero := by
  obtain ⟨baseGain, oneGain, capsAt⟩ := caps
  obtain ⟨baseDown, oneDown, downAt⟩ := down
  refine ⟨max baseGain baseDown, le_trans oneGain (le_max_left _ _), ?_⟩
  intro L
  obtain ⟨gain, sameGain, epsilonGain, positiveGain, atMostOneGain, producer⟩ := capsAt L
  obtain ⟨downConstants, sameDown, epsilonDown, positiveDown, _, downProducer⟩ := downAt L
  have capsJoint : Section15CapsProducer d Gamma L gain
      (min (min epsilonGain epsilonDown) (Real.exp (-1))) :=
    section15CapsProducer_mono
      (section15CapsProducer_of_section15Caps d Gamma L gain epsilonGain producer)
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have relations : TransportConstants Gamma gain (jointConstants Gamma gain downConstants)
      (min (min epsilonGain epsilonDown) (Real.exp (-1))) :=
    jointConstants_transport Gamma gain downConstants (min_le_right _ _)
  refine ⟨jointConstants Gamma gain downConstants, ?_,
    min (min epsilonGain epsilonDown) (Real.exp (-1)),
    lt_min (lt_min positiveGain positiveDown) (Real.exp_pos _),
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) atMostOneGain), ?_,
    artificialRootBranchProducer_of_caps d Gamma L gain _ _ capsJoint relations,
    particleLargeBranchProducer_of_caps d Gamma L gain _ _ capsJoint relations⟩
  · change max gain.caseBase downConstants.caseBase = max baseGain baseDown
    rw [sameGain, sameDown]
  · exact downBranchProducer_mono downProducer (le_max_right _ _) (le_max_right _ _)
      (le_trans (min_le_left _ _) (min_le_right _ _))

end

end Boltzmann.Estimates.Section15QuantitativeTreeAssembly
