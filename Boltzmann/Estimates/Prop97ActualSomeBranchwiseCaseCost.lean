module

public import Boltzmann.Estimates.Prop97ActualSomeNonweakProfileCellCharge
public import Boltzmann.Estimates.Prop97ActualHalfSomeWeakCellWord
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCost
public import Boltzmann.Estimates.Prop97ActualNativePrimitivePortWitness
public import Boltzmann.Estimates.Prop1213InitialGainActualFourBudgetSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainActualSourceSourceClauses
public import Boltzmann.Estimates.Prop1213InitialGainOriginalHalfUpperSourceClauses
public import Boltzmann.Estimates.Prop1217ActualCertifiedChargeRefinementSourceClauses
public import Boltzmann.Estimates.Prop1217ActualPrimitivePortCellSplittingSourceClauses
public import Boltzmann.Estimates.Prop1217ActualTallyOperationSourceClauses
public import Boltzmann.Estimates.Prop1217ActualUniformDenseOwnedPairFamilySourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorNonweakProfileTalliesSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeNonweakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop1217InitialGainBoundedErrorSomeWeakPhysicalSourceSourceClauses
public import Boltzmann.Estimates.Prop97ActualClassAtomLogBoundSourceClauses
public import Boltzmann.Estimates.Prop97ActualFreeSparseCaseCostSourceClauses
public import Boltzmann.Estimates.Prop97ActualLeafPhaseWordAssemblySourceClauses
public import Boltzmann.Estimates.Prop97ActualPrefixComponentEmptyBudgetSourceClauses
public import Boltzmann.Estimates.Prop97ActualThirtyThreeBLowerNoWeakSourceClauses
public import Boltzmann.Estimates.Prop97ClassSizeBoundsSourceClauses

/-!
# Actual SOME branchwise case payment

The finite sum refers to the supplied native E tree, each original coarse
profile phase, and the actual replacement programs. An active sparse/CF
phase is paid once; its replacement programs have one case. A fallback
coarse leaf has either the literal weak-port program or one cutting
sequence. No final Word cardinal, gain, classification or target case cap
is assumed. The final mixed Word still needs its genuine sum readback.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular
open ActualProfileCutTree ActualProfileCutTree.P818
open Boltzmann.Molecule.RawIncidence.OperationTree.P818
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A real slot has one supplied sparse/profile execution followed by
one-case programs, or a coarse leaf with the actual weak-port program or
one cutting sequence. This records actors, not a desired cardinal bound. -/
def q97ActualSomeCoarseCaseActor
    (N : LabeledMolecule) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (gain : InitialGainSet (q97ActualNonweakProfileNative N A)) (k : ℕ)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (programs : (CutStaged.normalize phase).Branch → OperationTree N.data.incidence
      (Definition73RealAssociatedVariables d N.data.incidence)) : Prop :=
  (∃ (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally)
      (support : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence)),
    Nonempty (q97ActualSomeSparseOwnerExecution N full thinR upper A D L support gain T k phase) ∧
      ∀ branch, (programs branch).IsCuttingSequence) ∨
  (phase = .leaf ∧ ∀ branch, (programs branch).IsCuttingSequence ∨
    ∃ T : N.data.incidence.proposition1217Tally,
      programs branch = q97ActualWeakAtomPortWitnessRealProgram N.data full D T)

private theorem native_atoms_le_original (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) : N.data.incidence.atomCount ≤ M.data.incidence.atomCount := by
  simpa only [Identity.card] using
    Fintype.card_le_of_injective trace.retainedAtomEmbedding trace.retainedAtomEmbedding.injective

private theorem band_atoms_le_original (M N : LabeledMolecule)
    (trace : ODeletionPrefix M.data N.data) (A : Finset N.data.incidence.Atom) :
    (q97ActualNonweakProfileNative N A).incidence.atomCount ≤ M.data.incidence.atomCount := by
  let atoms := generalCutOutputAtomEquiv N.data N.wellFormed A true
  let embedding : (q97ActualNonweakProfileNative N A).incidence.Atom → M.data.incidence.Atom :=
    fun atom => trace.retainedAtomEmbedding (atoms atom).val
  have injective : Function.Injective embedding := by
    intro first second same
    apply atoms.injective
    apply Subtype.ext
    exact trace.retainedAtomEmbedding.injective same
  simpa only [Identity.card] using Fintype.card_le_of_injective embedding injective

/-- The empty sparse witness code proves positivity without a physical
point, including a zero-atom source. -/
theorem q97_actual_some_sparse_numCases_positive
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (T : M.proposition1217Tally) (k : ℕ) :
    0 < (q1217ActualSparseWitnessSplitting D T k).numCases := by
  change 0 < Fintype.card (q1217ActualSparseWitnessCode T k)
  exact Fintype.card_pos_iff.mpr ⟨fun _ => none⟩

private theorem supplied_phase_cases
    (N : LabeledMolecule) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (support : Set (Definition94Variables d (q97ActualNonweakProfileNative N A).incidence))
    (gain : InitialGainSet (q97ActualNonweakProfileNative N A))
    (T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally) (k : ℕ)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (execution : q97ActualSomeSparseOwnerExecution N full thinR upper A D L support gain T k phase) :
    (CutStaged.normalize phase).subCases ≤
      (q1217ActualSparseWitnessSplitting
        (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases *
          8 ^ (q97ActualNonweakProfileNative N A).incidence.atomCount := by
  let F := q97ActualNonweakProfileNative N A
  let splitting := q1217ActualSparseWitnessSplitting
    (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k
  let sparse := q97ActualSomeSparseRefiner N A D T k execution.refiners
  have sparseCases : sparse.subCases ≤ splitting.numCases * 8 ^ F.incidence.atomCount := by
    change (∑ index : Fin splitting.numCases, (execution.refiners index).subCases) ≤ _
    calc
      _ ≤ ∑ _index : Fin splitting.numCases, 8 ^ F.incidence.atomCount :=
        Finset.sum_le_sum (fun index _ => by
          simpa only [Identity.card] using execution.refinerCases index)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let cuts := OperationTree.ofCuts F.incidence (Definition94Variables d F.incidence)
    (T.steps.map Prod.snd) 0
  have one : cuts.subCases = 1 :=
    OperationTree.subCases_eq_one_of_isCuttingSequence cuts
      (OperationTree.ofCuts_isCuttingSequence _ _ _ 0)
  have bound := q1217_refinement_tree_compose_subCases cuts (fun _ => sparse)
    (splitting.numCases * 8 ^ F.incidence.atomCount) (fun _ => sparseCases)
  rw [one, one_mul] at bound
  exact execution.phaseCases.trans_le bound

private theorem weak_real_cases (N : LabeledMolecule) (full : N.data.IsFull) {d : ℕ}
    (D : N.data.incidence.SplittingData d) (T : N.data.incidence.proposition1217Tally) :
    (q97ActualWeakAtomPortWitnessRealProgram N.data full D T).subCases ≤
      7 ^ N.data.incidence.atomCount := by
  have actual := (q1217_actual_weak_atom_port_witness_splitting_measurable_and_numCases
    N.data.incidence N.wellFormed.linePathWellFormed N.wellFormed.parentAcyclic
    N.wellFormed.atomsHaveTwoTopPorts N.wellFormed.atomsHaveTwoBottomPorts D).2.1
  simpa only [q97ActualWeakAtomPortWitnessRealProgram, OperationTree.subCases,
    OperationTree.subCases_eq_one_of_isCuttingSequence _
      (OperationTree.ofCuts_isCuttingSequence _ _ _ 0),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Identity.card]
    using actual

private theorem real_actor_sum
    (M N : LabeledMolecule) (trace : ODeletionPrefix M.data N.data) (full : N.data.IsFull)
    (thinR : N.data.layers.Refinement) (upper : ThinLayer N.data.layers.bounds)
    (A : Finset N.data.incidence.Atom) {d : ℕ} (D : N.data.incidence.SplittingData d)
    (L : ℕ) (gain : InitialGainSet (q97ActualNonweakProfileNative N A)) (k : ℕ)
    (phase : CutStaged d (.leaf N.data N.wellFormed))
    (programs : (CutStaged.normalize phase).Branch → OperationTree N.data.incidence
      (Definition73RealAssociatedVariables d N.data.incidence))
    (actor : q97ActualSomeCoarseCaseActor N full thinR upper A D L gain k phase programs)
    (envelope : ℝ) (base : (8 : ℝ) ^ M.data.incidence.atomCount ≤ envelope)
    (sparsePaid : ∀ T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally,
      (((q1217ActualSparseWitnessSplitting
        (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases *
          8 ^ M.data.incidence.atomCount : ℕ) : ℝ) ≤ envelope) :
    (∑ branch : (CutStaged.normalize phase).Branch, ((programs branch).subCases : ℝ)) ≤ envelope := by
  rcases actor with active | ⟨phaseLeaf, fallback⟩
  · obtain ⟨T, support, ⟨execution⟩, cutting⟩ := active
    have one : ∀ branch, (programs branch).subCases = 1 :=
      fun branch => OperationTree.subCases_eq_one_of_isCuttingSequence _ (cutting branch)
    have counted : (∑ branch : (CutStaged.normalize phase).Branch,
        ((programs branch).subCases : ℝ)) = ((CutStaged.normalize phase).subCases : ℝ) := by
      simp only [one, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_branch]
    rw [counted]
    have native := supplied_phase_cases N full thinR upper A D L support gain T k phase execution
    have expanded := native.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (band_atoms_le_original M N trace A)))
    exact ((Nat.cast_le (α := ℝ)).mpr expanded).trans (sparsePaid T)
  · have one : (CutStaged.normalize phase).subCases = 1 := by rw [phaseLeaf]; rfl
    have branchPaid (branch : (CutStaged.normalize phase).Branch) :
        ((programs branch).subCases : ℝ) ≤ envelope := by
      rcases fallback branch with cutting | ⟨T, actual⟩
      · have caseOne := OperationTree.subCases_eq_one_of_isCuttingSequence _ cutting
        have positive : 1 ≤ (8 : ℝ) ^ M.data.incidence.atomCount :=
          one_le_pow₀ (by norm_num)
        simpa only [caseOne, Nat.cast_one] using positive.trans base
      · rw [actual]
        have weak := (weak_real_cases N full D T).trans
          ((Nat.pow_le_pow_right (by norm_num) (native_atoms_le_original M N trace)).trans
            (Nat.pow_le_pow_left (by norm_num : 7 ≤ 8) _))
        exact ((Nat.cast_le (α := ℝ)).mpr weak).trans (by exact_mod_cast base)
    calc
      _ ≤ ∑ _branch : (CutStaged.normalize phase).Branch, envelope :=
        Finset.sum_le_sum (fun branch _ => branchPaid branch)
      _ = envelope := by
        simp only [Finset.sum_const, Finset.card_univ, card_branch, one, one_nsmul]

private theorem paid_product
    (m Ecases : ℕ) (rho t e s c : ℝ) (total : ℝ)
    (nonnegative : 0 ≤ total) (rhoNonnegative : 0 ≤ rho) (logOne : 1 ≤ t)
    (exponent : e + s ≤ c)
    (original : (Ecases : ℝ) ≤ (128 : ℝ) ^ m * t ^ (e * rho))
    (coarse : total ≤ (256 : ℝ) ^ m * ((2097152 : ℝ) ^ m * t ^ (s * rho))) :
    (Ecases : ℝ) * total ≤ (68719476736 : ℝ) ^ m * t ^ (c * rho) := by
  have logPositive := zero_lt_one.trans_le logOne
  have multiplied := mul_le_mul original coarse nonnegative
    (mul_nonneg (by positivity) (Real.rpow_nonneg logPositive.le _))
  calc
    _ ≤ ((128 : ℝ) ^ m * t ^ (e * rho)) *
        ((256 : ℝ) ^ m * ((2097152 : ℝ) ^ m * t ^ (s * rho))) := multiplied
    _ = (68719476736 : ℝ) ^ m * t ^ ((e + s) * rho) := by
      rw [show (68719476736 : ℝ) = 128 * (256 * 2097152) by norm_num,
        mul_pow, mul_pow, add_mul, Real.rpow_add logPositive]
      ring
    _ ≤ (68719476736 : ℝ) ^ m * t ^ (c * rho) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le logOne
        (mul_le_mul_of_nonneg_right exponent rhoNonnegative)) (by positivity)

/-- Fix the real E and sparse thresholds before epsilon. Pay the actual
three-level program sum: E code, coarse profile code, actual fine branch.
The final Word constructor supplies its own exact cardinal readback. -/
theorem q97_actual_some_branchwise_case_sum_uniform_cost_of_source_clauses
    (d L Gamma : ℕ) (dimension : 2 ≤ d)
    (K : LayerSelectionConstants) (sixTwo : 2 ≤ K.cSix) (constants : CombinationConstants) :
    let B : ℕ := ((10 * d) ^ 2) ^ (L - 1) * (1 + 20 * d)
    let originalExponent : ℝ := 2 * ((B : ℝ) + 1) / constants.cTwelve
    let sparseExponent : ℝ := (7 * (B : ℝ) + 1) / 160
    originalExponent + sparseExponent ≤ constants.cStar →
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters)
        (_compatible : parameters.DimensionCompatible d)
        (_sameL : parameters.L = L) (_sameGamma : parameters.Gamma = Gamma)
        (_small : parameters.epsilon < epsilon0)
        (ell : PositiveCumulantLayerIndex parameters.L) (family : Family)
        (source : InitialGainMolecule)
        (_lowest : source.molecule.data.layers.bounds.ellLo = 1)
        (_highest : source.molecule.data.layers.bounds.ellHi = (parameters.fParameters ell).ell)
        (_lifespans : source.molecule.data.layers.AllParticleLinesHaveNonemptyLifespan)
        (_carrier : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          ExactLayerCarrierBounded source.molecule.data source.molecule.wellFormed layer
            ((parameters.fParameters ell).particleCap layer.1)
            ((parameters.fParameters ell).clusterCap layer.1)
            (parameters.fParameters ell).recollisionCap)
        (_clauseB : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.Definition320ClauseBAt source.molecule.wellFormed layer)
        (_forests : ∀ layer : AtomLayer source.molecule.data.layers.bounds,
          source.molecule.data.ExactLayerClusterGraphIsForest source.molecule.wellFormed layer)
        (input : QualifiedSourceInput source family d parameters.epsilon)
        (originalD : source.molecule.data.incidence.SplittingData d)
        (_originalEpsilon : originalD.eps = parameters.epsilon)
        (N : LabeledMolecule) (trace : ODeletionPrefix source.molecule.data N.data)
        (R : N.data.layers.Refinement)
        (upper : q1213OriginalHalfUpper N R parameters.Gamma K)
        (lower : q1213OriginalHalfLower upper)
        (A : Finset N.data.incidence.Atom),
        let full := trace.target_isFull input.full
        let sourceD := q97ActualFreeSparseSourceData source.molecule.data originalD
        let D := q1218_actual_prefix_splittingData trace sourceD
        let freeGain := q1217ActualOutputGain N.data N.wellFormed A
          (q1218ActualInitialGain trace source.gain) true
        let profile := q1217InitialGainBoundedErrorNonweakProfileSplitting source.molecule N trace A sourceD
        let k := ⌊(lower.rhoThird : ℝ) / 160⌋₊ + 1
        let E := q97PrimitivePortWitnessTree N.data
          (q1218_actual_prefix_splittingData trace originalD)
          (q97PrimitivePortWitnessRhoThreshold source constants)
        ∀ (phases : E.Branch → Fin profile.numCases → CutStaged d (.leaf N.data N.wellFormed))
          (programs : ∀ e : E.Branch, ∀ code : Fin profile.numCases,
            (CutStaged.normalize (phases e code)).Branch → OperationTree N.data.incidence
              (Definition73RealAssociatedVariables d N.data.incidence))
          (_actors : ∀ e code,
            q97ActualSomeCoarseCaseActor N full R upper.zetaU A D parameters.L freeGain k
              (phases e code) (programs e code)),
          (∑ e : E.Branch, ∑ code : Fin profile.numCases,
            ∑ branch : (CutStaged.normalize (phases e code)).Branch,
              ((programs e code branch).subCases : ℝ)) ≤
            (68719476736 : ℝ) ^ source.molecule.data.incidence.atomCount *
              |Real.log parameters.epsilon| ^ (constants.cStar * (source.definition71Rho : ℝ)) := by
  intro B originalExponent sparseExponent exponent
  obtain ⟨originalEpsilon0, originalPositive, originalOne, originalPaid⟩ :=
    actual_native_primitive_port_witness_uniform_case_cost_of_source_clauses
      d L Gamma dimension constants
  obtain ⟨sparseEpsilon0, sparsePositive, _sparseOne, sparsePaid⟩ :=
    actual_some_band_sparse_classifier_uniform_case_cost_of_source_clauses d L Gamma dimension K sixTwo
  let epsilon0 := min originalEpsilon0 (min sparseEpsilon0 (Real.exp (-1)))
  refine ⟨epsilon0, lt_min originalPositive (lt_min sparsePositive (Real.exp_pos _)),
    (min_le_left _ _).trans originalOne, ?_⟩
  intro parameters compatible sameL sameGamma small ell family source
    lowest highest lifespans carrier clauseB forests input originalD originalEpsilon
    N trace R upper lower A full sourceD D freeGain profile k E phases programs actors
  have originalSmall : parameters.epsilon < originalEpsilon0 := small.trans_le (min_le_left _ _)
  have sparseSmall : parameters.epsilon < sparseEpsilon0 :=
    small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have expSmall : parameters.epsilon < Real.exp (-1) :=
    small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have logNonpositive : Real.log parameters.epsilon ≤ 0 :=
    (Real.log_nonpos_iff parameters.epsilon_positive.le).mpr parameters.epsilon_lt_one.le
  have logBound : Real.log parameters.epsilon ≤ -1 :=
    (Real.log_le_iff_le_exp parameters.epsilon_positive).mpr expSmall.le
  have logOne : 1 ≤ |Real.log parameters.epsilon| := by
    rw [abs_of_nonpos logNonpositive]
    linarith only [logBound]
  let m := source.molecule.data.incidence.atomCount
  let t := |Real.log parameters.epsilon|
  let rho : ℝ := source.definition71Rho
  let envelope := (2097152 : ℝ) ^ m * t ^ (sparseExponent * rho)
  have logPaid : 1 ≤ t ^ (sparseExponent * rho) :=
    Real.one_le_rpow logOne (by
      dsimp only [sparseExponent, rho]
      positivity)
  have envelopePositive : 0 ≤ envelope :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  have base : (8 : ℝ) ^ m ≤ envelope := by
    have power := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8)
      (by norm_num : (8 : ℝ) ≤ 2097152) m
    have enlarged := mul_le_mul_of_nonneg_left logPaid
      (by positivity : 0 ≤ (2097152 : ℝ) ^ m)
    exact power.trans (by simpa only [one_mul, mul_one, envelope] using enlarged)
  have sparseActual : ∀ T : (q97ActualNonweakProfileNative N A).incidence.proposition1217Tally,
      (((q1217ActualSparseWitnessSplitting
        (p1218_actual_output_splittingData N.data N.wellFormed A true D) T k).numCases *
          8 ^ m : ℕ) : ℝ) ≤ envelope := by
    intro T
    exact sparsePaid parameters compatible sameL sameGamma sparseSmall ell source
      lowest highest lifespans carrier clauseB forests N trace R upper lower originalD originalEpsilon A T
  let F := q97ActualNonweakProfileNative N A
  let wf := generalCutOutputData_wellFormed N.data N.wellFormed A true
  have nativeCost : profile.numCases = 32 ^ F.incidence.atomCount :=
    (q1217_actual_weak_splitting_measurable_and_numCases F.incidence
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
      (p1218_actual_output_splittingData N.data N.wellFormed A true D)).2.1
  have profilePaid : profile.numCases ≤ 256 ^ m := by
    rw [nativeCost]
    exact (Nat.pow_le_pow_right (by norm_num)
      (band_atoms_le_original source.molecule N trace A)).trans
      (Nat.pow_le_pow_left (by norm_num : 32 ≤ 256) _)
  have slots (e : E.Branch) :
      (∑ code : Fin profile.numCases,
        ∑ branch : (CutStaged.normalize (phases e code)).Branch,
          ((programs e code branch).subCases : ℝ)) ≤ (256 : ℝ) ^ m * envelope := by
    calc
      _ ≤ ∑ _code : Fin profile.numCases, envelope := by
        apply Finset.sum_le_sum
        intro code _member
        exact real_actor_sum source.molecule N trace full R upper.zetaU A D parameters.L
          freeGain k (phases e code) (programs e code) (actors e code) envelope base sparseActual
      _ = (profile.numCases : ℝ) * envelope := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (256 : ℝ) ^ m * envelope :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast profilePaid) envelopePositive
  have original := originalPaid parameters compatible sameL sameGamma originalSmall ell family source
    lowest highest lifespans carrier clauseB forests input originalD N.data trace
  calc
    _ ≤ ∑ _e : E.Branch, (256 : ℝ) ^ m * envelope :=
      Finset.sum_le_sum (fun e _ => slots e)
    _ = (E.subCases : ℝ) * ((256 : ℝ) ^ m * envelope) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_branch]
    _ ≤ (68719476736 : ℝ) ^ m * t ^ (constants.cStar * rho) :=
      paid_product m E.subCases rho t originalExponent sparseExponent constants.cStar
        ((256 : ℝ) ^ m * envelope) (mul_nonneg (by positivity) envelopePositive)
        (Nat.cast_nonneg _) logOne exponent original le_rfl

end
end Boltzmann.HardSphere.Proposition97Qualified
