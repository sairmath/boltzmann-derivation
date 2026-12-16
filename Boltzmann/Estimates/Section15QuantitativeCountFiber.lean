module

public import Boltzmann.Estimates.Section15QuantitativeCountCard

/-!
# Section 15 count: the `ρ'`/`κ` class count on the gain-preserving quotient

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1. For `M ∈ F^{trc.err}_{Λ_ℓ}` with
`r(M) = [s]`, `ρ'` is "(7.1), but only summing `s_{ℓ'}` and `R_{ℓ'}` for
`ℓ' ≤ ℓ − 1`" and `κ` is "the number of root particle lines that have an atom
in `M_ℓ`". The number of choices of the lower layers, initial links and
merges is `C^{|M|} |log ε|^{C* ρ}`, and the number of choices of `M_ℓ`
("`s − κ` empty ends (with fixed labels) plus a graph") is
`C^{|M|} |log ε|^{C*(1+κ)}`. Proposition 7.2 and Part 2 of its proof are on
printed page 63.

Main theorem `truncationKappa_counting`. Take any predicate on decorated
molecules whose members satisfy `TruncationCountClauses` for the natural-cap
parameters `parameters.fParameters ell`; these clauses omit (1d). Take the
gain-preserving Definition 3.3 classes with literal root labels `H`. Then the
classes with `|M| = m`, `ρ' = rhoPrime` and `κ = kappa` form a finite set of
size at most

  `(3125·2^33)^m · |log ε|^{K(ρ' + 1 + κ)}`,

where `K = truncationCountingExponent parameters h` is explicit. It depends
only on `L`, `scaleDimension`, `Γ` and the root-label exponent `h`; it is
linear in `Γ` through the top rank `R_ℓ ≤ 2Γ`. Here `ρ'` uses the corrected
`H₀` count `initialSupportParticleNumber`, which includes the initial gains.

The plain corrected truncation predicate supplies the clauses through
`truncationCountClauses_ofMolecule`. FRONT's unpublished positive-layer
predicate is not imported.

Nonclaims: this is not Proposition 6.3, not equation (3.20) and not an
integral estimate; the carrier is not FRONT's; no representative or class
count is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeCount

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-! ## The gain-preserving class fiber -/

/-- Representatives of a predicate with literal root labels `H`. -/
abbrev TruncationRootRepresentative (predicate : InitialGainMolecule → Prop) (H : Finset ℕ) :=
  {M : InitialGainMolecule // predicate M ∧ M.molecule.labels.rootLabelSet M.molecule.data.layers = H}

/-- Their gain-preserving Definition 3.3 classes. -/
abbrev TruncationRootClass (predicate : InitialGainMolecule → Prop) (H : Finset ℕ) :=
  Quotient (Setoid.comap
    (Subtype.val : TruncationRootRepresentative predicate H → InitialGainMolecule)
    initialGainMoleculeSetoid)

/-- The classes with `|M| = m`, `ρ' = rhoPrime` and `κ = kappa`, witnessed by
one representative. -/
abbrev TruncationKappaFiber (predicate : InitialGainMolecule → Prop) (H : Finset ℕ)
    (m rhoPrime kappa : ℕ) :=
  {cls : TruncationRootClass predicate H //
    ∃ M : TruncationRootRepresentative predicate H, Quotient.mk _ M = cls ∧
      M.1.molecule.data.incidence.atomCount = m ∧ truncationLowerRho M.1 = rhoPrime ∧
        truncationTopKappa M.1 = kappa}

/-- The explicit logarithmic exponent of the count, with
`e = proposition104SizeExponent + 1` and `b = e + L + 3`. -/
def truncationCountingExponent (parameters : Proposition325Parameters) (h : ℕ) : ℕ :=
  let e := parameters.proposition104SizeExponent + 1
  let b := e + parameters.L + 3
  kappaCodeExponent e h (2 * parameters.Gamma) +
    ((e + 1) * parameters.L + (b + 3) * parameters.L + (b + h + 2) * parameters.L + (b + 1))

/-! ## Natural-cap size bounds of the truncation carrier -/

section Size

variable (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
variable (ell : PositiveCumulantLayerIndex parameters.L)

include dimension in
private theorem layer_line_le {k : ℕ} (member : k ∈ Finset.Icc 1 ell.1) :
    (parameters.fParameters ell).section15TruncationLayerLineBound k ≤
      3 * parameters.A parameters.L ^ parameters.layerSizeExponent := by
  have kL : k ≤ parameters.L := (Finset.mem_Icc.mp member).2.trans (Finset.mem_Icc.mp ell.2).2
  have ellL : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
  unfold MoleculeData.Definition320Parameters.section15TruncationLayerLineBound
  split_ifs with top
  · have product := parameters.A_mul_Lambda_le dimension ellL
    have positive := parameters.A_positive ell.1 ellL
    change 3 * parameters.Lambda ell.1 ≤ _
    have lambda : parameters.Lambda ell.1 ≤ parameters.A ell.1 * parameters.Lambda ell.1 :=
      Nat.le_mul_of_pos_left _ positive
    omega
  · have square := parameters.A_mul_Lambda_sq_le dimension kL
    change parameters.A k * parameters.Lambda k ^ 2 ≤ _
    omega

include dimension in
private theorem layer_atom_le {k : ℕ} (member : k ∈ Finset.Icc 1 ell.1) :
    (parameters.fParameters ell).section15TruncationLayerAtomBound k ≤
      3 * parameters.A parameters.L ^ parameters.layerSizeExponent * (parameters.Gamma + 2) := by
  have kL : k ≤ parameters.L := (Finset.mem_Icc.mp member).2.trans (Finset.mem_Icc.mp ell.2).2
  have ellL : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
  have terminal : 1 ≤ parameters.A parameters.L ^ parameters.layerSizeExponent :=
    Nat.one_le_pow _ _ parameters.one_le_A_terminal
  unfold MoleculeData.Definition320Parameters.section15TruncationLayerAtomBound
  split_ifs with top
  · have product := parameters.A_mul_Lambda_le dimension ellL
    have positive := parameters.A_positive ell.1 ellL
    change 3 * parameters.Lambda ell.1 + 2 * parameters.Gamma ≤ _
    have lambda : parameters.Lambda ell.1 ≤ parameters.A ell.1 * parameters.Lambda ell.1 :=
      Nat.le_mul_of_pos_left _ positive
    nlinarith
  · have square := parameters.A_mul_Lambda_sq_le dimension kL
    have linear := parameters.A_mul_Lambda_le dimension kL
    change parameters.A k * parameters.Lambda k ^ 2 * (1 + parameters.Gamma) +
      parameters.A k * parameters.Lambda k ≤ _
    nlinarith

include dimension in
private theorem lineBound_le :
    (parameters.fParameters ell).section15TruncationLineBound ≤
      ell.1 * (3 * parameters.A parameters.L ^ parameters.layerSizeExponent) := by
  unfold MoleculeData.Definition320Parameters.section15TruncationLineBound
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 ell.1, 3 * parameters.A parameters.L ^ parameters.layerSizeExponent :=
      Finset.sum_le_sum fun k member => layer_line_le parameters dimension ell member
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

include dimension in
private theorem atomBound_le :
    (parameters.fParameters ell).section15TruncationAtomBound ≤
      ell.1 * (3 * parameters.A parameters.L ^ parameters.layerSizeExponent *
        (parameters.Gamma + 2)) := by
  unfold MoleculeData.Definition320Parameters.section15TruncationAtomBound
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 ell.1,
        3 * parameters.A parameters.L ^ parameters.layerSizeExponent * (parameters.Gamma + 2) :=
      Finset.sum_le_sum fun k member => layer_atom_le parameters dimension ell member
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

variable (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)

include dimension small in
/-- The line cap of the reader is at most `|log ε|^{e}`, `e = proposition104SizeExponent + 1`. -/
theorem truncationLineBound_cast_le :
    ((parameters.fParameters ell).section15TruncationLineBound : ℝ) ≤
      |Real.log parameters.epsilon| ^ (parameters.proposition104SizeExponent + 1) := by
  set q := |Real.log parameters.epsilon|
  have large : 2 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have one : 1 ≤ q := by linarith
  have three : (3 : ℝ) ≤ q ^ 2 := by nlinarith
  calc
    _ ≤ ((ell.1 * (3 * parameters.A parameters.L ^ parameters.layerSizeExponent) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (lineBound_le parameters dimension ell)
    _ = (ell.1 : ℝ) * (3 * ((parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ)) := by
      push_cast
      ring
    _ ≤ q ^ parameters.L * (q ^ 2 * q ^ parameters.layerSizeExponent) := by
      apply mul_le_mul (parameters.layerIndex_cast_le_log_pow large ell) _ (by positivity)
        (by positivity)
      exact mul_le_mul three (parameters.A_terminal_pow_cast_le_log_pow _) (by positivity)
        (by positivity)
    _ = q ^ (parameters.L + parameters.layerSizeExponent + 2) := by
      rw [← pow_add, ← pow_add]
      ring_nf
    _ ≤ _ := by
      apply pow_le_pow_right₀ one
      unfold Proposition325Parameters.proposition104SizeExponent
      omega

include dimension small in
/-- The atom count of the carrier is at most `|log ε|^{e}`. -/
theorem truncationAtomBound_cast_le :
    ((parameters.fParameters ell).section15TruncationAtomBound : ℝ) ≤
      |Real.log parameters.epsilon| ^ (parameters.proposition104SizeExponent + 1) := by
  set q := |Real.log parameters.epsilon|
  have large : 2 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have one : 1 ≤ q := by linarith
  have three : (3 : ℝ) ≤ q ^ 2 := by nlinarith
  have gamma : ((parameters.Gamma + 2 : ℕ) : ℝ) ≤ q := by
    push_cast
    exact small
  calc
    _ ≤ ((ell.1 * (3 * parameters.A parameters.L ^ parameters.layerSizeExponent *
        (parameters.Gamma + 2)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (atomBound_le parameters dimension ell)
    _ = (ell.1 : ℝ) * (3 * ((parameters.A parameters.L ^ parameters.layerSizeExponent : ℕ) : ℝ) *
        ((parameters.Gamma + 2 : ℕ) : ℝ)) := by
      push_cast
      ring
    _ ≤ q ^ parameters.L * (q ^ 2 * q ^ parameters.layerSizeExponent * q) := by
      apply mul_le_mul (parameters.layerIndex_cast_le_log_pow large ell) _ (by positivity)
        (by positivity)
      exact mul_le_mul (mul_le_mul three (parameters.A_terminal_pow_cast_le_log_pow _)
        (by positivity) (by positivity)) gamma (by positivity) (by positivity)
    _ = q ^ (parameters.L + parameters.layerSizeExponent + 3) := by
      rw [← pow_add, ← pow_succ, ← pow_add]
      ring_nf
    _ ≤ _ := by
      apply pow_le_pow_right₀ one
      unfold Proposition325Parameters.proposition104SizeExponent
      omega

end Size

/-! ## Page-178 arithmetic on the logarithmic scale -/

section Arithmetic

/-- `ρ' ≤ |log ε|^{e+L+3}` from the raw bound on (7.1) by the line, layer and
atom counts. -/
private theorem rhoPrime_le_log_pow (parameters : Proposition325Parameters)
    (large : 2 ≤ |Real.log parameters.epsilon|) (e : ℕ) {rho lines layers atoms : ℕ}
    (raw : rho ≤ lines + layers * (4 * atoms + 2 * lines))
    (lineBound : (lines : ℝ) ≤ |Real.log parameters.epsilon| ^ e)
    (layerBound : (layers : ℝ) ≤ |Real.log parameters.epsilon| ^ parameters.L)
    (atomBound : (atoms : ℝ) ≤ |Real.log parameters.epsilon| ^ e) :
    (rho : ℝ) ≤ |Real.log parameters.epsilon| ^ (e + parameters.L + 3) := by
  set q := |Real.log parameters.epsilon| with qDef
  have one : 1 ≤ q := by linarith
  have qPowOne : ∀ n : ℕ, 1 ≤ q ^ n := fun n => one_le_pow₀ one
  have castRaw : (rho : ℝ) ≤ (lines : ℝ) + (layers : ℝ) * (4 * (atoms : ℝ) + 2 * (lines : ℝ)) := by
    exact_mod_cast raw
  have cube : (2 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) large 3
  have seven : (7 : ℝ) ≤ q ^ 3 := by norm_num at cube; linarith
  calc
    (rho : ℝ) ≤ _ := castRaw
    _ ≤ q ^ e + q ^ parameters.L * (4 * q ^ e + 2 * q ^ e) := by gcongr
    _ ≤ 7 * q ^ (e + parameters.L) := by
      have grow : q ^ e ≤ q ^ e * q ^ parameters.L :=
        le_mul_of_one_le_right (by positivity) (qPowOne _)
      have regroup : q ^ parameters.L * (4 * q ^ e + 2 * q ^ e) =
          6 * (q ^ e * q ^ parameters.L) := by ring
      rw [pow_add q e parameters.L, regroup]
      linarith
    _ ≤ q ^ 3 * q ^ (e + parameters.L) :=
      mul_le_mul_of_nonneg_right seven (by positivity)
    _ = q ^ (e + parameters.L + 3) := by rw [← pow_add]; ring_nf

/-- The numerical profiles of `kappaProfile_card_le` cost at most
`|log ε|^{(e+1)L + (b+3)L + (b+h+2)L + (b+1)}`. -/
private theorem profileCount_le_log_pow (parameters : Proposition325Parameters)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    {L : ℕ} (ell : PositiveCumulantLayerIndex L) (ellL : ell.1 ≤ parameters.L)
    (e b h : ℕ) {m rhoPrime s total : ℕ}
    (atoms : (m : ℝ) ≤ |Real.log parameters.epsilon| ^ e)
    (rhoBound : (rhoPrime : ℝ) ≤ |Real.log parameters.epsilon| ^ b)
    (labels : (s : ℝ) ≤ |Real.log parameters.epsilon| ^ h)
    (bound : total ≤ (m + 1) ^ ell.1 * ((rhoPrime + 2 * parameters.Gamma + 1) ^ ell.1 *
      ((rhoPrime + s + 1) ^ ell.1 * (rhoPrime + 1)))) :
    (total : ℝ) ≤ |Real.log parameters.epsilon| ^
      ((e + 1) * parameters.L + (b + 3) * parameters.L + (b + h + 2) * parameters.L +
        (b + 1)) := by
  set q := |Real.log parameters.epsilon| with qDef
  have large : 2 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  have one : 1 ≤ q := by linarith
  have qPowOne : ∀ n : ℕ, 1 ≤ q ^ n := fun n => one_le_pow₀ one
  have count := Nat.cast_le (α := ℝ).mpr bound
  push_cast at count
  have power : ∀ (base : ℝ) (c : ℕ), base ≤ q ^ c → 0 ≤ base →
      base ^ ell.1 ≤ q ^ (c * parameters.L) := by
    intro base c bound nonnegative
    calc
      base ^ ell.1 ≤ (q ^ c) ^ ell.1 := pow_le_pow_left₀ nonnegative bound _
      _ ≤ (q ^ c) ^ parameters.L := pow_le_pow_right₀ (qPowOne c) ellL
      _ = _ := (pow_mul _ _ _).symm
  have atomPart : (m : ℝ) + 1 ≤ q ^ (e + 1) := by
    rw [pow_succ]
    nlinarith [qPowOne e]
  have gammaPart : 2 * (parameters.Gamma : ℝ) + 1 ≤ q ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) parameters.Gamma]
  have capPart : (rhoPrime : ℝ) + 2 * (parameters.Gamma : ℝ) + 1 ≤ q ^ (b + 3) := by
    have first : q ^ b ≤ q ^ (b + 2) := pow_le_pow_right₀ one (by omega)
    have second : q ^ 2 ≤ q ^ (b + 2) := pow_le_pow_right₀ one (by omega)
    calc
      _ ≤ q ^ b + q ^ 2 := by linarith
      _ ≤ q ^ (b + 2) * 2 := by linarith
      _ ≤ q ^ (b + 2) * q := mul_le_mul_of_nonneg_left large (by positivity)
      _ = _ := (pow_succ _ _).symm
  have rootPart : (rhoPrime : ℝ) + s + 1 ≤ q ^ (b + h + 2) := by
    have first : q ^ b ≤ q ^ (b + h) := pow_le_pow_right₀ one (by omega)
    have second : q ^ h ≤ q ^ (b + h) := pow_le_pow_right₀ one (by omega)
    have third : (1 : ℝ) ≤ q ^ (b + h) := qPowOne _
    have four : (3 : ℝ) ≤ q ^ 2 := by nlinarith
    calc
      _ ≤ q ^ (b + h) * 3 := by linarith
      _ ≤ q ^ (b + h) * q ^ 2 := mul_le_mul_of_nonneg_left four (by positivity)
      _ = _ := by rw [← pow_add]
  have initialPart : (rhoPrime : ℝ) + 1 ≤ q ^ (b + 1) := by
    rw [pow_succ]
    nlinarith [qPowOne b]
  calc
    _ ≤ _ := count
    _ ≤ q ^ ((e + 1) * parameters.L) * (q ^ ((b + 3) * parameters.L) *
        (q ^ ((b + h + 2) * parameters.L) * q ^ (b + 1))) := by
      gcongr
      · exact power _ _ atomPart (by positivity)
      · exact power _ _ capPart (by positivity)
      · exact power _ _ rootPart (by positivity)
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring

end Arithmetic

/-! ## The class count -/

section Count

variable (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
variable (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
variable (ell : PositiveCumulantLayerIndex parameters.L)
variable (predicate : InitialGainMolecule → Prop)
variable (clauses : ∀ M, predicate M → TruncationCountClauses (parameters.fParameters ell) M)
variable (H : Finset ℕ) (m rhoPrime kappa : ℕ)

private theorem topRank_le {source : InitialGainMolecule}
    (sourceClauses : TruncationCountClauses (parameters.fParameters ell) source) :
    (source.molecule.layerRecollisionNumber source.molecule.data.layers.bounds.top).toNat ≤
      2 * parameters.Gamma := by
  have rank := sourceClauses.top.2.2.2.1
  exact Int.toNat_le.mpr rank

/-- The real scales used only to index the existing recovery interface. -/
private abbrev indexScales : RealScaleSequence :=
  RealScaleSequence.ofParameters parameters.scaleDimension parameters.L parameters.epsilon

private def representative (fiber : TruncationKappaFiber predicate H m rhoPrime kappa) :
    TruncationRootRepresentative predicate H :=
  Classical.choose fiber.2

private theorem representative_spec (fiber : TruncationKappaFiber predicate H m rhoPrime kappa) :
    Quotient.mk _ (representative predicate H m rhoPrime kappa fiber) = fiber.1 ∧
      (representative predicate H m rhoPrime kappa fiber).1.molecule.data.incidence.atomCount = m ∧
        truncationLowerRho (representative predicate H m rhoPrime kappa fiber).1 = rhoPrime ∧
          truncationTopKappa (representative predicate H m rhoPrime kappa fiber).1 = kappa :=
  Classical.choose_spec fiber.2

include clauses in
private theorem representative_input (fiber : TruncationKappaFiber predicate H m rhoPrime kappa) :
    TruncationInput (L := (indexScales parameters).layers) ell
      (representative predicate H m rhoPrime kappa fiber).1
      (parameters.fParameters ell).section15TruncationLineBound :=
  (clauses _ (representative predicate H m rhoPrime kappa fiber).2.1).input rfl _
    (clauses _ (representative predicate H m rhoPrime kappa fiber).2.1).lineCount_le

/-- The reduced reader of the canonical representative of each class. -/
private def classReader (fiber : TruncationKappaFiber predicate H m rhoPrime kappa) :
    KappaCountCarrier (L := (indexScales parameters).layers) ell m rhoPrime kappa
      (2 * parameters.Gamma) (parameters.fParameters ell).section15TruncationLineBound H :=
  kappaReader (scales := indexScales parameters)
    (representative_input parameters ell predicate clauses H m rhoPrime kappa fiber)
    (representative predicate H m rhoPrime kappa fiber).2.2
    (representative_spec predicate H m rhoPrime kappa fiber).2.1
    (representative_spec predicate H m rhoPrime kappa fiber).2.2.1
    (representative_spec predicate H m rhoPrime kappa fiber).2.2.2
    (topRank_le parameters ell (clauses _ (representative predicate H m rhoPrime kappa fiber).2.1))

private theorem classReader_injective :
    Function.Injective (classReader parameters ell predicate clauses H m rhoPrime kappa) := by
  intro first second same
  have equivalent := kappaReader_equivalent
    (representative_input parameters ell predicate clauses H m rhoPrime kappa first)
    (representative_input parameters ell predicate clauses H m rhoPrime kappa second)
    _ _ _ _ _ _ _ _ _ _ same
  apply Subtype.ext
  rw [← (representative_spec predicate H m rhoPrime kappa first).1,
    ← (representative_spec predicate H m rhoPrime kappa second).1]
  exact Quotient.sound equivalent

include dimension small clauses in
/-- Page 178: the number of gain-preserving `F^{trc.err}` classes with roots
`H`, `|M| = m`, `ρ' = rhoPrime` and `κ = kappa`. -/
theorem truncationKappa_counting (h : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ h) :
    Finite (TruncationKappaFiber predicate H m rhoPrime kappa) ∧
      (Nat.card (TruncationKappaFiber predicate H m rhoPrime kappa) : ℝ) ≤
        (3125 * 2 ^ 33 : ℝ) ^ m *
          |Real.log parameters.epsilon| ^
            (truncationCountingExponent parameters h * (rhoPrime + 1 + kappa)) := by
  set q := |Real.log parameters.epsilon| with qDef
  have large : 2 ≤ q := by
    have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  by_cases inhabited : Nonempty (TruncationKappaFiber predicate H m rhoPrime kappa)
  swap
  · haveI : IsEmpty (TruncationKappaFiber predicate H m rhoPrime kappa) :=
      not_nonempty_iff.mp inhabited
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  obtain ⟨fiber⟩ := inhabited
  set e := parameters.proposition104SizeExponent + 1 with eDef
  set b := e + parameters.L + 3 with bDef
  let source := (representative predicate H m rhoPrime kappa fiber).1
  have sourceClauses := clauses _ (representative predicate H m rhoPrime kappa fiber).2.1
  have facts := representative_spec predicate H m rhoPrime kappa fiber
  have lines : (((parameters.fParameters ell).section15TruncationLineBound : ℕ) : ℝ) ≤ q ^ e :=
    truncationLineBound_cast_le parameters dimension ell small
  have atomsCap : (source.molecule.data.incidence.atomCount : ℝ) ≤ q ^ e :=
    (Nat.cast_le.mpr sourceClauses.atomCount_le).trans
      (truncationAtomBound_cast_le parameters dimension ell small)
  have lineCountCap : (source.molecule.data.incidence.lineCount : ℝ) ≤ q ^ e :=
    (Nat.cast_le.mpr sourceClauses.lineCount_le).trans lines
  have atoms : (m : ℝ) ≤ q ^ e := by
    rw [← facts.2.1]
    exact atomsCap
  have layerCard : Fintype.card (AtomLayer source.molecule.data.layers.bounds) = ell.1 := by
    rw [LayerBounds.card_atomLayer, sourceClauses.lowest, sourceClauses.highest]
    change ell.1 + 1 - 1 = ell.1
    omega
  have layerBound : (Fintype.card (AtomLayer source.molecule.data.layers.bounds) : ℝ) ≤
      q ^ parameters.L := by
    rw [layerCard]
    exact parameters.layerIndex_cast_le_log_pow large ell
  have lower : rhoPrime ≤ source.definition71Rho := by
    rw [definition71Rho_eq_truncationLowerRho, facts.2.2.1]
    omega
  have rhoBound : (rhoPrime : ℝ) ≤ q ^ b :=
    rhoPrime_le_log_pow parameters large e (lower.trans source.definition71Rho_le_original_counts)
      lineCountCap layerBound atomsCap
  have profiles := profileCount_le_log_pow parameters small ell (Finset.mem_Icc.mp ell.2).2
    e b h atoms rhoBound labels
    (kappaProfile_card_le (L := (indexScales parameters).layers) ell m rhoPrime H.card
      (2 * parameters.Gamma))
  obtain ⟨finite, carrier⟩ := kappaCountCarrier_card_le (L := (indexScales parameters).layers) ell
    (m := m) (rhoPrime := rhoPrime) (kappa := kappa) (cap := 2 * parameters.Gamma)
    (P := (parameters.fParameters ell).section15TruncationLineBound) (H := H)
    q large e h _ lines atoms labels profiles
  have injective := classReader_injective parameters ell predicate clauses H m rhoPrime kappa
  refine ⟨Finite.of_injective _ injective, ?_⟩
  calc
    _ ≤ (Nat.card (KappaCountCarrier (L := (indexScales parameters).layers) ell m rhoPrime kappa
        (2 * parameters.Gamma) (parameters.fParameters ell).section15TruncationLineBound H) : ℝ) :=
      Nat.cast_le.mpr (Nat.card_le_card_of_injective _ injective)
    _ ≤ _ := carrier
    _ = _ := by
      unfold truncationCountingExponent
      rfl

end Count

end
end Boltzmann.Estimates.Section15QuantitativeCount
