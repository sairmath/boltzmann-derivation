module

public import Boltzmann.HardSphere.ExactDefinition320FRootFiberFinite

/-!
# Definition 7.1 bookkeeping and an auxiliary natural-cap counting candidate

Source: printed pages 25--32, 62--64 and Definition 1.6(2)--(3), page 14,
of the locked arXiv:2408.07818v3. The crossing and integer recollision
counts, initial-link particle count and their sum implement Definition 7.1
on the existing labeled carrier. The paper application has lowest layer
one. Nonnegativity justifies Int.toNat. Fixed-size/rho sub-fibers retain
the original fixed-root quotient; corrected regular-F bounds prove their
finite range and finiteness.

IMPORTANT: Proposition325Parameters is the EXISTING natural-cap model.
It first takes floor(|log epsilon|), then raises that cap to powers.
This is not the paper's real recurrence (1.32) followed by exact
cardinality interpretation at each layer. No such equivalence is asserted.

The unproved NaturalCapUniformCountingStatement retains Fable's original
candidate unchanged apart from its name. Its single C is uniform even
in dimension, with no small-epsilon threshold or dimension-only Gamma
constraint. Definition 1.6 instead permits C to depend on dimension and
other fixed physical data and imposes sufficiently-small epsilon.
This candidate is NOT a frozen or proved literal Proposition 7.2.
No old/corrected F identification or quantitative theorem is added.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open scoped BigOperators

noncomputable section

namespace LabeledMolecule

/-- Definition 7.1: `s_ell' = |r(M_ell')|`, the number of particle lines
crossing into layer `ell'`. -/
def layerCrossingNumber (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) : ℕ :=
  (M.data.layers.linesCrossingAt layer).card

/-- Definition 7.1: `R_ell' = rho(M_ell')`, the Definition 3.13 recollision
number of the layer atom set `M_ell'`. -/
def layerRecollisionNumber (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) : ℤ :=
  M.data.incidence.recollisionNumber M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)

/-- Definition 7.1: `s_0 = |H_0|`, the number of particle lines whose bottom
end is involved in an initial link. -/
def initialLinkParticleNumber (M : LabeledMolecule) : ℕ := by
  classical
  exact (M.data.incidence.lineFinset.filter fun line =>
    M.data.LineHasInitialLink M.wellFormed line).card

/-- Equation (7.1): `rho = sum_{ell'=0}^{ell} s_ell' + sum_{ell'=1}^{ell} R_ell'`,
with the `ell' = 0` term `s_0 = |H_0|`. -/
def definition71Rho (M : LabeledMolecule) : ℕ :=
  M.initialLinkParticleNumber +
    ∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer +
    ∑ layer : AtomLayer M.data.layers.bounds,
      (M.layerRecollisionNumber layer).toNat

/-! ## Parameter bounds on the Definition 7.1 quantities -/

/-- Remark 3.14: every layer recollision number is nonnegative. -/
theorem layerRecollisionNumber_nonneg (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    0 ≤ M.layerRecollisionNumber layer :=
  M.data.incidence.recollisionNumber_nonneg _ _

/-- `s_0 <= |M|_p`: the linked lines are among all lines. -/
theorem initialLinkParticleNumber_le_lineCount (M : LabeledMolecule) :
    M.initialLinkParticleNumber ≤ M.data.incidence.lineCount := by
  classical
  unfold initialLinkParticleNumber
  rw [← M.data.incidence.card_lineFinset]
  exact Finset.card_filter_le _ _

/-- The number of induced bond components of an atom set is at most the
number of its atoms. -/
theorem _root_.Boltzmann.Molecule.RawIncidence.bondComponentNumber_le_card
    (M : RawIncidence) (A : Finset M.Atom) :
    M.bondComponentNumber A ≤ A.card := by
  classical
  unfold RawIncidence.bondComponentNumber
  rw [Fintype.card_eq_nat_card, ← M.card_atomIn A, Fintype.card_eq_nat_card]
  exact Nat.card_le_card_of_surjective (Quotient.mk (M.bondComponentSetoid A))
    (fun component => Quotient.exists_rep component)

/-- The bonds inside an atom set are among all edges. -/
theorem _root_.Boltzmann.Molecule.RawIncidence.bondNumberWithin_le_edgeCount
    (M : RawIncidence) (h : M.BondOrientationWellFormed) (A : Finset M.Atom) :
    M.bondNumberWithin h A ≤ M.edgeCount := by
  classical
  unfold RawIncidence.bondNumberWithin
  calc
    (M.bondsWithin h A).card ≤ Fintype.card M.BondEdge := Finset.card_le_univ _
    _ ≤ Fintype.card M.Edge := Fintype.card_subtype_le _
    _ = M.edgeCount := Identity.card

/-- `R_ell' <= #bond(M_ell') <= |E|`: Definition 3.13 with the component count
bounded by the atom count. -/
theorem layerRecollisionNumber_toNat_le_edgeCount (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (M.layerRecollisionNumber layer).toNat ≤ M.data.incidence.edgeCount := by
  have hcomponent := M.data.incidence.bondComponentNumber_le_card
    (M.data.layers.atomsAt layer)
  have hbond := M.data.incidence.bondNumberWithin_le_edgeCount
    M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)
  unfold layerRecollisionNumber RawIncidence.recollisionNumber
  omega

/-- The physical layer carrier has exactly `ellHi + 1 - ellLo` layers. -/
theorem _root_.Boltzmann.Molecule.LayerBounds.card_atomLayer (bounds : LayerBounds) :
    Fintype.card (AtomLayer bounds) = bounds.ellHi + 1 - bounds.ellLo := by
  change Fintype.card {layer : ℕ // layer ∈ Finset.Icc bounds.ellLo bounds.ellHi} = _
  rw [Fintype.card_of_subtype (Finset.Icc bounds.ellLo bounds.ellHi) (fun _ => Iff.rfl)]
  exact Nat.card_Icc _ _

/-- The displayed parameter bound on Definition 7.1's `rho` for a corrected
regular-`F` representative: `s_0 <= |M|_p`, `s_ell' <= A_ell'` (clause (1a)),
and `R_ell' <= |E|`, summed over the literal interval `[1 : ell]`. -/
def _root_.Boltzmann.Molecule.MoleculeData.Definition320Parameters.exactFRhoBound
    (parameters : MoleculeData.Definition320Parameters) : ℕ :=
  parameters.exactFLineBound +
    (∑ k ∈ Finset.Icc 1 parameters.ell, parameters.particleCap k) +
    parameters.ell * (4 * parameters.exactFAtomBound + parameters.exactFLineBound)

/-- Definition 7.1's `rho` of a corrected regular-`F` representative is bounded
by the displayed parameters; this is the input that reduces the sum over
fixed `rho` in Proposition 7.2 to finitely many values. -/
theorem definition71Rho_le_exactFRhoBound
    {parameters : MoleculeData.Definition320Parameters} {M : LabeledMolecule}
    (hF : MoleculeData.ExactIsFRepresentative parameters M) :
    M.definition71Rho ≤ parameters.exactFRhoBound := by
  classical
  have hlinked : M.initialLinkParticleNumber ≤ parameters.exactFLineBound :=
    le_trans M.initialLinkParticleNumber_le_lineCount hF.lineCount_le_exactFLineBound
  have hcrossing : ∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer ≤
      ∑ k ∈ Finset.Icc 1 parameters.ell, parameters.particleCap k := by
    calc
      ∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer
          ≤ ∑ layer : AtomLayer M.data.layers.bounds, parameters.particleCap layer.1 :=
            Finset.sum_le_sum fun layer _ => (hF.2.2.2.1 layer).1
      _ = ∑ k ∈ Finset.Icc M.data.layers.bounds.ellLo M.data.layers.bounds.ellHi,
            parameters.particleCap k :=
            LayerBounds.sum_atomLayer_eq_sum_Icc M.data.layers.bounds parameters.particleCap
      _ = ∑ k ∈ Finset.Icc 1 parameters.ell, parameters.particleCap k := by
            rw [hF.1, hF.2.1]
  have hrecollision : ∑ layer : AtomLayer M.data.layers.bounds,
      (M.layerRecollisionNumber layer).toNat ≤
      parameters.ell * (4 * parameters.exactFAtomBound + parameters.exactFLineBound) := by
    calc
      ∑ layer : AtomLayer M.data.layers.bounds, (M.layerRecollisionNumber layer).toNat
          ≤ ∑ _layer : AtomLayer M.data.layers.bounds, M.data.incidence.edgeCount :=
            Finset.sum_le_sum fun layer _ => M.layerRecollisionNumber_toNat_le_edgeCount layer
      _ = Fintype.card (AtomLayer M.data.layers.bounds) * M.data.incidence.edgeCount := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      _ = parameters.ell * M.data.incidence.edgeCount := by
            rw [LayerBounds.card_atomLayer, hF.1, hF.2.1, Nat.add_sub_cancel]
      _ ≤ parameters.ell * (4 * parameters.exactFAtomBound + parameters.exactFLineBound) :=
            Nat.mul_le_mul_left _ hF.edgeCount_le
  unfold definition71Rho MoleculeData.Definition320Parameters.exactFRhoBound
  omega

end LabeledMolecule

/-! ## Fixed-size, fixed-`rho` sub-fibers -/

/-- The classes of a fixed-root fiber of a Definition-3.20 quotient that have
a representative with `|M| = m` atoms and Definition-7.1 `rho = r`. -/
def Proposition72FixedSizeRhoFiber (predicate : LabeledMolecule → Prop)
    (H : Finset ℕ) (m r : ℕ) :=
  {moleculeClass : Definition320RootFiber predicate H //
    ∃ M : {M : LabeledMolecule // predicate M},
      Quotient.mk (representativeSetoid predicate) M = moleculeClass.1 ∧
        M.1.data.incidence.atomCount = m ∧
        M.1.definition71Rho = r}

/-- The corrected regular-`F` instance of the sub-fiber. -/
abbrev ExactDefinition320FFixedSizeRhoFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) (m r : ℕ) :=
  Proposition72FixedSizeRhoFiber (MoleculeData.ExactIsFRepresentative parameters) H m r

/-- Gate B2.2 makes every corrected regular-`F` sub-fiber finite. -/
instance instFiniteExactDefinition320FFixedSizeRhoFiber
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) (m r : ℕ) :
    Finite (ExactDefinition320FFixedSizeRhoFiber parameters H m r) := by
  letI : Finite (Definition320RootFiber (MoleculeData.ExactIsFRepresentative parameters) H) :=
    Finite.of_equiv _ (exactDefinition320FRootFiberEquivDefinition320RootFiber parameters H)
  exact Subtype.finite

/-- A sub-fiber with `m` above the atom bound or `r` above the `rho` bound is
empty: this is the finite range of the sum over `(|M|, rho)` in the proof of
Proposition 7.2. -/
theorem isEmpty_exactDefinition320FFixedSizeRhoFiber_of_lt
    (parameters : MoleculeData.Definition320Parameters) (H : Finset ℕ) (m r : ℕ)
    (hout : parameters.exactFAtomBound < m ∨ parameters.exactFRhoBound < r) :
    IsEmpty (ExactDefinition320FFixedSizeRhoFiber parameters H m r) := by
  refine ⟨fun fiber => ?_⟩
  obtain ⟨M, _, hatom, hrho⟩ := fiber.2
  rcases hout with hatomLt | hrhoLt
  · exact absurd (hatom ▸ M.2.atomCount_le_exactFAtomBound) (not_le.mpr hatomLt)
  · exact absurd (hrho ▸ LabeledMolecule.definition71Rho_le_exactFRhoBound M.2) (not_le.mpr hrhoLt)

/-! ## An unproved uniform natural-cap counting candidate -/

/-- Fable's original uniform counting candidate for the EXISTING natural-cap
quotient family, not a literal paper theorem. Its order is preserved:
C precedes d,L, Cstar follows them, and there is no epsilon-smallness
or Gamma-bound premise. The explicit Finite conjunct prevents totalized
Nat.card from standing for infinite counting. This Prop is not proved. -/
def Proposition72NaturalCapUniformCountingStatement
    (family : ∀ parameters : Proposition325Parameters,
      PositiveCumulantLayerIndex parameters.L → LabeledMolecule → Prop) : Prop :=
  ∃ C : ℕ, ∀ d L : ℕ, ∃ Cstar : ℕ,
    ∀ parameters : Proposition325Parameters,
      parameters.scaleDimension = d → parameters.L = L →
      ∀ (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (m r : ℕ),
        (H.card : ℝ) ≤ |Real.log parameters.epsilon| ^ Cstar →
        Finite (Proposition72FixedSizeRhoFiber (family parameters ell) H m r) ∧
          (Nat.card (Proposition72FixedSizeRhoFiber (family parameters ell) H m r) : ℝ) ≤
            (C : ℝ) ^ m * |Real.log parameters.epsilon| ^ (Cstar * r)

/-- The corrected regular-F family for the existing natural-cap parameters.
No equivalence with the paper's real-recurrence carrier is asserted. -/
def proposition72NaturalCapFamilyF (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) : LabeledMolecule → Prop :=
  MoleculeData.ExactIsFRepresentative (parameters.fParameters ell)

/-- The regular-F instance of the unproved uniform natural-cap candidate.
Only finiteness is supplied; its quantitative bound and any bridge to
the paper-facing Proposition 7.2 remain open. -/
def Proposition72NaturalCapUniformCountingStatementF : Prop :=
  Proposition72NaturalCapUniformCountingStatement proposition72NaturalCapFamilyF

/-- Finiteness holds for the corrected regular-F natural-cap family. -/
theorem proposition72NaturalCapFamilyF_fixedSizeRhoFiber_finite
    (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (H : Finset ℕ) (m r : ℕ) :
    Finite (Proposition72FixedSizeRhoFiber (proposition72NaturalCapFamilyF parameters ell) H m r) :=
  instFiniteExactDefinition320FFixedSizeRhoFiber (parameters.fParameters ell) H m r

end

end Boltzmann.Molecule
