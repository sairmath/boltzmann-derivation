module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateCore
public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope
public import Boltzmann.Combinatorics.FiniteMultigraph
public import Boltzmann.Molecule.Cutting.Prop1217Proof

/-!
# Size bounds for the per-class (14.28) summation (node B5)

Locked arXiv:2408.07818v3, Section 14.3 (the number of input factors is the
number `|M|_p` of particle lines, and `|M|_p ≤ |M| + 1` for a connected
molecule), Definition 7.1 (the quantity `rho` of (7.1)) and (1.32) (the caps
`A_ell`, `Lambda_ell` are powers of `A_L = |log eps|`).

* `lineCount_le_atomCount_add_one`: a connected single-root molecule has at
  most one more particle line than atoms (the line/collision graph has one
  component and `#lines ≤ #atoms + #components`);
* `definition71Rho_le_of_single_layer`: for a molecule of one layer,
  Definition 7.1's `rho` is at most `3 |M|_p + 2 |M|`;
* `card_le_atomCount`: the gain blocks of a package inject into the atoms
  (each block's first `{33A}` pair has its own first atom);
* `cap_le_log_pow`: the caps `A_ell` are at most `|log eps|^{(100 d^2)^(L - ell)}`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical
open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

/-- **Lines of a connected single-root molecule.** -/
theorem lineCount_le_atomCount_add_one (M : LabeledMolecule)
    (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line) :
    M.data.incidence.lineCount ≤ M.data.incidence.atomCount + 1 := by
  have componentCard : Fintype.card (M.data.incidence.lineCollisionGraph
      M.wellFormed.atomsHaveTwoBottomPorts).Component ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro first second
    obtain ⟨a, rfl⟩ := Quotient.exists_rep first
    obtain ⟨b, rfl⟩ := Quotient.exists_rep second
    have same : (M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).SameComponent a b := by
      apply (M.data.incidence.sameComponent_lineCollision_iff_moleculeComponentOfLine_eq
        M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
        M.wellFormed.atomsHaveTwoBottomPorts a b).mpr
      have left := connected a
      have right := connected b
      exact left.symm.trans right
    exact ((M.data.incidence.lineCollisionGraph M.wellFormed.atomsHaveTwoBottomPorts).componentOf_eq_iff
      a b).mpr same
  have vertices := (M.data.incidence.lineCollisionGraph
    M.wellFormed.atomsHaveTwoBottomPorts).card_vertex_le_card_edge_add_card_component
  have lines : Fintype.card M.data.incidence.Line = M.data.incidence.lineCount := Identity.card
  have atoms : Fintype.card M.data.incidence.Atom = M.data.incidence.atomCount := Identity.card
  omega

/-- **Definition 7.1's `rho` of a one-layer molecule.** -/
theorem definition71Rho_le_of_single_layer (M : LabeledMolecule)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi) :
    M.definition71Rho ≤ 3 * M.data.incidence.lineCount + 2 * M.data.incidence.atomCount := by
  classical
  have oneLayer : Fintype.card (AtomLayer M.data.layers.bounds) = 1 := by
    rw [LayerBounds.card_atomLayer, singleLayer]
    omega
  have linked := M.initialLinkParticleNumber_le_lineCount
  have crossing : ∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer ≤
      M.data.incidence.lineCount := by
    calc
      ∑ layer : AtomLayer M.data.layers.bounds, M.layerCrossingNumber layer
          ≤ ∑ _layer : AtomLayer M.data.layers.bounds, M.data.incidence.lineCount := by
            apply Finset.sum_le_sum
            intro layer _
            unfold LabeledMolecule.layerCrossingNumber
            calc
              (M.data.layers.linesCrossingAt layer).card ≤ Fintype.card M.data.incidence.Line :=
                Finset.card_le_univ _
              _ = M.data.incidence.lineCount := Identity.card
      _ = M.data.incidence.lineCount := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, oneLayer, one_mul]
  have recollision : ∑ layer : AtomLayer M.data.layers.bounds,
      (M.layerRecollisionNumber layer).toNat ≤ M.data.incidence.edgeCount := by
    calc
      ∑ layer : AtomLayer M.data.layers.bounds, (M.layerRecollisionNumber layer).toNat
          ≤ ∑ _layer : AtomLayer M.data.layers.bounds, M.data.incidence.edgeCount :=
            Finset.sum_le_sum fun layer _ => M.layerRecollisionNumber_toNat_le_edgeCount layer
      _ = M.data.incidence.edgeCount := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, oneLayer, one_mul]
  have edges := M.data.incidence.card_edge_eq_two_mul_card_atom_add_card_line
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts
  have edgeCard : Fintype.card M.data.incidence.Edge = M.data.incidence.edgeCount := Identity.card
  have lineCard : Fintype.card M.data.incidence.Line = M.data.incidence.lineCount := Identity.card
  have atomCard : Fintype.card M.data.incidence.Atom = M.data.incidence.atomCount := Identity.card
  unfold LabeledMolecule.definition71Rho
  omega

/-- **The gain blocks inject into the atoms.** Each gain block's first `{33A}`
pair has a first atom, and the blocks' recorded rows are disjoint. -/
theorem card_le_atomCount {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition94Variables d data.incidence)} {I : Type} [Fintype I]
    (pkg : Section14GainPackage data epsilon support I) :
    Fintype.card I ≤ data.incidence.atomCount := by
  let row := fun i : I => ((pkg.pairs i).remaining, ({(pkg.pairs i).firstAtom, (pkg.pairs i).secondAtom} :
    Finset data.incidence.Atom))
  have inBlock (i : I) : row i ∈ (pkg.blocks (pkg.index i)).steps :=
    (congrArg (fun steps => row i ∈ steps) (pkg.pairs i).record).mpr
      (List.mem_append_right _ List.mem_cons_self)
  have disjoint := q1217_run_pairwise_disjoint pkg.tally.toproposition1217Run
  rw [pkg.record, List.pairwise_flatten] at disjoint
  have injective : Function.Injective (fun i : I => (pkg.pairs i).firstAtom) := by
    intro i j same
    by_contra different
    have indices : pkg.index i ≠ pkg.index j := fun equal => different (pkg.index.injective equal)
    have apart : Disjoint (row i).2 (row j).2 := by
      rcases lt_or_gt_of_ne indices with order | order
      · exact (List.pairwise_ofFn.mp disjoint.2 order) _ (inBlock i) _ (inBlock j)
      · exact ((List.pairwise_ofFn.mp disjoint.2 order) _ (inBlock j) _ (inBlock i)).symm
    apply Finset.disjoint_left.mp apart (Finset.mem_insert_self (pkg.pairs i).firstAtom _)
    simp only [row] at *
    rw [same]
    exact Finset.mem_insert_self _ _
  have card := Fintype.card_le_of_injective _ injective
  have atomCard : Fintype.card data.incidence.Atom = data.incidence.atomCount := Identity.card
  omega

/-- **The caps of (1.32) are powers of `|log eps|`.** -/
theorem cap_le_log_pow (p : Proposition325Parameters) (d : ℕ) (compatible : p.DimensionCompatible d) :
    ∀ k : ℕ, ∀ ell : ℕ, ell + k = p.L →
      (p.A ell : ℝ) ≤ |Real.log p.epsilon| ^ ((100 * d ^ 2) ^ k) := by
  intro k
  induction k with
  | zero =>
      intro ell sum
      rw [add_zero] at sum
      subst sum
      simpa using p.A_terminal_cast_le_log
  | succ k ih =>
      intro ell sum
      have positive : 1 ≤ ell + 1 := by omega
      have bounded : ell + 1 ≤ p.L := by omega
      have previous := p.A_previous_eq (ell + 1) positive bounded
      have lambda := p.Lambda_eq (ell + 1) bounded
      simp only [Nat.add_sub_cancel] at previous
      have dimension : p.scaleDimension = d := compatible
      rw [lambda, dimension, ← pow_mul] at previous
      have step := ih (ell + 1) (by omega)
      have nonnegative : (0 : ℝ) ≤ (p.A (ell + 1) : ℝ) := Nat.cast_nonneg _
      calc
        (p.A ell : ℝ) = (p.A (ell + 1) : ℝ) ^ (10 * d * (10 * d)) := by
          rw [previous, Nat.cast_pow]
        _ ≤ (|Real.log p.epsilon| ^ ((100 * d ^ 2) ^ k)) ^ (10 * d * (10 * d)) :=
          pow_le_pow_left₀ nonnegative step _
        _ = |Real.log p.epsilon| ^ ((100 * d ^ 2) ^ (k + 1)) := by
          rw [← pow_mul]
          congr 1
          ring

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
