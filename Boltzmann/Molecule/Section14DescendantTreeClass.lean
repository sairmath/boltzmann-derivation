module

public import Boltzmann.Molecule.Section14TreeClassEmbedding
public import Boltzmann.HardSphere.ExactDefinition320TFinite

/-!
# Definition 14.1: the original descendant-tree classes in (14.18)

After the paper's change to the first layer, this is the positive-order
M*_n family before the leading cutoff is imposed. Its representative
relation is the existing Definition 3.3 relation, with all original end
decorations retained and the paper's unique fixed-root end condition imposed. Finiteness follows by an injective inclusion in an
existing exact T quotient with a sufficiently large integer cutoff.
No exponential bound or binary-code injectivity is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical
noncomputable section

/-- The original positive-order descendant-tree family in Definition 14.1,
with no finite leading cutoff imposed on the order n in (14.18). -/
structure Section14DescendantTree (n : ℕ) (M : LabeledMolecule) : Prop where
  lowerLayer : M.data.layers.bounds.ellLo = 1
  upperLayer : M.data.layers.bounds.ellHi = 1
  noInitialLinks : M.data.incidence.linkCount = 0
  uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M
  connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line
  hasAtom : Nonempty M.data.incidence.Atom
  rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0
  atomCount : M.data.incidence.atomCount = n
  allDescendants : M.data.incidence.descendantsOf (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ
  fixedRootEnd : ∀ edge : M.data.incidence.Edge,
    M.data.incidence.edgeForm edge = .nonemptyEnd .fixed ↔
      edge = (M.wellFormed.lineEndWellFormed.topEndOf (M.section14RootLine uniqueRoot)).val

/-- Original Definition 3.3 classes, without extra atom/port markings or
any removal of original end decorations. -/
abbrev Section14DescendantTreeClass (n : ℕ) :=
  Quotient (representativeSetoid (Section14DescendantTree n))

/-- The original particle count is derived from the actual tree data. -/
theorem Section14DescendantTree.particleCount {n : ℕ} {M : LabeledMolecule}
    (tree : Section14DescendantTree n M) : M.data.incidence.lineCount = n + 1 := by
  rw [section14_tree_particle_count M (M.section14RootLine tree.uniqueRoot) tree.connected tree.rhoZero, tree.atomCount]

private def finiteParameters (n : ℕ) : MoleculeData.Definition320TParameters where
  ell := 1
  ell_positive := le_rfl
  L := 1
  ell_le_L := le_rfl
  particleCap := 1
  particleCap_positive := le_rfl
  clusterCap := n + 2
  recollisionCap := 0

private def includeExactT (n : ℕ) : Section14DescendantTreeClass n → ExactDefinition320T (finiteParameters n) :=
  Quotient.map
    (fun M => ⟨M.1, section14_tree_is_exact_T (finiteParameters n) M.1 M.2.lowerLayer M.2.upperLayer
      M.2.noInitialLinks M.2.uniqueRoot M.2.connected M.2.rhoZero (by
        change M.1.data.incidence.lineCount < n + 2
        rw [M.2.particleCount]
        omega)⟩)
    (fun _ _ equivalent => equivalent)

private theorem includeExactT_injective (n : ℕ) : Function.Injective (includeExactT n) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  have equivalent : LabeledMoleculeEquivalent source.1 target.1 :=
    @Quotient.exact {M : LabeledMolecule // MoleculeData.ExactIsTRepresentative (finiteParameters n) M}
      (representativeSetoid (MoleculeData.ExactIsTRepresentative (finiteParameters n))) _ _ equal
  exact Quotient.sound equivalent

/-- The actual whole original order-n quotient is finite, with its original
multiplicity one. This is qualitative finiteness, not the C^n estimate. -/
theorem section14DescendantTreeClass_finite (n : ℕ) : Finite (Section14DescendantTreeClass n) :=
  Finite.of_injective _ (includeExactT_injective n)

/-- There is no positive-order tree representative at order zero. The
zero-order term of (14.18) is the explicit initial particle input. -/
theorem section14DescendantTreeClass_zero_empty : IsEmpty (Section14DescendantTreeClass 0) := by
  refine ⟨fun moleculeClass => ?_⟩
  refine Quotient.inductionOn moleculeClass ?_
  intro M
  letI := M.2.hasAtom
  have positive : 0 < M.1.data.incidence.atomCount := by
    simpa only [Identity.card] using Fintype.card_pos (α := M.1.data.incidence.Atom)
  rw [M.2.atomCount] at positive
  exact Nat.lt_irrefl 0 positive

end
end Boltzmann.Molecule
