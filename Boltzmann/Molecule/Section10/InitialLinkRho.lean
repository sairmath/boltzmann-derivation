module

public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope
public import Boltzmann.Molecule.Equation588AdjacentInterface

/-!
# Exact initial support and Definition 7.1 size bookkeeping

Locked source: Definition 7.1, printed page 62, and Remark 10.2, page 96.
The original initial-label support has exactly the cardinality of the
original linked-line carrier. The displayed rho is bounded by the original
atom and line counts and the number of layers. These are individual-molecule
counting identities and inequalities; no enumeration of molecules is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open scoped BigOperators

/-- The literal label support H0 counts exactly the source's linked lines. -/
theorem initialLinkLabelSet_card_eq_initialLinkParticleNumber (M : LabeledMolecule) :
    (initialLinkLabelSet M).card = M.initialLinkParticleNumber := by
  classical
  unfold initialLinkLabelSet
  rw [Finset.card_image_of_injective _ M.labels.injective]
  rfl

/-- The exact original H0 count is one of the nonnegative terms in rho. -/
theorem initialLinkLabelSet_card_le_definition71Rho (M : LabeledMolecule) :
    (initialLinkLabelSet M).card ≤ M.definition71Rho := by
  rw [initialLinkLabelSet_card_eq_initialLinkParticleNumber]
  unfold LabeledMolecule.definition71Rho
  omega

/-- Every crossing set is a subset of the complete original line carrier. -/
theorem layerCrossingNumber_le_lineCount (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    M.layerCrossingNumber layer ≤ M.data.incidence.lineCount := by
  classical
  unfold LabeledMolecule.layerCrossingNumber
  rw [← M.data.incidence.card_lineFinset]
  exact Finset.card_le_card (by intro line _; simp)

/-- All ports belong to atoms of arity four; empty ends are accounted for
by the additional complete line count. -/
theorem edgeCount_le_four_atomCount_add_lineCount (M : LabeledMolecule) :
    M.data.incidence.edgeCount ≤
      4 * M.data.incidence.atomCount + M.data.incidence.lineCount := by
  have bound := M.data.incidence.edgeCount_le_portCount_add_lineCount
    M.wellFormed.linePathWellFormed
  rw [M.data.incidence.portCount_eq_four_mul_atomCount
    M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts] at bound
  exact bound

/-- A coarse bound on the actual Definition 7.1 rho that needs no F
membership, root labeling, or molecule-enumeration hypothesis. -/
theorem definition71Rho_le_original_counts (M : LabeledMolecule) :
    M.definition71Rho ≤ M.data.incidence.lineCount +
      Fintype.card (AtomLayer M.data.layers.bounds) *
        (4 * M.data.incidence.atomCount + 2 * M.data.incidence.lineCount) := by
  classical
  have crossing : (∑ layer, M.layerCrossingNumber layer) ≤
      Fintype.card (AtomLayer M.data.layers.bounds) * M.data.incidence.lineCount := by
    calc
      _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds, M.data.incidence.lineCount :=
        Finset.sum_le_sum (fun layer _ => layerCrossingNumber_le_lineCount M layer)
      _ = _ := by simp
  have recollision : (∑ layer, (M.layerRecollisionNumber layer).toNat) ≤
      Fintype.card (AtomLayer M.data.layers.bounds) *
        (4 * M.data.incidence.atomCount + M.data.incidence.lineCount) := by
    calc
      _ ≤ ∑ _layer : AtomLayer M.data.layers.bounds,
          (4 * M.data.incidence.atomCount + M.data.incidence.lineCount) :=
        Finset.sum_le_sum (fun layer _ =>
          (M.layerRecollisionNumber_toNat_le_edgeCount layer).trans
            (edgeCount_le_four_atomCount_add_lineCount M))
      _ = _ := by simp
  have initial := M.initialLinkParticleNumber_le_lineCount
  unfold LabeledMolecule.definition71Rho
  nlinarith

end Boltzmann.Molecule.Section10
