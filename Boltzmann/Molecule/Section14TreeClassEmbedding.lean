module

public import Boltzmann.Molecule.Section14TreeMembership

/-!
# Section 14.1: the tree classes embed in the original exact T quotient

The inclusion keeps the original representative and its Definition 3.3
relation, so it is injective on quotient classes. Conversely, the actual T
root/component clause produces complete connectedness. Together with the
leading tree conditions this reconstructs the displayed non-descendant
family, deriving its particle count rather than assuming it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- Include the original non-descendant tree family in the exact T quotient
without changing its representative or equivalence relation. -/
def section14TreeClassToExactT (parameters : MoleculeData.Definition320TParameters) {n : ℕ} :
    Section14NonDescendantTreeClass parameters.ell parameters.clusterCap n →
      ExactDefinition320T parameters :=
  Quotient.map
    (fun M => ⟨M.1, section14_tree_is_exact_T parameters M.1
      M.2.lowerLayer M.2.upperLayer M.2.noInitialLinks M.2.uniqueRoot M.2.connected
      M.2.rhoZero M.2.particleCap⟩)
    (fun _ _ equivalent => equivalent)

/-- Distinct tree classes remain distinct in the actual T sum's quotient. -/
theorem section14TreeClassToExactT_injective
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ) :
    Function.Injective (section14TreeClassToExactT parameters (n := n)) := by
  intro first second
  refine Quotient.inductionOn₂ first second ?_
  intro source target equal
  have related : LabeledMoleculeEquivalent source.1 target.1 :=
    @Quotient.exact {M : LabeledMolecule // MoleculeData.ExactIsTRepresentative parameters M}
      (representativeSetoid (MoleculeData.ExactIsTRepresentative parameters)) _ _ equal
  exact Quotient.sound related

/-- The original T clause (1b) and unique root force all complete molecule
components to be the root component. No connectedness premise is supplied. -/
theorem section14_exact_T_connected {parameters : MoleculeData.Definition320TParameters}
    {M : LabeledMolecule} (hT : MoleculeData.ExactIsTRepresentative parameters M) :
    ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine hT.2.2.2.1) =
        HardSphere.definition57ExactComponentOfLine M line := by
  have contains := (HardSphere.definition57320ComponentsContainRoot_iff_clauseB
    (show HardSphere.Definition57IsSingleLayerAt parameters.ell M from ⟨hT.1, hT.2.1⟩)).mpr
    hT.2.2.2.2.2.1
  intro line
  obtain ⟨root, isRoot, owner⟩ := contains (HardSphere.definition57ExactComponentOfLine M line)
  have rootEq : root = M.section14RootLine hT.2.2.2.1 :=
    (Classical.choose_spec hT.2.2.2.1.1).2 root isRoot
  exact rootEq ▸ owner

/-- An actual T representative with the printed leading cutoff, zero rho
and a non-descendant atom is in the displayed family. The root connection
and |M|_p=n+1 are produced from its original data. -/
theorem section14_nonDescendantTree_of_exact_T
    {parameters : MoleculeData.Definition320TParameters} {M : LabeledMolecule} {n : ℕ}
    (hT : MoleculeData.ExactIsTRepresentative parameters M)
    (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)
    (atomCount : M.data.incidence.atomCount = n)
    (particleCap : M.data.incidence.lineCount < parameters.clusterCap)
    (hasAtom : Nonempty M.data.incidence.Atom)
    (outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf
      (M.section14RootAtom hT.2.2.2.1 (section14_exact_T_connected hT) hasAtom)).Nonempty) :
    Section14NonDescendantTree parameters.ell parameters.clusterCap n M where
  lowerLayer := hT.1
  upperLayer := hT.2.1
  noInitialLinks := hT.2.2.1
  uniqueRoot := hT.2.2.2.1
  connected := section14_exact_T_connected hT
  hasAtom := hasAtom
  rhoZero := rhoZero
  atomCount := atomCount
  particleCount := by
    rw [section14_tree_particle_count M (M.section14RootLine hT.2.2.2.1)
      (section14_exact_T_connected hT) rhoZero, atomCount]
  particleCap := particleCap
  outside := outside

end

end Boltzmann.Molecule
