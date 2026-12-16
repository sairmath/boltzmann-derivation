module

public import Boltzmann.Molecule.Section14IntrinsicTwist

/-!
# Definition 14.1 and Proposition 14.2: the non-descendant tree involution

The leading single-layer family has no initial links and its unique root
has label one. Record the printed tree conditions: complete connectivity,
rho = 0, n original atoms, and n+1 particle lines below the cutoff. On its
non-descendant part, the intrinsic root and highest outsider define an
involution using the existing Definition 3.3 representative setoid.

All fields below are propositions about the original molecule. No atom or
port marking is added to the quotient. This proves the combinatorial class
operation and its sign reversal; the realization as the leading subset of
T and the physical integral identity/class-sum remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The non-descendant part of the original single-layer tree family in
Definition 14.1, with the leading term's original root label and no links.
The root atom is produced intrinsically; there is no extra pointing field. -/
structure Section14NonDescendantTree (ell cap n : ℕ) (M : LabeledMolecule) : Prop where
  lowerLayer : M.data.layers.bounds.ellLo = ell
  upperLayer : M.data.layers.bounds.ellHi = ell
  noInitialLinks : M.data.incidence.linkCount = 0
  uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M
  connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line
  hasAtom : Nonempty M.data.incidence.Atom
  rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0
  atomCount : M.data.incidence.atomCount = n
  particleCount : M.data.incidence.lineCount = n + 1
  particleCap : M.data.incidence.lineCount < cap
  outside : (M.data.incidence.atomFinset \ M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom)).Nonempty

namespace Section14NonDescendantTree

/-- Every original tree-family field survives an arbitrary C/O change.
In particular the intrinsic non-descendant condition is preserved. -/
theorem twistAt {ell cap n : ℕ} {M : LabeledMolecule}
    (tree : Section14NonDescendantTree ell cap n M) (current : M.data.incidence.Atom) :
    Section14NonDescendantTree ell cap n (M.section14TwistAt current) where
  lowerLayer := tree.lowerLayer
  upperLayer := tree.upperLayer
  noInitialLinks := tree.noInitialLinks
  uniqueRoot := tree.uniqueRoot
  connected := tree.connected
  hasAtom := tree.hasAtom
  rhoZero := tree.rhoZero
  atomCount := tree.atomCount
  particleCount := tree.particleCount
  particleCap := tree.particleCap
  outside := tree.outside

end Section14NonDescendantTree

/-- The existing unpointed representative relation restricted to the
printed non-descendant tree family. -/
abbrev Section14NonDescendantTreeClass (ell cap n : ℕ) :=
  Quotient (representativeSetoid (Section14NonDescendantTree ell cap n))

private def twistTreeRepresentative {ell cap n : ℕ}
    (M : {M : LabeledMolecule // Section14NonDescendantTree ell cap n M}) :
    {M : LabeledMolecule // Section14NonDescendantTree ell cap n M} :=
  ⟨M.1.section14IntrinsicTwist M.2.uniqueRoot M.2.connected M.2.hasAtom M.2.outside,
    M.2.twistAt _⟩

/-- The intrinsic twist descends under the original root-label relation,
with no change to representatives' multiplicities. -/
def section14TreeClassTwist {ell cap n : ℕ} :
    Section14NonDescendantTreeClass ell cap n → Section14NonDescendantTreeClass ell cap n :=
  Quotient.map twistTreeRepresentative (by
    intro source target equivalent
    obtain ⟨iso⟩ := equivalent
    exact ⟨iso.section14IntrinsicTwist source.2.uniqueRoot target.2.uniqueRoot
      source.2.connected target.2.connected source.2.hasAtom target.2.hasAtom
      source.2.outside target.2.outside⟩)

/-- Applying the original non-descendant class twist twice is the identity. -/
theorem section14TreeClassTwist_involution {ell cap n : ℕ}
    (M : Section14NonDescendantTreeClass ell cap n) :
    section14TreeClassTwist (section14TreeClassTwist M) = M := by
  refine Quotient.inductionOn M ?_
  intro source
  exact Quotient.sound (source.1.section14IntrinsicTwist_involution
    source.2.uniqueRoot source.2.connected source.2.hasAtom source.2.outside)

private theorem overlap_card_eq_of_iso {source target : LabeledMolecule}
    (iso : LabeledMoleculeIso source target) :
    source.data.incidence.overlapAtoms.card = target.data.incidence.overlapAtoms.card := by
  apply Finset.card_equiv iso.dataIso.incidenceIso.atomEquiv
  intro atom
  simp only [RawIncidence.mem_overlapAtoms, iso.dataIso.incidenceIso.atomKind_map]

/-- The literal coefficient (-1)^|M|_O is well-defined on the original
unpointed tree classes. -/
def section14TreeClassSign {ell cap n : ℕ}
    (M : Section14NonDescendantTreeClass ell cap n) : ℝ :=
  Quotient.lift (fun representative => (-1 : ℝ) ^ representative.1.data.incidence.overlapAtoms.card)
    (by
      intro source target equivalent
      obtain ⟨iso⟩ := equivalent
      rw [overlap_card_eq_of_iso iso]) M

/-- The original class involution reverses the actual overlap coefficient. -/
theorem section14TreeClassSign_twist {ell cap n : ℕ}
    (M : Section14NonDescendantTreeClass ell cap n) :
    section14TreeClassSign (section14TreeClassTwist M) = -section14TreeClassSign M := by
  refine Quotient.inductionOn M ?_
  intro source
  exact source.1.data.incidence.section14TwistAt_sign _

/-- No original non-descendant molecule class is fixed by the twist. -/
theorem section14TreeClassTwist_ne {ell cap n : ℕ}
    (M : Section14NonDescendantTreeClass ell cap n) : section14TreeClassTwist M ≠ M := by
  have nonzero : section14TreeClassSign M ≠ 0 := by
    refine Quotient.inductionOn M ?_
    intro source
    exact pow_ne_zero _ (by norm_num)
  intro fixed
  have negated := section14TreeClassSign_twist M
  rw [fixed] at negated
  apply nonzero
  linarith

end

end Boltzmann.Molecule
