module

public import Boltzmann.Molecule.Section15ActivationEndpoints
public import Boltzmann.Molecule.Section15TransversalClosure

/-!
# Proposition 15.4 on the literal source closure

Locked source: arXiv:2408.07818v3, Definition 15.3 and Proposition 15.4,
printed pages 180--181. The source-facing initial set, every finite stage,
and their union are independently defined with two distinct target atoms.
The theorem below transports all four already proved multigraph closure
clauses through their proved equality with those literal source carriers.

The same normalized transversal witness is used throughout. Its existing
oriented bond closures are identified with the corresponding upper/lower
parts of the literal source stages and union. Original bond identities and
the Definition-3.13 integer rank are unchanged.

The all-C and no-two-ov-segments hypotheses are explicit. In particular,
no-two-ov-segments is not inferred from bare fullness, admissibility, or
physical dynamics. Fullness, although part of the paper's ambient setting,
is unnecessary for this stronger local graph theorem. No collision or
cutting conclusion from another proposition is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

/-- All four Proposition-15.4 conclusions, with literal source `X₀`,
finite stages, and union. The rank-preserving extension's alternative is
also stated with the literal source `X₀(B)`, not the raw extension. -/
theorem section15_source_proposition154 {M : RawIncidence}
    (orientation : M.BondOrientationWellFormed) (allC : M.IsCMolecule)
    (noTwo : M.NoTwoOvSegments) (top : M.AtomsHaveTwoTopPorts)
    (bottom : M.AtomsHaveTwoBottomPorts) (acyclic : M.ParentAcyclic)
    (connected : (M.bondSimpleGraph Finset.univ).Preconnected)
    {A : Finset M.Atom} (nonempty : A.Nonempty)
    (baseConnected : (M.bondSimpleGraph A).Preconnected)
    (transversal : M.Section15IsTransversal A) :
    ∃ w : M.Section15TransversalWitness A,
      (∀ a : M.AtomIn w.plus, ∃ b : M.AtomIn w.plus, ∃ c ∈ A,
        M.SameBondComponentWithin w.plus a b ∧ M.Parent b.val c) ∧
      (∀ q, M.section15XPlusStage orientation A q = M.section15SourceXStage A q ∩ w.plus ∧
        M.section15XMinusStage orientation A q = M.section15SourceXStage A q ∩ w.minus) ∧
      (M.section15XPlus orientation A = M.section15SourceX A ∩ w.plus ∧
        M.section15XMinus orientation A = M.section15SourceX A ∩ w.minus) ∧
      (M.bondSimpleGraph (M.section15SourceX A ∪ A)).Preconnected ∧
      M.Section15IsTransversal (M.section15SourceX A ∪ A) ∧
      (∀ n, n ∉ M.section15SourceX A ∪ A → ∀ e f : M.BondEdge,
        M.Section15BondTo orientation (M.section15SourceX A ∪ A) n e →
        M.Section15BondTo orientation (M.section15SourceX A ∪ A) n f → e = f) ∧
      M.section15SourceXZero (M.section15SourceX A ∪ A) = ∅ ∧
      (∃ B : Finset M.Atom, A ⊆ B ∧ (M.bondSimpleGraph B).Preconnected ∧
        M.Section15IsTransversal B ∧
        M.recollisionNumber orientation B = M.recollisionNumber orientation A ∧
        (B = Finset.univ ∨ M.section15SourceXZero B ≠ ∅)) := by
  rw [M.section15SourceX_eq orientation allC noTwo A]
  simpa only [M.section15SourceX_eq orientation allC noTwo,
    M.section15SourceXStage_eq orientation allC noTwo,
    M.section15SourceXZero_eq orientation allC noTwo] using
    M.section15_proposition154 orientation top bottom acyclic connected
      nonempty baseConnected transversal

end Boltzmann.Molecule.RawIncidence
