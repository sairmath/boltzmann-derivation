module

public import Boltzmann.HardSphere.AlexanderCMoleculeComponentRecollision

/-!
# Exact comparison of the two source cluster-count readings

Definition 3.6 counts atoms without a subscript, whereas Proposition 4.5(5)
counts particle lines. The complete C-component identity is
`atoms + 1 = particle lines + recollisions`, including isolated lines.
It yields implications between the two EXISTING gates at explicitly shifted
thresholds, not equality at the original threshold or equality of dynamics.

Both zero and positive source views, actual component identity, unordered
particle pairs and the integer `Gamma - 1` branch are preserved. These are
combinatorial consequences of the proved bond/carrier identity, not a new
physical certificate or a repaired source convention.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

namespace Definition43CMoleculePrefixView

/-- The actual component identity, including an isolated zero-layer line.
The recollision count is the existing bond circuit rank. -/
theorem alexander_componentAtom_add_one_eq_particle_add_recollision
    {N : ℕ} (view : Definition43CMoleculePrefixView N) (component : view.Component) :
    (view.componentAtomNumber component : ℤ) + 1 =
      (view.componentParticleLineNumber component : ℤ) +
        view.componentRecollisionNumber component := by
  cases view with
  | zeroLayer => rfl
  | positiveLayers positive =>
      have identity := positive.data.alexander_moleculeComponentRecollisionNumber_eq_atom_sub_line_add_one
        positive.wellFormed positive.isCMolecule component
      change (positive.data.incidence.moleculeComponentAtomNumber component : ℤ) + 1 =
        (positive.data.incidence.moleculeComponentParticleLineNumber
          positive.wellFormed.lineEndWellFormed component : ℤ) +
        positive.data.incidence.moleculeComponentRecollisionNumber
          positive.wellFormed.bondOrientation component
      omega

/-- Nonnegative bond circuit rank bounds particles by atoms plus one;
it does not identify the two cardinalities. -/
theorem alexander_componentParticle_le_atom_add_one
    {N : ℕ} (view : Definition43CMoleculePrefixView N) (component : view.Component) :
    view.componentParticleLineNumber component ≤ view.componentAtomNumber component + 1 := by
  have identity := view.alexander_componentAtom_add_one_eq_particle_add_recollision component
  have nonnegative := view.componentRecollisionNumber_nonneg component
  omega

/-- Source particle and recollision bounds imply the exact atom bound,
with addition on the left so no natural subtraction hides a boundary. -/
theorem alexander_componentAtom_add_one_le_of_bounds
    {N Lambda Gamma : ℕ} (view : Definition43CMoleculePrefixView N)
    (component : view.Component)
    (particles : view.componentParticleLineNumber component ≤ Lambda)
    (recollisions : view.componentRecollisionNumber component ≤ (Gamma : ℤ)) :
    view.componentAtomNumber component + 1 ≤ Lambda + Gamma := by
  have identity := view.alexander_componentAtom_add_one_eq_particle_add_recollision component
  omega

end Definition43CMoleculePrefixView

/-- A literal atom-count decision implies the particle-count decision at
cap `Lambda + 2`. The SAME component branch and integer recollision tests
are retained; this is not an equality at cap `Lambda`. -/
theorem alexander_orderedPrintedGate_implies_particleGate_add_two
    {N : ℕ} (view : Definition43CMoleculePrefixView N)
    (Lambda Gamma : ℕ) (first second : Fin N)
    (gate : Definition43OrderedClusterGate .printedAtomCount Lambda Gamma view first second) :
    Definition43OrderedClusterGate .particleLineCount (Lambda + 2) Gamma view first second := by
  rcases gate with same | ⟨different, size, recollisions⟩
  · exact Or.inl same
  · refine Or.inr ⟨different, ?_, recollisions⟩
    have leftBound := view.alexander_componentParticle_le_atom_add_one (view.componentOfParticle first)
    have rightBound := view.alexander_componentParticle_le_atom_add_one (view.componentOfParticle second)
    change view.componentAtomNumber _ + view.componentAtomNumber _ ≤ Lambda at size
    change view.componentParticleLineNumber _ + view.componentParticleLineNumber _ ≤ Lambda + 2
    omega

/-- The shifted implication is well-defined on the EXISTING unordered
distinct-particle carrier, independent of the ordered presentation. -/
theorem alexander_printedGate_implies_particleGate_add_two
    {N : ℕ} (view : Definition43CMoleculePrefixView N)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N)
    (gate : Definition43ClusterGate .printedAtomCount Lambda Gamma view pair) :
    Definition43ClusterGate .particleLineCount (Lambda + 2) Gamma view pair := by
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      exact alexander_orderedPrintedGate_implies_particleGate_add_two view Lambda Gamma first second gate

/-- The reverse comparison uses BOTH existing distinct-component tests.
The two component identities give an atom cap `Lambda + Gamma - 2`.
Natural subtraction here only describes the cap; `Gamma - 1` in the
same-component recollision test stays integer subtraction, unchanged. -/
theorem alexander_orderedParticleGate_implies_printedGate_shifted
    {N : ℕ} (view : Definition43CMoleculePrefixView N)
    (Lambda Gamma : ℕ) (first second : Fin N)
    (gate : Definition43OrderedClusterGate .particleLineCount Lambda Gamma view first second) :
    Definition43OrderedClusterGate .printedAtomCount (Lambda + Gamma - 2) Gamma view first second := by
  rcases gate with same | ⟨different, size, recollisions⟩
  · exact Or.inl same
  · refine Or.inr ⟨different, ?_, recollisions⟩
    have leftIdentity := view.alexander_componentAtom_add_one_eq_particle_add_recollision
      (view.componentOfParticle first)
    have rightIdentity := view.alexander_componentAtom_add_one_eq_particle_add_recollision
      (view.componentOfParticle second)
    change view.componentParticleLineNumber _ + view.componentParticleLineNumber _ ≤ Lambda at size
    change view.componentRecollisionNumber _ + view.componentRecollisionNumber _ ≤ (Gamma : ℤ) at recollisions
    change view.componentAtomNumber _ + view.componentAtomNumber _ ≤ Lambda + Gamma - 2
    omega

/-- The reverse shifted comparison also descends to unordered pairs. No
forward/backward flow or equality of governing Booleans is inferred. -/
theorem alexander_particleGate_implies_printedGate_shifted
    {N : ℕ} (view : Definition43CMoleculePrefixView N)
    (Lambda Gamma : ℕ) (pair : DistinctParticlePair N)
    (gate : Definition43ClusterGate .particleLineCount Lambda Gamma view pair) :
    Definition43ClusterGate .printedAtomCount (Lambda + Gamma - 2) Gamma view pair := by
  rcases pair with ⟨rawPair, distinct⟩
  induction rawPair using Sym2.inductionOn with
  | _ first second =>
      exact alexander_orderedParticleGate_implies_printedGate_shifted view Lambda Gamma first second gate

/-- The unchanged positive particle-count consumer gives a bound on EVERY
actual atom component, with its original bond recollision count retained. -/
theorem Definition43PositiveCMoleculePrefixView.alexander_atomBounds_of_particleBounds
    {N Lambda Gamma : ℕ} (view : Definition43PositiveCMoleculePrefixView N)
    (bounded : Definition43PositiveViewParticleLineClusterBounds Lambda Gamma view) :
    ∀ component : view.data.incidence.MoleculeComponent,
      view.data.incidence.moleculeComponentAtomNumber component + 1 ≤ Lambda + Gamma ∧
      view.data.incidence.moleculeComponentRecollisionNumber
        view.wellFormed.bondOrientation component ≤ (Gamma : ℤ) := by
  intro component
  exact ⟨(Definition43CMoleculePrefixView.positiveLayers view).alexander_componentAtom_add_one_le_of_bounds
    component (bounded component).1 (bounded component).2, (bounded component).2⟩

end Boltzmann.HardSphere
