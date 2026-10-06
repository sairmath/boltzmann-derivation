module

public import Boltzmann.Molecule.Cutting.Section15TransInvariantShapes
public import Boltzmann.Molecule.Cutting.ToyRegionSigma
public import Boltzmann.Molecule.Cutting.ToyProper

/-!
# Proposition 15.6: the literal restricted sigma state

Locked source: arXiv:2408.07818v3, printed page 182, the argument restricted
to the transversal set `A`. Atoms outside `A` are restored only for measuring
this restricted potential; the cutting run still uses its original ambient
remaining carrier. The equality of actual degrees is proved from the fact
that an already cut upper partner has no surviving neighbor in `A`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Keep every exterior atom and exactly the actual surviving base atoms.
This is a measurement carrier, not a replacement cutting execution. -/
def section15RestoredBaseState (M : RawIncidence) (A S : Finset M.Atom) : Finset M.Atom :=
  (Finset.univ \ A) ∪ (A ∩ S)

@[simp] theorem mem_section15RestoredBaseState (M : RawIncidence)
    (A S : Finset M.Atom) (atom : M.Atom) :
    atom ∈ M.section15RestoredBaseState A S ↔ atom ∉ A ∨ atom ∈ S := by
  simp only [section15RestoredBaseState, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_inter]
  tauto

/-- No atom already cut outside the base has a still surviving base
neighbor. This is proved along actual TRANSDN steps below. -/
def Section15NoExteriorCutNeighbor (M : RawIncidence) (A S : Finset M.Atom) : Prop :=
  ∀ exterior, exterior ∉ A → exterior ∉ S →
    ∀ atom ∈ A ∩ S, ¬ M.BondAdjacent exterior atom

theorem section15NoExteriorCutNeighbor_initial (M : RawIncidence) (A : Finset M.Atom) :
    M.Section15NoExteriorCutNeighbor A Finset.univ := by
  intro exterior _ outside
  exact (outside (Finset.mem_univ exterior)).elim

/-- The restricted measurement carrier has precisely the actual ambient
degree at every live base atom. No arbitrary degree agreement is assumed. -/
theorem Section15NoExteriorCutNeighbor.degree_eq {M : RawIncidence}
    (path : M.LinePathWellFormed) (hC : M.IsCMolecule)
    {A S : Finset M.Atom} (noExterior : M.Section15NoExteriorCutNeighbor A S)
    {atom : M.Atom} (member : atom ∈ A ∩ S) :
    M.degreeIn (M.section15RestoredBaseState A S) atom = M.degreeIn S atom := by
  let R := M.section15RestoredBaseState A S
  have sub : S ⊆ R := fun x hx => (M.mem_section15RestoredBaseState A S x).mpr (Or.inr hx)
  have equal : R \ (R \ S) = S := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hx
      exact ⟨sub hx, fun h => h.2 hx⟩
  have member' : atom ∈ R \ (R \ S) := equal.symm ▸ (Finset.mem_inter.mp member).2
  have degree := M.toy_degree_cut_of_not_adjacent path hC member' (by
    intro exterior removed adjacent
    obtain ⟨inRestored, outside⟩ := Finset.mem_sdiff.mp removed
    have notA : exterior ∉ A :=
      ((M.mem_section15RestoredBaseState A S exterior).mp inRestored).resolve_right outside
    exact noExterior exterior notA outside atom member adjacent)
  rw [equal] at degree
  exact degree.symm

/-- General preservation under an actual cut whose newly removed exterior
atoms have no surviving base neighbor. -/
theorem Section15NoExteriorCutNeighbor.cut {M : RawIncidence}
    {A S C : Finset M.Atom} (old : M.Section15NoExteriorCutNeighbor A S)
    (new : ∀ exterior ∈ C, exterior ∉ A →
      ∀ atom ∈ A ∩ (S \ C), ¬ M.BondAdjacent exterior atom) :
    M.Section15NoExteriorCutNeighbor A (S \ C) := by
  intro exterior notA outside atom member adjacent
  by_cases present : exterior ∈ S
  · have cut : exterior ∈ C := by
      by_contra notCut
      exact outside (Finset.mem_sdiff.mpr ⟨present, notCut⟩)
    exact new exterior cut notA atom member adjacent
  · exact old exterior notA present atom
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp member).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp member).2).1⟩) adjacent

/-- A genuine upper partner has no surviving base neighbor after its pair
is cut. Both parent orientations are excluded using the proved fixed-end
invariant and the original transversal decomposition. -/
theorem section15Trans_partner_no_surviving_base_neighbor {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st : M.Section15TransState} {anchor : Finset M.Atom}
    (inv : Section15TransFixedInvariant w st anchor) {m p : M.Atom}
    (member : m ∈ A ∩ st.remaining)
    (partner : M.Section15TransPartner (M.section15XPlusZero orientation A) st.remaining m p)
    {atom : M.Atom} (survivor : atom ∈ A ∩ (st.remaining \ {m, p})) :
    ¬ M.BondAdjacent p atom := by
  intro adjacent
  have plus := M.section15Trans_partner_mem_plus orientation w partner.1
  rcases adjacent with parent | child
  · exact M.section15Trans_partner_no_other_child path acyclic hC htop orientation w
      inv.noTopPlus (Finset.mem_inter.mp member).1 (Finset.mem_inter.mp member).2
      partner atom (Finset.mem_inter.mp survivor).2 parent
  · exact w.base_not_parent atom (Finset.mem_inter.mp survivor).1 p plus child

/-- The no-exterior-neighbor property is an invariant of the actual
central transitions, not an input postulating the restricted sigma law. -/
theorem Section15TransDnStep.noExteriorCutNeighbor {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (orientation : M.BondOrientationWellFormed)
    {A : Finset M.Atom} {w : M.Section15TransversalWitness A}
    {st st' : M.Section15TransState} {anchor C : Finset M.Atom}
    (step : M.Section15TransDnPrefixStep orientation A st C st')
    (inv : Section15TransFixedInvariant w st anchor)
    (old : M.Section15NoExteriorCutNeighbor A st.remaining) :
    M.Section15NoExteriorCutNeighbor A st'.remaining := by
  rw [step.remaining_eq]
  apply old.cut
  intro exterior cut notA atom survivor
  cases step with
  | degTwo _ member _ =>
    have equal := Finset.mem_singleton.mp cut
    exact (notA (equal ▸ (Finset.mem_inter.mp member).1)).elim
  | chooseThree => exact (Finset.notMem_empty exterior cut).elim
  | chooseFour => exact (Finset.notMem_empty exterior cut).elim
  | cutSingle lowest _ =>
    have equal := Finset.mem_singleton.mp cut
    exact (notA (equal ▸ (Finset.mem_inter.mp (inv.carrier lowest.1)).1)).elim
  | cutPair lowest _ partner =>
    rcases Finset.mem_insert.mp cut with equal | equal
    · exact (notA (equal ▸ (Finset.mem_inter.mp (inv.carrier lowest.1)).1)).elim
    · have equal := Finset.mem_singleton.mp equal
      subst exterior
      exact M.section15Trans_partner_no_surviving_base_neighbor path acyclic hC htop
        orientation inv (inv.carrier lowest.1) partner survivor

/-- The restricted sigma potential is normalized to zero when the base is
exhausted, even if genuine exterior atoms remain. -/
def section15BaseSigma (M : RawIncidence) (A S : Finset M.Atom) : ℤ :=
  M.toySigma (M.section15RestoredBaseState A S) - M.toySigma (Finset.univ \ A)

theorem section15BaseSigma_terminal (M : RawIncidence) (A S : Finset M.Atom)
    (finished : A ∩ S = ∅) : M.section15BaseSigma A S = 0 := by
  simp only [section15BaseSigma, section15RestoredBaseState, finished,
    Finset.union_empty, sub_self]

/-- Restoring exterior atoms commutes with removing one genuine base atom. -/
theorem section15RestoredBaseState_erase (M : RawIncidence) (A S : Finset M.Atom)
    {atom : M.Atom} (member : atom ∈ A) :
    M.section15RestoredBaseState A (S.erase atom) =
      (M.section15RestoredBaseState A S).erase atom := by
  ext x
  simp only [mem_section15RestoredBaseState, Finset.mem_erase]
  by_cases eq : x = atom
  · subst x; simp [member]
  · tauto

/-- The actual restricted singleton increment uses the ambient current
degree, justified by the proved no-exterior-neighbor invariant. -/
theorem section15BaseSigma_erase (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (hC : M.IsCMolecule)
    {A S : Finset M.Atom} (noExterior : M.Section15NoExteriorCutNeighbor A S)
    {atom : M.Atom} (member : atom ∈ A ∩ S) :
    M.section15BaseSigma A (S.erase atom) = M.section15BaseSigma A S + 3 - M.degreeIn S atom := by
  have inRestored := (M.mem_section15RestoredBaseState A S atom).mpr
    (Or.inr (Finset.mem_inter.mp member).2)
  have sigma := M.toySigma_erase path acyclic hC inRestored
  rw [noExterior.degree_eq path hC member] at sigma
  unfold section15BaseSigma
  rw [M.section15RestoredBaseState_erase A S (Finset.mem_inter.mp member).1, sigma]
  omega

/-- Initially, fullness gives precisely the original restricted sigma:
`|A| - #bond(A)`, equivalently `1-rho(A)` for connected nonempty `A`. -/
theorem section15BaseSigma_initial (M : RawIncidence)
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (hC : M.IsCMolecule) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    (A : Finset M.Atom) :
    M.section15BaseSigma A Finset.univ = (A.card : ℤ) - M.bondNumberWithin path.bondOrientation A := by
  have restored : M.section15RestoredBaseState A Finset.univ = Finset.univ := by
    ext atom; simp
  have degree : ∀ atom : M.Atom, M.degreeIn Finset.univ atom = 4 := by
    intro atom
    rw [M.degreeIn_univ_eq_degree path acyclic]
    exact (M.forall_degree_eq_four_iff_isFull path acyclic htop hbottom).mpr full atom
  have sum : (∑ atom ∈ A, M.degreeIn Finset.univ atom : ℕ) = 4 * A.card := by
    simp only [degree, Finset.sum_const, smul_eq_mul]
    omega
  have sigma := M.toySigma_sdiff_degree_bond_formula path hC (Finset.subset_univ A)
  rw [sum] at sigma
  unfold section15BaseSigma
  rw [restored]
  push_cast at sigma
  omega

end
end Boltzmann.Molecule.RawIncidence
