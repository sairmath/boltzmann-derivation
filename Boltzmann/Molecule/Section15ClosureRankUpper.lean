module

public import Boltzmann.Molecule.Section15TransversalRank
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Section 15: the closure rank increment on original bonds

Locked source: arXiv:2408.07818v3, printed page 186, second case in
the proof of Proposition 15.1. Every newly induced bond has an endpoint
in the added atom set. Its original port charges that bond to one of the
four ports of an added atom; parallel bonds retain distinct charges.
This proves the printed upper bound with constant 10, rather than assuming
a rank increment or replacing the molecular graph by a simple graph.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

noncomputable section
variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- Original bonds incident on a selected atom through the indicated side. -/
def section15SideBonds (h : M.BondOrientationWellFormed)
    (side : Side) (A : Finset M.Atom) : Finset M.BondEdge :=
  Finset.univ.filter fun e => M.portAtom (h.portOnSide e side) ∈ A

theorem section15SideBonds_singleton_card_le (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (side : Side) (n : M.Atom) :
    (M.section15SideBonds h side {n}).card ≤ 2 := by
  have into : ∀ e ∈ M.section15SideBonds h side {n},
      h.portOnSide e side ∈ M.portsAtAtomOnSide n side := by
    intro e he
    have atom : M.portAtom (h.portOnSide e side) = n := by
      simpa only [section15SideBonds, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] using he
    exact (M.mem_portsAtAtomOnSide n side _).mpr
      ⟨atom, h.portSide_portOnSide e side⟩
  have inj : Function.Injective (fun e : M.BondEdge => h.portOnSide e side) := by
    intro e f eq
    apply Subtype.ext
    simpa only [h.portEdge_portOnSide] using congrArg M.portEdge eq
  have bound := Finset.card_le_card_of_injOn (fun e => h.portOnSide e side)
    into (fun _ _ _ _ eq => inj eq)
  have ports : (M.portsAtAtomOnSide n side).card = 2 := by
    cases side with
    | top => exact htop n
    | bottom => exact hbottom n
  exact bound.trans_eq ports

theorem section15SideBonds_eq_biUnion (h : M.BondOrientationWellFormed)
    (side : Side) (A : Finset M.Atom) :
    M.section15SideBonds h side A =
      A.biUnion (fun n => M.section15SideBonds h side {n}) := by
  ext e
  simp only [section15SideBonds, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, Finset.mem_singleton]
  exact ⟨fun he => ⟨_, he, rfl⟩, fun ⟨_, hn, eq⟩ => eq ▸ hn⟩

/-- At most two original bonds per selected atom on either side. -/
theorem section15SideBonds_card_le (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (side : Side) (A : Finset M.Atom) :
    (M.section15SideBonds h side A).card ≤ 2 * A.card := by
  rw [M.section15SideBonds_eq_biUnion h side A]
  calc
    _ ≤ ∑ n ∈ A, (M.section15SideBonds h side {n}).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ A, 2 := Finset.sum_le_sum fun n _ =>
      M.section15SideBonds_singleton_card_le h htop hbottom side n
    _ = 2 * A.card := by simp [Nat.mul_comm]

/-- Every newly induced original bond is charged to an added endpoint. -/
theorem section15_bondsWithin_union_subset (h : M.BondOrientationWellFormed)
    (A B : Finset M.Atom) :
    M.bondsWithin h (A ∪ B) ⊆ M.bondsWithin h A ∪
      (M.section15SideBonds h .bottom B ∪ M.section15SideBonds h .top B) := by
  intro e he
  obtain ⟨hp, hc⟩ := (M.mem_bondsWithin h (A ∪ B) e).mp he
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hc with hc | hc
    · exact Finset.mem_union_left _ ((M.mem_bondsWithin h A e).mpr ⟨hp, hc⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
  · apply Finset.mem_union_right
    apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩

theorem section15_bondNumberWithin_union_le (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (A B : Finset M.Atom) :
    M.bondNumberWithin h (A ∪ B) ≤ M.bondNumberWithin h A + 4 * B.card := by
  have sub := Finset.card_le_card (M.section15_bondsWithin_union_subset h A B)
  have outer := Finset.card_union_le (M.bondsWithin h A)
    (M.section15SideBonds h .bottom B ∪ M.section15SideBonds h .top B)
  have inner := Finset.card_union_le (M.section15SideBonds h .bottom B)
    (M.section15SideBonds h .top B)
  have bottom := M.section15SideBonds_card_le h htop hbottom .bottom B
  have top := M.section15SideBonds_card_le h htop hbottom .top B
  unfold bondNumberWithin
  omega

/-- A connected enlargement has rank increase at most four times its
number of added atoms. The port estimate is deliberately not optimized. -/
theorem section15_recollisionNumber_union_le (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A B : Finset M.Atom} (hne : A.Nonempty)
    (hcA : (M.bondSimpleGraph A).Preconnected)
    (hcAB : (M.bondSimpleGraph (A ∪ B)).Preconnected) :
    M.recollisionNumber h (A ∪ B) ≤ M.recollisionNumber h A + 4 * (B.card : ℤ) := by
  have count := M.section15_bondNumberWithin_union_le h htop hbottom A B
  have ca := section15_bondComponentNumber_eq_one hne hcA
  have cb := section15_bondComponentNumber_eq_one
    (hne.mono Finset.subset_union_left) hcAB
  have card := Finset.card_le_card (Finset.subset_union_left (s₁ := A) (s₂ := B))
  simp only [recollisionNumber, ca, cb]
  omega

/-- The literal inequality used on page 186: the source closure has
`rho(A union X(A)) <= rho(A) + 10*|X(A)|`. No closure rank input is assumed. -/
theorem section15_closure_recollisionNumber_le (h : M.BondOrientationWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {A : Finset M.Atom} (hne : A.Nonempty)
    (hc : (M.bondSimpleGraph A).Preconnected) :
    M.recollisionNumber h (A ∪ M.section15X h A) ≤
      M.recollisionNumber h A + 10 * ((M.section15X h A).card : ℤ) := by
  have conn : (M.bondSimpleGraph (A ∪ M.section15X h A)).Preconnected := by
    rw [Finset.union_comm]
    exact M.section15X_union_preconnected h hne hc
  have bound := M.section15_recollisionNumber_union_le h htop hbottom hne hc conn
  omega

end
end Boltzmann.Molecule.RawIncidence
