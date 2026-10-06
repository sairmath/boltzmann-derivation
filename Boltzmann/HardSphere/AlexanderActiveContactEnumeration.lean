module

public import Boltzmann.HardSphere.AlexanderMatchingCandidate
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Enumerating the actual active contact matching

The edge carrier consists of precisely the active unordered physical pairs,
represented in increasing label order. Finite enumeration only indexes this
existing carrier. Injectivity of the endpoint map is proved from the actual
unique-partner law, not from cardinalities. Empty active contact sets and
arbitrarily many label-disjoint simultaneous contacts are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

private abbrev IncreasingActiveEdge {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) :=
  {p : Fin N × Fin N // p.1 < p.2 ∧ ActiveContact ε z p.1 p.2}

private def activeEdgeEndpoint {d N : ℕ} {ε : ℝ}
    {z : Boltzmann.Configuration d N} (p : IncreasingActiveEdge ε z × Bool) : Fin N :=
  if p.2 then p.1.1.2 else p.1.1.1

private theorem activeEdgeEndpoint_injective {d N : ℕ} {ε : ℝ}
    {z : Boltzmann.Configuration d N} (matching : ActiveContactsFormMatching ε z) :
    Function.Injective (activeEdgeEndpoint (ε := ε) (z := z)) := by
  rintro ⟨⟨⟨i, j⟩, hij, contact⟩, side⟩ ⟨⟨⟨k, l⟩, hkl, contact'⟩, side'⟩ equal
  cases side <;> cases side' <;> simp only [activeEdgeEndpoint, Bool.false_eq_true,
    ↓reduceIte] at equal
  · subst k
    have partners : j = l := matching contact contact'
    subst l
    rfl
  · subst l
    have partners : j = k := matching contact (activeContact_symm contact')
    subst k
    exact False.elim (lt_asymm hij hkl)
  · subst k
    have partners : i = l := matching (activeContact_symm contact) contact'
    subst l
    exact False.elim (lt_asymm hij hkl)
  · subst l
    have partners : i = k := matching (activeContact_symm contact)
      (activeContact_symm contact')
    subst k
    rfl

/-- Enumerate exactly the actual active unordered pairs by a genuinely
injective matching of particle labels. The only hypothesis is the actual
unique-partner law. The increasing orientation is used for enumeration,
while the conclusion preserves the full unordered active-pair carrier. -/
theorem ActiveContactsFormMatching.exists_collisionLabelMatching
    {d N : ℕ} {ε : ℝ} {z : Boltzmann.Configuration d N}
    (matching : ActiveContactsFormMatching ε z) :
    ∃ m : ℕ, ∃ M : CollisionLabelMatching N m,
      ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j := by
  classical
  let E := IncreasingActiveEdge ε z
  letI : Fintype E := Fintype.ofFinite E
  let enumerate : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let M : CollisionLabelMatching N (Fintype.card E) :=
    ⟨⟨fun p => activeEdgeEndpoint (enumerate p.1, p.2), by
      intro p q equal
      have same := activeEdgeEndpoint_injective matching equal
      have sameEdge : enumerate p.1 = enumerate q.1 :=
        congrArg (fun x : E × Bool => x.1) same
      have sameSide : p.2 = q.2 := congrArg (fun x : E × Bool => x.2) same
      exact Prod.ext (enumerate.injective sameEdge) sameSide⟩⟩
  have left (e : Fin (Fintype.card E)) : M.left e = (enumerate e).1.1 := rfl
  have right (e : Fin (Fintype.card E)) : M.right e = (enumerate e).1.2 := rfl
  refine ⟨Fintype.card E, M, ?_⟩
  intro i j
  rw [M.selected_iff_exists_edge]
  constructor
  · rintro ⟨e, oriented | swapped⟩
    · obtain ⟨rfl, rfl⟩ := oriented
      simpa only [left, right] using (enumerate e).2.2
    · obtain ⟨rfl, rfl⟩ := swapped
      simpa only [left, right] using activeContact_symm (enumerate e).2.2
  · intro contact
    rcases lt_or_gt_of_ne contact.1 with increasing | decreasing
    · let edge : E := ⟨(i, j), increasing, contact⟩
      refine ⟨enumerate.symm edge, Or.inl ?_⟩
      simpa only [left, right, Equiv.apply_symm_apply] using
        (show i = edge.1.1 ∧ j = edge.1.2 from ⟨rfl, rfl⟩)
    · let edge : E := ⟨(j, i), decreasing, activeContact_symm contact⟩
      refine ⟨enumerate.symm edge, Or.inr ?_⟩
      simpa only [left, right, Equiv.apply_symm_apply] using
        (show i = edge.1.2 ∧ j = edge.1.1 from ⟨rfl, rfl⟩)

/-- Every ordinary state has an exact finite active-edge matching. No
nonoverlap, dimension or diameter premise is required for this indexing
kernel: the ordinary predicate already supplies its unique-partner law. -/
theorem AlexanderOrdinaryCollisionState.exists_collisionLabelMatching
    {d N : ℕ} {ε : ℝ} {z : Boltzmann.Configuration d N}
    (ordinary : AlexanderOrdinaryCollisionState ε z) :
    ∃ m : ℕ, ∃ M : CollisionLabelMatching N m,
      ∀ i j : Fin N, M.Selected i j ↔ ActiveContact ε z i j :=
  (alexanderOrdinaryCollisionState_iff.mp ordinary).1.exists_collisionLabelMatching

end Boltzmann.HardSphere
