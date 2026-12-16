module

public import Boltzmann.HardSphere.Definition514AssociatedStateCoordinates
public import Boltzmann.HardSphere.Definition514ComponentLinkEndpointReader
public import Boltzmann.Molecule.Definition73InputSignIsolation

/-!
# Original bottom coordinates across all actual Definition-5.14 parts

Locked source: arXiv:2408.07818v3, Definition 3.1(1)--(3), Definition 5.14
and the complete-component decomposition preceding (5.58), used in (5.61),
printed pp. 25--26, 49, 52--53; Definition 7.3(1), (4) and Remark 7.4,
printed pp. 64--65.

The genuine bottom-end maps of the actual component restrictions, together
with unique complete-component ownership, identify the dependent family
of all actual bottom ends with the ORIGINAL bottom-end carrier. Empty-line
ends and the empty residual part are retained. The resulting measurable
phase coordinates commute with the all-edge/real-time state equivalence.
Consequently an assembled state has a prescribed original bottom exactly
when every part has its corresponding prescribed bottom.

No carrier, partition or state-alignment premise is supplied. These are
reader-carrier equivalences and exact bottom conditions, not star-edge
integration coordinates, measure-preservation statements, singular fiber
product identities or associated-operator factorization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

/-- Every original bottom end belongs to exactly one actual component
slot, and is recovered by that restriction's literal bottom-end decoder. -/
def definition514ComponentBottomEndFamilyEquiv :
    (Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) ≃
      M.1.data.incidence.BottomEnd :=
  Equiv.ofBijective
    (fun entry => definition514ComponentBottomEndSource M Hprev entry.1 entry.2)
    ⟨by
      rintro ⟨first, firstEnd⟩ ⟨second, secondEnd⟩ same
      change definition514ComponentBottomEndSource M Hprev first firstEnd =
        definition514ComponentBottomEndSource M Hprev second secondEnd at same
      have firstMember : M.1.data.incidence.moleculeComponentOfEdge
          (definition514ComponentBottomEndSource M Hprev first firstEnd).1 ∈
          definition514ActualComponentSet M Hprev first :=
        ((definition514ActualComponentRestriction M Hprev first
          ).bottomEndEquiv.symm firstEnd).2
      have secondMember : M.1.data.incidence.moleculeComponentOfEdge
          (definition514ComponentBottomEndSource M Hprev second secondEnd).1 ∈
          definition514ActualComponentSet M Hprev second :=
        ((definition514ActualComponentRestriction M Hprev second
          ).bottomEndEquiv.symm secondEnd).2
      have samePart : first = second :=
        definition514ActualComponentSet_owner_unique M Hprev firstMember (by
          rw [same]
          exact secondMember)
      subst second
      have sameEnd : firstEnd = secondEnd :=
        (definition514ActualComponentRestriction M Hprev first
          ).bottomEndEquiv.symm.injective (Subtype.ext same)
      subst secondEnd
      rfl,
    by
      intro endEdge
      obtain ⟨part, member⟩ := definition514ActualComponentSet_owner_exists M Hprev
        (M.1.data.incidence.moleculeComponentOfEdge endEdge.1)
      let restriction := definition514ActualComponentRestriction M Hprev part
      let retained : ComponentRestrictionBottomEnd M.1.data
          (definition514ActualComponentSet M Hprev part) := ⟨endEdge, member⟩
      refine ⟨⟨part, restriction.bottomEndEquiv retained⟩, ?_⟩
      exact congrArg Subtype.val (restriction.bottomEndEquiv.symm_apply_apply retained)⟩

/-- The dependent family equivalence is exactly the existing original
bottom-end source reader, with its full bottom-end membership retained. -/
@[simp]
theorem definition514ComponentBottomEndFamilyEquiv_apply
    (entry : Σ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) :
    definition514ComponentBottomEndFamilyEquiv M Hprev entry =
      definition514ComponentBottomEndSource M Hprev entry.1 entry.2 := rfl

/-- Reindex all original bottom phases by their actual component slots.
There is no nonempty-end or nonempty-component hypothesis. -/
def definition514AssociatedBottomMeasurableEquiv (d : ℕ) :
    Definition73BottomEndPhaseConfiguration d M.1.data.incidence ≃ᵐ
      (∀ part : Option (Definition514SingleRoot M Hprev),
        Definition73BottomEndPhaseConfiguration d
          (definition514ComponentPart M Hprev part).data.incidence) :=
  (MeasurableEquiv.piCongrLeft
    (fun _ : M.1.data.incidence.BottomEnd => PhasePoint d)
    (definition514ComponentBottomEndFamilyEquiv M Hprev)).symm.trans
      (MeasurableEquiv.piCurry
        (fun part (_ : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd) =>
          PhasePoint d))

/-- Each local bottom phase is read at the exact original bottom end. -/
@[simp]
theorem definition514AssociatedBottomMeasurableEquiv_apply (d : ℕ)
    (bottom : Definition73BottomEndPhaseConfiguration d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part =
      fun endEdge => bottom (definition514ComponentBottomEndSource M Hprev part endEdge) := rfl

/-- Splitting the full original associated state and then reading one
part's bottom is exactly splitting the original state's bottom phases. -/
theorem definition514AssociatedStateMeasurableEquiv_bottom (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d M.1.data.incidence)
    (part : Option (Definition514SingleRoot M Hprev)) :
    definition73BottomEndPhaseRestriction
        (definition514AssociatedStateMeasurableEquiv M Hprev d state part).1 =
      definition514AssociatedBottomMeasurableEquiv M Hprev d
        (definition73BottomEndPhaseRestriction state.1) part := by
  rw [definition514AssociatedStateMeasurableEquiv_apply,
    definition514AssociatedBottomMeasurableEquiv_apply]
  funext endEdge
  change state.1
      ((definition514ActualComponentRestriction M Hprev part).edgeEquiv.symm endEdge.1).1 =
    state.1 (definition514ComponentBottomEndSource M Hprev part endEdge).1
  exact congrArg state.1
    (definition514ComponentBottomEndSource_edge M Hprev part endEdge).symm

/-- Inverse assembly satisfies a prescribed ORIGINAL bottom exactly when
each independently supplied component state has the corresponding bottom.
This uses the genuine full coordinate equivalence, not an alignment premise. -/
theorem definition514AssociatedStateMeasurableEquiv_symm_bottom_iff (d : ℕ)
    (states : ∀ part : Option (Definition514SingleRoot M Hprev),
      Definition73AllEdgeRealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence)
    (bottom : Definition73BottomEndPhaseConfiguration d M.1.data.incidence) :
    definition73BottomEndPhaseRestriction
        ((definition514AssociatedStateMeasurableEquiv M Hprev d).symm states).1 = bottom ↔
      ∀ part, definition73BottomEndPhaseRestriction (states part).1 =
        definition514AssociatedBottomMeasurableEquiv M Hprev d bottom part := by
  let assembled := (definition514AssociatedStateMeasurableEquiv M Hprev d).symm states
  have readers : ∀ part, definition73BottomEndPhaseRestriction (states part).1 =
      definition514AssociatedBottomMeasurableEquiv M Hprev d
        (definition73BottomEndPhaseRestriction assembled.1) part := by
    intro part
    simpa only [assembled, MeasurableEquiv.apply_symm_apply] using
      definition514AssociatedStateMeasurableEquiv_bottom M Hprev d assembled part
  constructor
  · intro same part
    exact (readers part).trans (congrArg
      (fun value => definition514AssociatedBottomMeasurableEquiv M Hprev d value part) same)
  · intro everyPart
    apply (definition514AssociatedBottomMeasurableEquiv M Hprev d).injective
    funext part
    exact (readers part).symm.trans (everyPart part)

end

end Boltzmann.HardSphere
