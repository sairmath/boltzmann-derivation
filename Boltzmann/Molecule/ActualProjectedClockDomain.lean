module

public import Boltzmann.Molecule.Definition75ChronologicalTimeSector
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Actual projected clock domain

Locked arXiv:2408.07818v3, printed90--91, the projected domain in
equation(9.85) and the root-coordinate argument leading to(9.91).
The domain below is the literal image of the original strict layered
domain(7.5) after omitting an arbitrary finite set of atom coordinates.
Membership retains an existential full clock satisfying all original
layer windows and parent inequalities.

Coordinate restriction is an open map: split the full product into the
retained and omitted coordinates by the existing product homeomorphism,
then use the first projection. Thus the actual image is open and Borel
measurable. It is not a fixed-omitted-clock fiber, and no measurable-image
principle or marginal integral is assumed. No volume estimate is claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualProjectedClockDomain

open Classical MeasureTheory

noncomputable section

/-- The paper's actual projected domain, with the original full clock
existentially quantified rather than fixing its omitted coordinates. -/
def projectedDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (omitted : Finset M.Atom) :
    Set (↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ) :=
  (fun times : Definition73RealAtomTimes M =>
    fun atom : ↥((Finset.univ : Finset M.Atom) \ omitted) => times atom.1) ''
      definition73RealAssociatedTimeDomain layers tau

/-- Exact projected membership keeps every original strict constraint,
including constraints involving an omitted atom. -/
theorem mem_projectedDomain_iff
    {M : RawIncidence} {layers : LayerData M} {tau : PositiveLayerWidth}
    {omitted : Finset M.Atom}
    {retained : ↥((Finset.univ : Finset M.Atom) \ omitted) → ℝ} :
    retained ∈ projectedDomain layers tau omitted ↔
      ∃ times : Definition73RealAtomTimes M,
        (∀ atom,
          (((layers.atomLayer atom).1 : ℝ) - 1) * (tau.1 : ℝ) < times atom ∧
          times atom < ((layers.atomLayer atom).1 : ℝ) * (tau.1 : ℝ)) ∧
        (∀ parent child, M.Parent parent child → times child < times parent) ∧
        (∀ atom : ↥((Finset.univ : Finset M.Atom) \ omitted),
          times atom.1 = retained atom) := by
  constructor
  · rintro ⟨times, member, equal⟩
    exact ⟨times, member.1, member.2, fun atom => congrFun equal atom⟩
  · rintro ⟨times, windows, parents, restriction⟩
    exact ⟨times, ⟨windows, parents⟩, funext restriction⟩

/-- Literal restriction to the remaining coordinates is an open map,
including when either the retained or omitted carrier is empty. -/
theorem isOpenMap_restrict
    (M : RawIncidence) (omitted : Finset M.Atom) :
    IsOpenMap (fun times : Definition73RealAtomTimes M =>
      fun atom : ↥((Finset.univ : Finset M.Atom) \ omitted) => times atom.1) := by
  exact isOpenMap_fst.comp
    (Homeomorph.piEquivPiSubtypeProd
      (fun atom : M.Atom => atom ∈ ((Finset.univ : Finset M.Atom) \ omitted))
      (fun _ : M.Atom => ℝ)).isOpenMap

/-- Openness is inherited from the original strict domain through an
actual open coordinate projection, not from a general measurable image. -/
theorem isOpen_projectedDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (omitted : Finset M.Atom) :
    IsOpen (projectedDomain layers tau omitted) := by
  exact isOpenMap_restrict M omitted _
    (isOpen_definition73RealAssociatedTimeDomain layers tau)

/-- The literal projected clock domain is Borel measurable in the
retained real coordinate product. -/
theorem measurableSet_projectedDomain
    {M : RawIncidence} (layers : LayerData M) (tau : PositiveLayerWidth)
    (omitted : Finset M.Atom) :
    MeasurableSet (projectedDomain layers tau omitted) := by
  exact (isOpen_projectedDomain layers tau omitted).measurableSet

end

end Boltzmann.Molecule.ActualProjectedClockDomain
