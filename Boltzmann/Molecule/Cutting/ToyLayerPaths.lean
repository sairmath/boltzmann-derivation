module

public import Boltzmann.Molecule.Cutting.ToyLayerIncidence
public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Particle-line connectivity inside selected layer intervals

The proofs follow the existing oriented `LineTraversal`, retaining each actual
parent bond. Layer monotonicity keeps every intermediate atom between its two
endpoint layers. In particular, line occurrence is never replaced by the
existence of an atom at an arbitrary layer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

noncomputable section

variable {M : RawIncidence}

private theorem toy_traversal_layer_le (data : LayerData M)
    (hdata : data.WellFormed) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    {atom : M.Atom} (hatom : atom ∈ walk.atoms) :
    (data.atomLayer start).1 ≤ (data.atomLayer atom).1 := by
  induction walk with
  | @finish incoming top current serial =>
      have heq : atom = current := by simpa using hatom
      subst atom
      exact le_rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at hatom
      rcases hatom with rfl | hatom
      · exact le_rfl
      · exact (hdata.parentLayersMonotone ⟨bond, parentVia⟩).trans (ih hatom)

private theorem toy_traversal_prefix_connected (data : LayerData M)
    (hdata : data.WellFormed) (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    {last : M.Atom} (hlast : last ∈ walk.atoms)
    (hstartA : start ∈ A) (hlastA : last ∈ A) :
    M.SameBondComponentWithin A ⟨start, hstartA⟩ ⟨last, hlastA⟩ := by
  induction walk with
  | @finish incoming top current serial =>
      have heq : last = current := by simpa using hlast
      subst last
      exact Relation.EqvGen.refl _
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at hlast
      rcases hlast with rfl | hlast
      · exact Relation.EqvGen.refl _
      · have hparentA := hconvex child last parent hstartA hlastA
          (hdata.parentLayersMonotone ⟨bond, parentVia⟩)
          (data.toy_traversal_layer_le hdata rest hlast)
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨bond, parentVia⟩))
          (ih hlast hparentA)

private theorem toy_traversal_connected (data : LayerData M)
    (hdata : data.WellFormed) (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (first second : M.AtomIn A)
    (hfirstWalk : first.1 ∈ walk.atoms) (hsecondWalk : second.1 ∈ walk.atoms) :
    M.SameBondComponentWithin A first second := by
  induction walk with
  | @finish incoming top current serial =>
      have hf : first.1 = current := by simpa using hfirstWalk
      have hs : second.1 = current := by simpa using hsecondWalk
      have heq : first = second := Subtype.ext (hf.trans hs.symm)
      subst second
      exact Relation.EqvGen.refl _
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at hfirstWalk hsecondWalk
      rcases hfirstWalk with hfirstEq | hfirstRest
      · have hchildA : child ∈ A := hfirstEq ▸ first.2
        have hpath := data.toy_traversal_prefix_connected hdata A hconvex
          (.step serial parentVia rest) (List.mem_cons.mpr hsecondWalk) hchildA second.2
        exact (show (⟨child, hchildA⟩ : M.AtomIn A) = first from
          Subtype.ext hfirstEq.symm) ▸ hpath
      · rcases hsecondWalk with hsecondEq | hsecondRest
        · have hchildA : child ∈ A := hsecondEq ▸ second.2
          have hpath := data.toy_traversal_prefix_connected hdata A hconvex
            (.step serial parentVia rest) (List.mem_cons_of_mem _ hfirstRest) hchildA first.2
          exact (show (⟨child, hchildA⟩ : M.AtomIn A) = second from
            Subtype.ext hsecondEq.symm) ▸ Relation.EqvGen.symm _ _ hpath
        · exact ih hfirstRest hsecondRest

/-- Atoms on the same particle line are connected inside any selected carrier
that contains every atom between the endpoint layers. The proof uses the
source's complete oriented line traversal, not a cardinality comparison. -/
theorem toy_sameLine_connected_of_layer_convex (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (A : Finset M.Atom)
    (hconvex : ∀ first last middle : M.Atom, first ∈ A → last ∈ A →
      (data.atomLayer first).1 ≤ (data.atomLayer middle).1 →
      (data.atomLayer middle).1 ≤ (data.atomLayer last).1 → middle ∈ A)
    (line : M.Line) (first second : M.AtomIn A)
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin A first second := by
  classical
  rcases hpath.formsPath line with hempty | ⟨_, _, start, walk, _, _, hwalk⟩
  · have hf := (M.mem_atomsOnLine line first.1).mpr hfirst
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line hempty.1] at hf
    exact False.elim (Finset.notMem_empty _ hf)
  · have hfirstWalk : first.1 ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line first.1).mpr hfirst))
    have hsecondWalk : second.1 ∈ walk.atoms := List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk hwalk
        ((M.mem_atomsOnLine line second.1).mpr hsecond))
    clear hwalk
    exact data.toy_traversal_connected hdata A hconvex walk first second
      hfirstWalk hsecondWalk

/-- The exact `MU` carrier of Definition 11.23 has connected particle-line
intersections. No atom in the top layer is required. -/
theorem toyUpper_sameLine_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (lower upper : AtomLayer data.bounds) (line : M.Line)
    (first second : M.AtomIn (data.toyUpperAtoms lower upper))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin (data.toyUpperAtoms lower upper) first second := by
  apply data.toy_sameLine_connected_of_layer_convex hdata hpath _ ?_ line first second hfirst hsecond
  intro first last middle hfirst hlast hlo hhi
  have hf := (data.mem_toyUpperAtoms lower upper first).mp hfirst
  have hl := (data.mem_toyUpperAtoms lower upper last).mp hlast
  exact (data.mem_toyUpperAtoms lower upper middle).mpr ⟨lt_of_lt_of_le hf.1 hlo, hhi.trans hl.2⟩

/-- The open middle carrier retains the whole interval between any two of
its atoms on a particle line. -/
theorem toyMiddle_sameLine_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (lower upper : AtomLayer data.bounds) (line : M.Line)
    (first second : M.AtomIn (data.toyMiddleAtoms lower upper))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin (data.toyMiddleAtoms lower upper) first second := by
  apply data.toy_sameLine_connected_of_layer_convex hdata hpath _ ?_ line first second hfirst hsecond
  intro first last middle hfirst hlast hlo hhi
  have hf := (data.mem_toyMiddleAtoms lower upper first).mp hfirst
  have hl := (data.mem_toyMiddleAtoms lower upper last).mp hlast
  exact (data.mem_toyMiddleAtoms lower upper middle).mpr
    ⟨lt_of_lt_of_le hf.1 hlo, lt_of_le_of_lt hhi hl.2⟩

/-- The half-open interval used by `v*` also has connected particle-line
intersections, proved from the complete oriented line traversal. -/
theorem toyConnection_sameLine_connected (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (lower upper : AtomLayer data.bounds) (line : M.Line)
    (first second : M.AtomIn (data.toyConnectionAtoms lower upper))
    (hfirst : M.AtomOnLine first.1 line) (hsecond : M.AtomOnLine second.1 line) :
    M.SameBondComponentWithin (data.toyConnectionAtoms lower upper) first second := by
  apply data.toy_sameLine_connected_of_layer_convex hdata hpath _ ?_ line first second hfirst hsecond
  intro first last middle hfirst hlast hlo hhi
  have hf := (data.mem_toyConnectionAtoms lower upper first).mp hfirst
  have hl := (data.mem_toyConnectionAtoms lower upper last).mp hlast
  exact (data.mem_toyConnectionAtoms lower upper middle).mpr
    ⟨hf.1.trans hlo, lt_of_le_of_lt hhi hl.2⟩

/-- The exceptional-middle-component estimate in Definition 11.23(3), with
single-line component uniqueness derived from the original path certificate.
The remaining coverage input states actual crossing-line incidence. -/
theorem toyMiddle_exceptional_card_le_connectedCrossings_of_paths (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed)
    (lower previous upper : AtomLayer data.bounds)
    (hcoverage : ∀ component ∈ data.toyExceptionalComponents orientation
      (data.toyMiddleAtoms lower upper) (data.linesCrossingAt previous),
      ∃ line ∈ data.linesCrossingAt previous,
        data.LineMeetsToyComponent orientation (data.toyMiddleAtoms lower upper) component line) :
    (data.toyExceptionalComponents orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous)).card ≤
    (data.toyConnectedCrossings orientation (data.toyMiddleAtoms lower upper)
      (data.linesCrossingAt previous)).card := by
  apply data.toyExceptionalComponents_card_le_connectedCrossings orientation _ _ hcoverage
  intro line _ first second hfirst hsecond
  obtain ⟨a, ha, haline⟩ := hfirst
  obtain ⟨b, hb, hbline⟩ := hsecond
  have hsame := data.toyMiddle_sameLine_connected hdata hpath lower upper line a b haline hbline
  exact ha.symm.trans (((M.inducedBondMultigraph orientation _).componentOf_eq_iff _ _).mpr
    ((M.inducedBondMultigraph_sameComponent_iff orientation _ _ _).mpr hsame)) |>.trans hb

/-- Proposition 11.24's upper-component bound, with within-line connectivity
proved from the existing well-formed line paths. The remaining coverage
premise is the explicit local root-line connectivity supplied by the
Proposition 10.4 route; it is not the desired component count. -/
theorem toyUpper_componentNumber_le_crossingCount_of_paths (data : LayerData M)
    (hdata : data.WellFormed) (hpath : M.LinePathWellFormed)
    (orientation : M.BondOrientationWellFormed) (lower upper : AtomLayer data.bounds)
    (hcoverage : ∀ atom : M.AtomIn (data.toyUpperAtoms lower upper),
      ∃ line ∈ data.linesCrossingAt upper,
        ∃ other : M.AtomIn (data.toyUpperAtoms lower upper),
          M.AtomOnLine other.1 line ∧
          M.SameBondComponentWithin (data.toyUpperAtoms lower upper) atom other) :
    M.bondComponentNumber (data.toyUpperAtoms lower upper) ≤ data.toyCrossingCount upper := by
  exact data.toyUpper_componentNumber_le_crossingCount orientation lower upper hcoverage
    (fun line _ => data.toyUpper_sameLine_connected hdata hpath lower upper line)

end
end Boltzmann.Molecule.LayerData
