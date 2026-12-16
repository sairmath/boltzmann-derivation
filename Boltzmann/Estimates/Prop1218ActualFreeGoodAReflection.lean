module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePieceForms
public import Boltzmann.Molecule.Cutting.Prop1218ActualOutputSplittingData

/-!
# Original Good33A witnesses lift to the same physical free output

The selected atom and port equivalences lift the original pair and its
fixed ends literally. Exact later piece forms and the convex physical
phase reader preserve all four original separation alternatives. No
native phase assignment or additional goodness hypothesis is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- A good original 33A witness for a literal decoded native 33A piece
is good on that same free output with its physically read original D. -/
theorem q1218_actual_free_goodThirtyThreeA_reflect
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A E : Finset data.incidence.Atom) (inside : E ⊆ A)
    (convex : ∀ a ∈ A, ∀ b ∈ A, ∀ c,
      Relation.TransGen data.incidence.Parent a c →
      Relation.TransGen data.incidence.Parent c b → c ∈ A)
    {d : ℕ} (D : data.incidence.SplittingData d) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let V := Finset.univ.filter (fun a => decode a ∉ E)
    let nativeD := p1218_actual_output_splittingData data wf A true D
    ∀ B : Finset free.incidence.Atom,
      free.incidence.PieceIsThirtyThreeA V B →
      data.incidence.GoodThirtyThreeA (Finset.univ \ E) (B.image decode) D →
      free.incidence.GoodThirtyThreeA V B nativeD := by
  intro free atoms decode V nativeD B shape good
  let M := data.incidence
  let ports := generalCutOutputPortEquiv data wf A true
  have injective : Function.Injective decode := fun _ _ same => atoms.injective (Subtype.ext same)
  obtain ⟨_, owner, _, _, _⟩ := p1218_actual_output_literal_decoders data wf A true
  change ∀ r : free.incidence.Port, M.portAtom (ports r).val = decode (free.incidence.portAtom r) at owner
  obtain ⟨_, first, last, different, pair, p, q, firstEnd, lastEnd, separation⟩ := good
  have firstMember : first ∈ B.image decode := by rw [pair]; simp
  have lastMember : last ∈ B.image decode := by rw [pair]; simp
  obtain ⟨first, firstIn, rfl⟩ := Finset.mem_image.mp firstMember
  obtain ⟨last, lastIn, rfl⟩ := Finset.mem_image.mp lastMember
  have pSelected : decide (M.portAtom p ∈ A) = true := by
    apply decide_eq_true
    rw [firstEnd.1]
    exact of_decide_eq_true (atoms first).property
  have qSelected : decide (M.portAtom q ∈ A) = true := by
    apply decide_eq_true
    rw [lastEnd.1]
    exact of_decide_eq_true (atoms last).property
  let firstPort := ports.symm ⟨p, pSelected⟩
  let lastPort := ports.symm ⟨q, qSelected⟩
  have firstPortSame : (ports firstPort).val = p := congrArg Subtype.val (ports.apply_symm_apply _)
  have lastPortSame : (ports lastPort).val = q := congrArg Subtype.val (ports.apply_symm_apply _)
  have firstOwner : free.incidence.portAtom firstPort = first := by
    apply injective
    rw [← owner, firstPortSame]
    exact firstEnd.1
  have lastOwner : free.incidence.portAtom lastPort = last := by
    apply injective
    rw [← owner, lastPortSame]
    exact lastEnd.1
  have firstFixed : free.incidence.PieceFixedEndAt V B first firstPort := by
    refine ⟨firstOwner, ?_⟩
    have form := p1218_actual_free_piece_portForm data wf regular A E inside B firstPort
      (firstOwner ▸ firstIn)
    change free.incidence.piecePortForm V B firstPort =
      M.piecePortForm (Finset.univ \ E) (B.image decode) (ports firstPort).val at form
    rw [firstPortSame] at form
    exact form.trans firstEnd.2
  have lastFixed : free.incidence.PieceFixedEndAt V B last lastPort := by
    refine ⟨lastOwner, ?_⟩
    have form := p1218_actual_free_piece_portForm data wf regular A E inside B lastPort
      (lastOwner ▸ lastIn)
    change free.incidence.piecePortForm V B lastPort =
      M.piecePortForm (Finset.univ \ E) (B.image decode) (ports lastPort).val at form
    rw [lastPortSame] at form
    exact form.trans lastEnd.2
  have phase (r : free.incidence.Port) :
      (nativeD.x (free.incidence.portEdge r), nativeD.v (free.incidence.portEdge r)) =
        (D.x (M.portEdge (ports r).val), D.v (M.portEdge (ports r).val)) :=
    (p1218_actual_output_splittingData_phase data wf A true D (free.incidence.portEdge r)).trans
      (p1218_actual_free_convex_phase_reader_port data wf A convex d (fun e => (D.x e, D.v e)) r)
  have positions (r : free.incidence.Port) : nativeD.x (free.incidence.portEdge r) =
      D.x (M.portEdge (ports r).val) := congrArg Prod.fst (phase r)
  have velocities (r : free.incidence.Port) : nativeD.v (free.incidence.portEdge r) =
      D.v (M.portEdge (ports r).val) := congrArg Prod.snd (phase r)
  refine ⟨shape, first, last, fun same => different (congrArg decode same), ?_,
    firstPort, lastPort, firstFixed, lastFixed, ?_⟩
  · apply Finset.image_injective injective
    simpa only [Finset.image_insert, Finset.image_singleton] using pair
  · rcases separation with position | velocity | time | layer
    · left
      change D.epsOneMinusUpsilon ≤ dist (nativeD.x _) (nativeD.x _)
      rw [positions firstPort, positions lastPort, firstPortSame, lastPortSame]
      exact position
    · right; left
      change D.epsOneMinusUpsilon ≤ dist (nativeD.v _) (nativeD.v _)
      rw [velocities firstPort, velocities lastPort, firstPortSame, lastPortSame]
      exact velocity
    · exact Or.inr (Or.inr (Or.inl time))
    · exact Or.inr (Or.inr (Or.inr layer))

end Boltzmann.HardSphere
