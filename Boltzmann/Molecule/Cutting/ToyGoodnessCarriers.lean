module

public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.Cutting.ToyModelIIOutputs

/-!
# Original coordinate readers on the actual Model II output carriers

The free-piece enumerations already supply the original edge, atom and line
identities. Restricting coordinates uses exactly these maps. The retained
layer data are readers of original layer labels; no new layering
well-formedness claim is made for an arbitrary subset.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

attribute [local instance] Classical.propDecidable

/-- Read the original layer labels on the existing free-piece identities. -/
noncomputable def toyFreeLayerReaders (M : RawIncidence) (layers : LayerData M)
    (A : Finset M.Atom) : LayerData (M.toyFreePiece A) where
  bounds := layers.bounds
  atomLayer := fun a => layers.atomLayer (M.toyFreeAtomEquiv A a).1
  startLayer := fun line => layers.startLayer (M.toyFreeLineEquiv A line).1
  finishLayer := fun line => layers.finishLayer (M.toyFreeLineEquiv A line).1

/-- Restrict original phase and real-time coordinates, preserving their
edge and atom identities through the already constructed free-piece maps. -/
noncomputable def toyFreeAssociatedReader (M : RawIncidence) (d : ℕ)
    (A : Finset M.Atom) (z : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d (M.toyFreePiece A) :=
  (fun e => z.1 (M.toyFreeEdgeEquiv A e).1,
    fun a => z.2 (M.toyFreeAtomEquiv A a).1)

/-- A retained port reads precisely the phase of its original edge,
including an original boundary bond that has become a free end. -/
theorem toyFreeAssociatedReader_port (M : RawIncidence) (d : ℕ)
    (A : Finset M.Atom) (z : Definition73AllEdgeRealAssociatedVariables d M)
    (p : (M.toyFreePiece A).Port) :
    (M.toyFreeAssociatedReader d A z).1 ((M.toyFreePiece A).portEdge p) =
      z.1 (M.portEdge (M.toyFreePortEquiv A p).1) := by
  simp only [toyFreeAssociatedReader, M.toyFreePiece_portEdge]

/-- A retained atom reads its own original event time. -/
theorem toyFreeAssociatedReader_time (M : RawIncidence) (d : ℕ)
    (A : Finset M.Atom) (z : Definition73AllEdgeRealAssociatedVariables d M)
    (a : (M.toyFreePiece A).Atom) :
    (M.toyFreeAssociatedReader d A z).2 a = z.2 (M.toyFreeAtomEquiv A a).1 := rfl

/-- Each phase of Model II evaluates goodness on its actual incidence
carrier. The lower support is the image under the original-coordinate
reader; upper entries retain the original coordinates. -/
def toyModelIIOutputGoodThirtyThree (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (D : Finset M.Atom) : M.ToyModelIIOutput D → Prop
  | .inl entry => (M.toyFreePiece D).ToyGoodThirtyThree (M.toyFreeLayerReaders layers D)
      d epsilon (M.toyFreeAssociatedReader d D '' support) entry.1.remaining entry.2
  | .inr entry => M.ToyGoodThirtyThree layers d epsilon support entry.1.up.remaining entry.2

/-- Goodness implies the existing shape predicate on the same actual
carrier, separately for every lower or upper output. -/
theorem toyModelIIOutputGoodThirtyThree_shape (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (D : Finset M.Atom) (entry : M.ToyModelIIOutput D)
    (h : M.toyModelIIOutputGoodThirtyThree layers d epsilon support D entry) :
    M.toyModelIIOutputThirtyThree D entry := by
  cases entry with
  | inl entry => exact h.pieceIsThirtyThree
  | inr entry => exact h.pieceIsThirtyThree

/-- Concatenating the lower phase before the upper phase retains every
good upper output. No assertion about a lower output is deduced from a sum. -/
theorem toyModelIIOutputGoodThirtyThree_upper_le (M : RawIncidence) (layers : LayerData M)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (D : Finset M.Atom)
    (lower : List ((M.toyFreePiece D).toyReverse.UpState × Finset (M.toyFreePiece D).Atom))
    (upper : List (ToyThreeCompState M × Finset M.Atom)) :
    M.toyUpCount (M.ToyGoodThirtyThree layers d epsilon support) (upper.map fun e => (e.1.up, e.2)) ≤
      ((M.toyModelIIOutputs D lower upper).filter fun entry =>
        M.toyModelIIOutputGoodThirtyThree layers d epsilon support D entry).length := by
  classical
  simp only [toyModelIIOutputs, List.filter_append, List.length_append,
    List.filter_map, List.length_map, toyUpCount]
  simp only [Function.comp_def, toyModelIIOutputGoodThirtyThree]
  exact Nat.le_add_left _ _

end Boltzmann.Molecule.RawIncidence
