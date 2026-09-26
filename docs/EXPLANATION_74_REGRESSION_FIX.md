# Explanation 74 integration regression fix

The integration build found that Stage 3's restricted Four module already
had a private theorem named `downStep_allDegreeFour_of_pieceIsFour`. Its
local case analysis duplicated the proof now shared publicly by batch 74.

The private duplicate is removed. The old restricted-Four consumer calls
the shared theorem with its explicit actual raw-cut incidence. The old
helper's additional nonempty conclusion is recovered directly at the
consumer from the Four singleton witness and the existing cut-subset
lemma. The public `p1218_selectPart_native_four_bound` signature and its
subsequent restricted-connectivity argument are unchanged.

The affected module passed strict pinned Lean 4.32.1 compilation. Its
public consumer and the shared theorem passed the targeted trust-zero
axiom audit using only `propext`, `Classical.choice`, and `Quot.sound`.
