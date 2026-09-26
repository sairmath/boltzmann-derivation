# Explanation batch 121: persistent upper-focus geometry

The first actual Stage 5 cut now supplies a local phase invariant containing
only current focus inclusion, closure under surviving ov-children, no C-bottom
fixed end in the focus, and no C-top fixed end in its complement. Restriction
preserves inclusion and closure. Direct port geometry proves that cutting a
highest focus singleton or pairing it with any current degree-three
ov-neighbour preserves both fixed-end conditions. A parent partner lies
outside the focus; a child partner lies inside. The two-neighbour segment
lemmas handle both orientations without an ambient UP invariant or a
C-only restriction.

For a highest remaining atom in the frozen original live focus, the last
original live bond has a removed predecessor after the anchor has been cut.
Its broken segment bounds current degree by three. The local no-bottom
condition bounds degree below by two and gives the exact Two singleton
shape when equality holds. Exhausting the focus restores global no-C-top.

Both new modules and the nine-declaration audit pass pinned Lean 4.32.1
with trust zero, warnings as errors, no auto-implicit parameters and the
default budgets and linters. The audit is limited to the standard axioms
propext, Classical.choice and Quot.sound. No finite sweep or 3COMPUP gain
is asserted yet; the next step constructs the actual finite trace and Run.
