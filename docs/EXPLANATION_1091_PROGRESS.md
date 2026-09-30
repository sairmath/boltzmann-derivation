# Explanation batch 1091: actual finite approximation and original series tail

Consumer: F(app)+F(rem) in (14.17) and the leading diameter comparison before (14.27), then P6.1/Theorem 1.

Both finite approximations retain the literal initial input and positive-order original-class coefficients from orders1 through offset. The actual positive-minus-zero finite difference is bounded by sqrt(epsilon) if the numerical diameter ratio is <=1/2 and offset*epsilon<=1. Finite geometric summation of the positive-order powers costs at most one, with no further loss in the epsilon rate.

The actual full coefficient series is already absolutely summable. Splitting that SAME sum gives the exact finite zero approximation plus the original positive-order tail. Its actual difference from the full series is the negative tail, so the existing shifted Bol tail bound H*r^(offset+1)/(1-r) applies. Neither summability nor the series/approximation identity is assumed.

Continuity at zero and an Archimedean layer choice supply one numerical L0(d,T,beta,R) forcing the diameter ratio <=1/2 uniformly whenever L*tau<=T, before any input, molecule, diameter or layer index.

The literal cutoff is evaluated as a REAL Lambda first. With offset=ceil(Lambda-1)-1, the interval1..offset is exactly 1<=n<Lambda-1. An explicit bijection identifies the Fin offset indices with those and only those actual paper orders, each once. The last retained index remains strictly below Lambda-1. At epsilon<=exp(-2), the actual real equation1.32 scales exceed one in every permitted layer, so the interpretation applies. No rounded scale recurrence is introduced.

Validation: four targets PASS in21.527,16.102,18.756,4.529 seconds; eleven-declaration audit PASS in26.679 seconds with only propext,Classical.choice and Quot.sound. Pinned Lean4.32.1,trust=0,Werror,autoImplicit=false,default budgets,one compiler. Failures preserved before repair, no unchanged successful checks repeated.

The remaining assembly must choose the SAME q and actual current-layer cutoff in these finite sums, absorb the numerical zero-series tail at that cutoff and supply the remaining input-replacement/physical IN/subleading estimates for (14.27) and positive-layer P6.1. Chapter15 follows. No chapter closure or general13.13/nonfull extension is claimed.
