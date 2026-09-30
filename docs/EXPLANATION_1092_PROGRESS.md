# Explanation batch 1092: the same finite input and actual-cutoff tail absorption

Consumer: the two leading approximation errors before (14.27), then P6.1 and Theorem 1.

The SAME q supplies the literal previous-layer input and true spatial derivative. The actual CURRENT Lambda_(previous+1) is evaluated by equation (1.32), with the exact strict order count from1091. One epsilon threshold before q and the layer supplies the finite input displacement budget and Lambda>1. Thus the actual positive and zero finite approximations differ in the shifted Bol norm by at most sqrt(epsilon), under the numerical time ratio already supplied by1091.

The actual real scale is at least abs(log epsilon)^2 for every permitted layer and positive dimension. With N=ceil(Lambda_k-1), the explicit threshold epsilon<=exp(-max(2,4/log 2)) gives (1/2)^N<=epsilon^2. A second numerical threshold epsilon<=1/(2*max(1,R)) yields 2R*(1/2)^N<=epsilon. This is the actual geometric tail factor at the paper's real cutoff, uniform in the layer; no tail estimate is assumed or rounded scale recurrence substituted.

Validation: targets PASS15.715 and6.838 seconds; two-declaration isolated audit PASS15.822 seconds with only propext,Classical.choice and Quot.sound. Pinned Lean4.32.1,trust=0,Werror,autoImplicit=false,default budgets,one compiler. Failed logs preserved before repair and unchanged PASS checks not repeated.

The next composition must put the actual convergent series identity, finite norm bounds and these numerical thresholds together for the SAME q, with uniform numerical L0/epsilon0 before target time/data. Physical IN (14.2), input replacement (14.13), subleading positive-layer P6.1 and Chapter15 remain open. No general13.13/nonfull extension, agent, task or heartbeat is introduced.
