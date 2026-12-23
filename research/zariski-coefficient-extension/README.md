# Extending the coefficients of a vanishing polynomial

Let $K\subseteq L$ be fields and suppose two families of $K$-rational points satisfy the following condition. Every polynomial over $K$ that vanishes on the smaller family also vanishes on the larger family. Lean verifies that the same implication holds for polynomials with coefficients in $L$. In particular it applies to the frozen rational Zariski-density condition for a subgroup of $\mathrm{SL}_2(\mathbb Q)$ with coefficients in $\mathbb Q_p$. [McKay and Serre’s Kourovka question](https://arxiv.org/html/1401.0300v52#p691.1) · [Prior local-density argument](https://github.com/lean4human/L4H-20261217-163549-4054-ZariskiDenseNoFiniteQuotients/issues/2#issuecomment-7875554789)

Choose a $K$-basis of $L$. For each coordinate, apply the corresponding $K$-linear map to the coefficients of the given polynomial. At a $K$-rational assignment, taking its value in $L$ and then projecting the result gives the same number as evaluating the projected polynomial over $K$. This holds term by term because every monomial value belongs to $K$. If the original polynomial vanishes on the smaller family, all projected polynomials do as well. They vanish on the larger family by hypothesis. All coordinates of the original polynomial's value then vanish at every point in that family.

For a check with $K=\mathbb Q$, $L=\mathbb Q(i)$, use $(1+i)X^2+2iX$ at $X=2$. The value is $4+8i$. Its two coordinates agree with the values $4$ and $8$ of $X^2$ and $X^2+2X$, respectively.

## Denominators from a rational dilation

The cusp argument gives an upper unipotent subgroup whose rational parameters are stable under a nontrivial rational dilation. Lean verifies the denominator step. Write a dilation as a reduced fraction $a/b$ of nonnegative integers with $b>0$. For an additive parameter subgroup stable under this dilation, Bézout coefficients for $a,b$ express $x/b$ as an integer combination of $(a/b)x$ and $x$. Iteration puts $x/b^n$ in the subgroup for all $n$. If $p$ divides $b$, multiplying by $(b/p)^n$ gives $x/p^n$. The same result is checked for the upper transvections in $\mathrm{SL}_2(\mathbb Q)$. [Cusp argument and dilation proof](https://github.com/lean4human/L4H-20261217-163549-4054-ZariskiDenseNoFiniteQuotients/issues/2#issuecomment-7926755846)

For example, take dilation $2/15$ and initial parameter three. The combination $-7(2/15)x+x$ equals $x/15$. At the second iteration the result is $1/75$. Multiplication by 25 and by nine gives $1/3$ and $3/25$, the two parameters obtained by clearing a squared prime divisor of 15.

## Verification

Use Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From here run `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`, then `lean --trust=0 -DwarningAsError=true CoefficientExtension.lean`. Check the denominator statements with `lean --trust=0 -DwarningAsError=true CuspDenominators.lean`. The audits list `propext`, `Classical.choice` and `Quot.sound`. The remaining local and adelic closure arguments and the full frozen target remain pending in Lean. Original files in this directory are available under CC BY 4.0. [Frozen target](../../lean/targets/proposition/Target.lean) · [License](https://creativecommons.org/licenses/by/4.0/)
