# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s square-root-scale conjecture for consecutive triangle Ramsey number differences

## Original statement

    Does the following limit hold?
    
    $$\lim_{n\to\infty}\frac{R(3,n+1)-R(3,n)}{\sqrt n}=0.$$

## Source or original work

    Paul Erdős, Some new problems and results in graph theory and other branches of combinatorial mathematics (1981), section 1, printed page 11, equation (10).

## Definitions and assumptions

    Let $n$ run through the positive integers. The two-colour Ramsey number $R(3,n)$ is the least integer $N$ such that every red–blue edge colouring of the complete graph $K_N$ contains a red triangle or a blue clique on $n$ vertices. Equivalently, every simple graph on $N$ vertices contains a triangle or an independent set of size $n$.

## Source attribution

Authors: Paul Erdős

Location: Section 1, printed page 11, equation (10), introduced by the word “Probably” (PDF page 3).

Registration kind: `written-result`

Paul Erdős posed equation (10) in the 1981 paper. Jeong Han Kim proved a lower bound of quadratic order divided by a logarithm in 1995. If the conjectured limit were zero, telescoping would give an upper bound of order n to the three-halves power. Kim’s lower bound grows faster, so the conjecture is false. Erdős’s earlier lower bound, recalled in equation (5) of the 1981 paper, already gives the same contradiction.

Previous manuscript commit: `34f1c1290e8f42e070fe304b6de8bd19ea5d9439`

## 中文题名

埃尔德什关于相邻三角形拉姆齐数之差的平方根尺度猜想

## 中文题面

下列极限是否成立？

$$\lim_{n\to\infty}\frac{R(3,n+1)-R(3,n)}{\sqrt n}=0.$$

## 中文假设

令 $n$ 取正整数。二色拉姆齐数 $R(3,n)$ 是满足下述条件的最小整数 $N$。对完全图 $K_N$ 的边作任意红蓝二染色，总存在红色三角形或含 $n$ 个顶点的蓝色团。等价地，任意有 $N$ 个顶点的简单图都含有三角形或大小为 $n$ 的独立集。

## 中文来源说明

保罗·埃尔德什，《图论与组合数学其他分支中的若干新问题和结果》（1981），第 1 节，印本第 11 页，式（10）。

## Mathematical value

This target preserves the square-root normalization in equation (10) and makes the historical conjecture available for a formally verified refutation.

## 中文价值说明

固定式（10）的平方根归一化尺度，使这条历史猜想的否证可接受形式化核验。
