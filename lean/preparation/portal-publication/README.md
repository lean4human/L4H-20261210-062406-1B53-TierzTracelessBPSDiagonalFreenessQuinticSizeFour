# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tierz’s diagonal freeness question for traceless BPS cohomology at (p, N) = (5, 4)

## Original statement

    For $(p,N)=(5,4)$, is the traceless BPS cohomology $B_0^\bullet$ free as a graded module over the exterior algebra $\Lambda^\bullet H$ of the traceless diagonal creation modes? Equivalently, does there exist a graded complex vector space $M$ and an isomorphism
    $$
    B_0^\bullet \cong \Lambda^\bullet H\otimes_{\mathbb C}M
    $$
    of graded $\Lambda^\bullet H$-modules, with the exterior algebra acting by left multiplication on the first tensor factor?

## Source or original work

    Miguel Tierz, BPS spectra of Tr[Ψ^p] matrix models for odd p, arXiv:2604.27164v2 (25 August 2026). §6.3, p. 30, paragraphs on the traceless diagonal creation modes and the proposed graded-module isomorphism.

## Definitions and assumptions

    All vector spaces are over $\mathbb C$. Set $V=\mathfrak{sl}_4(\mathbb C)$, the vector space of trace-zero $4\times4$ matrices, and $E=\Lambda^\bullet V$. For matrix units $E_{ij}$ and the identity matrix $I_4$, let
    $$
    u_{ij}=E_{ij}-\tfrac{\delta_{ij}}{4} I_4,\qquad
    A_{ij}=\iota(u_{ij}),\qquad Q=\operatorname{tr}(A^5),
    $$
    where $\iota:V\to E$ is the degree-one inclusion and the matrix power uses the exterior product. The degree-five differential is $d(z)=Q\wedge z$. Its square vanishes, and $B_0^\bullet=\ker d/\operatorname{im}d$ carries the grading by exterior degree. The space $H=\operatorname{span}_{\mathbb C}\{u_{11},u_{22},u_{33},u_{44}\}$ is the three-dimensional space of traceless diagonal matrices. The $\Lambda^\bullet H$-action on cohomology is induced by left exterior multiplication through the inclusion $H\hookrightarrow V$.
