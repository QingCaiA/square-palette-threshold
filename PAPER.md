# Proper edge colourings without a rainbow square at maximum degree five

QingCaiA · 13 December 2026 · [Authorship and licences](NOTICE.md) · [Lean concordance](CLAIMS.md) · [Literature review](PRIORITY.md)

**Abstract.** We realize arbitrary vertex-colouring constraints by proper edge-colourings avoiding a rainbow four-cycle on graphs of maximum degree and chromatic index five. The construction realizes every prescribed vertex colouring above the degree floor and has a computable upper endpoint for its gapless spectrum. We also produce arbitrarily large subgraph-minimal forcing graphs of maximum degree at most five. For every target built from a four-cycle by $k$ successive leaf additions we transfer the palette and minimality results at maximum degree at most $k+9$. A separate two-terminal construction requires six colours at maximum degree four. Subcubic graphs always admit avoidance from five labels. Whether maximum degree four permits unbounded finite minima remains open here.

## 1. Statements and quantifiers

Graphs are finite and simple unless otherwise specified. Copies are ordinary subgraphs. The colours on edges at a vertex must all differ. A rainbow copy has pairwise distinct colours on **all** its edges. Let

* $p_H(G)$ be the smallest size of a palette admitting a proper edge-colouring of $G$ without a rainbow $H$, with value $\infty$ if impossible,
* $\mathcal K_H(G)$ be the set of numbers of colours actually used by such colourings.

All our hosts for threshold statements have edges. We abbreviate $C_4$ to “square” and use $p,\mathcal K$ for the square. With $q$ labels available, avoidance is possible precisely for $q\ge p_H(G)$. For a surjective colouring the criterion is $q\in\mathcal K_H(G)$. Universal forcing means $p_H(G)=\infty$. A forcing graph is minimal if no proper subgraph is forcing. In particular there are no isolated vertices in our minimal graphs.

[Gilboa and Hefetz, §5](https://arxiv.org/pdf/1507.07381#page=12) asked about tests up to $\chi'(G)+k$. An [earlier construction](https://github.com/QingCaiA/anti-ramsey-palettes/tree/fb0f174a97426913fd19260d4b13d502cf90ca82) disproved a uniform test even for a square at chromatic index six. [Lane and Morrison, Question 5.4](https://arxiv.org/pdf/2409.15444#page=18) ask which targets have only finitely many minimal forcing graphs. [Halfpap, Lidický and Masařík, Question 4.2](https://arxiv.org/pdf/2403.15602#page=20) ask about gaps in $\mathcal K_H(G)$. Our results on these questions are as follows.

**Theorem 1 (five colours at the interface).** For each simple graph $F$ on $n\ge1$ vertices there is a graph $W(F)$ of order at most $40n^2$ with

$$
\Delta(W(F))=\chi'(W(F))=5,\qquad
p(W(F))=\max\{5,\chi(F)\},
$$

$$
\mathcal K(W(F))=[\max\{5,\chi(F)\},\ n+20n^2]\cap\mathbb Z.
$$

For every $q\ge5$ the restriction to $n$ specified edges maps the avoiding colourings with $q$ available labels onto the proper vertex colourings of $F$ from those labels. Surjectivity on prescriptions here concerns the restriction map. The spectrum formula concerns a separate question about the number of labels used on the entire graph.

**Theorem 2 (large minimal graphs).** For every $N$ there is a minimal square-forcing graph of order greater than $N$ and maximum degree at most five.

**Theorem 3 (attachment transfer).** Let $H$ be obtained from a square by $k$ leaf additions, each at any current vertex. For any $F$ in Theorem 1, a single lifted graph works for every such $H$ of the given size. Its maximum degree and chromatic index are $k+9$ and its minimum avoiding palette is $\max\{k+9,\chi(F)\}$. For each such $H$, minimal $H$-forcing graphs of maximum degree at most $k+9$ have unbounded order. Section 6 gives a general transfer on a base graph, including a formula for exact spectra.

**Theorem 4 (lower degrees).** Subcubic graphs admit square avoidance with five available colours. At maximum degree and chromatic index four there is a 15-vertex graph with $p=6$. Section 7 proves a pair-assignment equivalence containing the example.

For $F=K_r$, $r\ge5$, Theorem 1 realizes $p=r$ at fixed chromatic index five. Choosing $r=6+k$ makes every proper colouring with at most $5+k$ colours force a square although avoidance remains possible. By contrast [Gilboa and Hefetz, Proposition 1.5](https://arxiv.org/pdf/1507.07381#page=8) determined that four is the least maximum degree for **universal** forcing. For both unbounded finite minima and unbounded orders of minimal forcing graphs, the least maximum degree is now confined to $\{4,5\}$, with no assertion that the two minima agree.

## 2. A matching forced to be monochromatic

Use the following cell on vertices $0,\ldots,9$. Two adjacent digits denote one unordered edge. The order in this list will matter in the colouring table.

~~~text
01 03 02 12 13 14 15 23 24 26 45 47 56 67 08 38 09 89
~~~

![Ten vertices with five highlighted matching edges. The long arc is 26.](cell.svg)

**Lemma 5.** In any proper colouring of the cell avoiding a rainbow square,

$$
c_{67}=c_{45}=c_{12}=c_{03}=c_{89},\quad
c_{15}=c_{26}=c_{47},\quad c_{24}=c_{56}.
$$

Outside the first common colour there are at most five colours in the cell.

**Proof.** Suppose two vertices have three specified common neighbours. Each of the two rows of incident edges uses three distinct colours. Each bottom entry must occur in the top row. Otherwise, in the two rectangles containing its column the top entry in that column would have to equal both other bottom entries. Consequently the rows are permutations of each other. Columnwise inequality makes this permutation a three-cycle, so no two columns form a transposition. This elementary fact and the following copy rule are inherited from the earlier work.

If the poles $x,y$ are adjacent, $u$ is one of the three columns and $v$ is outside these five vertices with edges $xv,uv$, then $c_{yu}$ occurs among the three entries at $x$. Therefore $c_{yu}\ne c_{xv}$ and the square $xyuvx$ forces $c_{xy}=c_{uv}$.

Use poles $1,2$ with columns $0,3,4$ and $v=5$ to get $12=45$, where equalities of edges denote equal colours. If $12\ne03$, the squares $1203$ and $1230$ give $13=20$ and $10=23$. This would transpose columns $0,3$. Thus $12=03$. Poles $0,3$ with columns $1,2,8$ and $v=9$ give $03=89$.

The second output uses a different step. The square $1265$ cannot have $12=65$ since $12=45$. Hence $26=15$. In $2456$ we cannot have $45=62$ since $45=12$. Thus $24=56$. Now $47\ne56$ by properness at 4. The square $4567$ gives $45=67$. Finally $2476$ gives $47=26$ since $24\ne76=45$.

The rows at $1,2$ have palette $\{c_{10},c_{13},c_{14}\}$ on columns $0,3,4$. Their first two columns already use the whole triple, by the absence of a transposition. The same four entries occur in the two rows at $0,3$ on columns $1,2$. Those rows therefore have the same triple on $1,2,8$. All colours other than the first common colour are covered by that triple together with $c_{15}$ and $c_{09}$. $\square$

The cell uses overlapping tight rectangles to create a monochromatic perfect matching. In particular edge $67$ has endpoints of degrees $3,2$ and edge $45$ has endpoints of degrees $4,3$. The reversed identification $4\mapsto7,\ 5\mapsto6$ has degree five at both ends after counting the common edge once. Edge $89$ has a degree-two endpoint available for a separate identification.

## 3. The board and all its squares

For each $i\in\{0,\ldots,n-1\}$ build a chain of $4n$ cells indexed by $k=0,\ldots,4n-1$. Identify $4,5$ of cell $k$ with $7,6$ of cell $k+1$, respectively. This gives a shared edge. For each $ij\in E(F)$ identify the two vertices labelled $9$ at positions $(i,4j+2)$ and $(j,4i+2)$. There are no other identifications. Each cell embeds injectively. The order bound follows by counting all ten vertices before gluing. The vertex labelled 1 in any cell has five neighbours. No identification produces degree above five, since the two outlet vertices have degree two each and the shared edges have the degrees computed above.

Lemma 5 propagates the colour of $45$ along a whole chain and onto $89$ of each cell. Read the chain colour on $45$ of cell zero. At each identified vertex the two edges $89$ meet and have distinct other endpoints. Thus the chain colours give a proper vertex colouring of $F$.

**Lemma 6 (locality).** Every square lies in one cell. The assertion still holds if cells are omitted, and when the outlet identifications are given by any partial pairing of distinct cells, including cells on the same chain.

**Proof.** At an outlet, both neighbours in the square are labelled $0$ or $8$. Each has all its neighbours inside its own cell. In particular, its neighbours other than the outlet are private vertices of that cell. Thus if the two edges at the outlet came from different cells, there could be no fourth vertex. If they come from one cell, the square is local.

Away from outlets, give $6,7$ of cell $k$ level $k$, and all its other vertices level $k+1$. Levels agree on overlaps. Choose a highest vertex $x$ of a square. Edges from $x$ to its own or a lower level belong to the cell ending at that level, except possibly for the shared edge contributed by the next cell. That single edge alone cannot supply both neighbours. Thus the cell exists, contains both edges and includes the shared edge when present. Its input vertices $6,7$ have no common neighbour within it. At least one of the two neighbours of $x$ on the square is therefore also at the top level. From that neighbour the next edge is local by the same level argument. The remaining edge has both endpoints in the cell. If both are at the lower level they form its input pair, already adjacent. Otherwise the same top-level argument applies. $\square$

## 4. Extending every prescription

Use five local labels $0,1,2,3,4$. In the edge order of Section 2 the following are the four rows. In the right columns a string represents a set of colours present at the indicated vertex.

| Row | Edge colours | 4 | 5 | 7 | 6 | $09$ |
| --- | --- | --- | --- | --- | --- | --- |
| A | 102023431404103140 | 0134 | 014 | 04 | 014 | 4 |
| B | 104034213202303420 | 0234 | 023 | 02 | 023 | 2 |
| C | 203043124101404310 | 0134 | 014 | 01 | 014 | 1 |
| D | 304041213202301320 | 0123 | 023 | 02 | 023 | 2 |

All four rows are proper by inspection of the stars. For a short independent check of avoidance, the complete list of squares, in cyclic vertex order, is

~~~text
0123 0132 0138 0142 0213 0238 0389 1245 1265 1324 2456 2476 4567
~~~

This list can be generated by taking pairs of common neighbours of every pair of vertices. On the first six squares rows A and D repeat, respectively, $12=30,13=20,01=38,01=42,02=13,23=80$. Rows B and C repeat $01=23,01=32,13=80,14=20,21=30,02=38$. On $1324$ rows A and D repeat $32=41$, while B and C repeat $13=24$. The other six squares have a repeated pair from Lemma 5 in every row. All displayed repetitions survive giving $09$ a separate label and separating the nonmatching colours of different cells.

Use one of the two words **ABCD** and **ADAD** for each group of four cells. The allowed transitions, including the boundary between words, are $A\to B,D$, $B\to C$, $C\to D$, $D\to A$. In each case the left cell's colours at 4 and the right cell's colours at 7 meet only in 0, and the same holds at 5 and 6. The shared edge always carries 0. At phase 2 (starting at phase 0), $89$ carries 0 and the auxiliary edge $09$ carries 1 or 4 according to the word. Thus the choice at the next outlet is independent.

For any prescribed proper vertex colouring $t_i$ in $\mathbb Z/q\mathbb Z$, $q\ge5$, replace the local labels $0,1,2,3,4$ on chain $i$ by $t_i$ plus the respective offsets $0,1,4,3,2$. This is injective. At a paired outlet with distinct signals $a,b$, use the same offset $s\in\{1,2\}$ on the two auxiliary edges. They differ automatically. If neither $a+1=b$ nor $b+1=a$ holds, take $s=1$. Otherwise use $s=2$. A collision would require either $1=2$ or $1+2=0$ modulo $q$, both impossible. At unpaired positions either word works. Lemma 6 gives avoidance throughout.

For an ordinary five-edge-colouring use local labels unchanged. At each pair choose ABCD on one side, ADAD on the other. In the phase-2 cell of the first side change $89$ from 0 to 2. At vertex 8 in row C the other colours are 4 and 3. The four colours at the identification are now $1,2,4,0$. This finishes the proof of the chromatic index and minimum-palette parts of Theorem 1.

The earlier six-colour construction chose between three alternatives against two possible exclusions at an outlet. Here one coordinates the two endpoints before choosing either auxiliary colour. Two independent two-element lists could leave both auxiliary edges with the same single admissible colour. The shared modular displacement removes this obstruction while leaving the word boundaries fixed.

## 5. Counting used colours and forcing a long obstruction

**Lemma 7 (interpolation).** Let $c$ be a proper colouring of a finite host with at most $q$ used colours. Let $d$ be a proper square-avoiding colouring with at least $q$ used colours. Suppose $d$ refines $c$, meaning that equality of $d$-colours implies equality of $c$-colours on edges. There is a proper square-avoiding colouring using exactly $q$ colours.

**Proof.** Choose one $d$-class in every used $c$-class and enlarge the selection to $q$ different $d$-classes. Keep the selected classes distinct. Assign every unselected class the label chosen first in its own $c$-class. The resulting partition still refines $c$, so is proper. It coarsens $d$, so repeated colours on squares are preserved. $\square$

By Lemma 5 every cell contributes at most five colours besides its chain colour. The $4n^2$ cells therefore use at most $n+20n^2$ colours. In the construction of Section 4 refine the colouring by appending one of the following tags to the old colour.

1. For $03,12,45,67,89$, use the chain index.
2. For $09$, use its cell index together with a special flag.
3. On all other edges use its cell index with a different flag.

Use disjoint tag types. Both copies of a shared edge have the same tag. The square check of Section 4 and locality show that the refinement still avoids rainbow squares. In a cell the four edges $10,13,14,15$ have distinct colours at vertex 1. They give four private classes and $09$ gives a fifth. Each chain also has a separate class. This attains the upper endpoint. Starting with any proper vertex colouring from $q$ labels and applying Lemma 7 gives every intervening size, which proves Theorem 1. The interpolation requires compatible colourings. Two unrelated witnesses of different sizes do not supply the refinement hypothesis.

**Proof of Theorem 2.** On one chain of $4(m+1)$ cells, $m\ge1$, identify the two outlets at positions $2$ and $4m+2$. The signal must equal itself on two distinct incident edges, so the resulting graph $J_m$ is forcing. The ordinary five-colouring remains available.

For $1\le r\le m$, omit cell $4r$ while retaining the remaining cells, including any shared edges that they contribute. Colour the groups of four before group $r$ with signal 0 and the groups starting at $r$ with signal 1. The missing cell separates the two signals. The two paired positions have distinct signals, so the extension works, including the locality check. Thus every forcing subgraph of $J_m$ needs a vertex from each of $m$ disjoint sets. For set $r$ one may take the non-outlet vertices of cell $4r$, whose levels belong to $\{4r,4r+1\}$. Every edge of this cell has a non-outlet endpoint. Missing the set lets the subgraph inherit the avoiding colouring just described.

Choose a forcing subgraph with the fewest edges, and keep only vertices incident to an edge. Any proper subgraph loses an edge, hence admits avoidance. Taking $m=N+1$ proves the theorem. The lower bound on **every** forcing subgraph is what makes this minimization effective. $\square$

## 6. Attaching trees while preserving forcing subgraphs and exact spectra

Here is the transfer behind Theorem 3. The starting point for the argument is a properly coloured host, with no assumptions about the frequencies of the colours. The operation is independent of the order of the leaf additions in the target.

**Theorem 8.** Let $G$ be a finite simple graph on $S$, allowing isolated vertices. For a nonnegative integer $k$, set $b=k+4$ and attach to each vertex a complete rooted $b$-ary tree of depth $k+1$, identifying the root with that vertex. Denote this graph by $T_k(G)$. Let $H$ be any target made by starting at $C_4$ and adjoining $k$ new vertices one by one, each joined by a single edge to a vertex already present. The formal statement generates these graphs recursively, with the four initial vertices numbered and each successive vertex given a new name.

* In **every** proper colouring of $T_k(G)$, there is a rainbow $H$ if and only if the original edges contain a rainbow square.
* In every $H$-forcing subgraph of $T_k(G)$ the retained edges of $G$ form a square-forcing graph.
* If $\Delta(G)=\chi'(G)=d\ge1$, let $D=d+b$ and $M=|S|\sum_{j=1}^{k+1}b^j$. Then

$$
\Delta(T_k(G))=\chi'(T_k(G))=D,\qquad
p_H(T_k(G))=\max\{D,p(G)\},
$$

$$
\mathcal K_H(T_k(G))=[D,\infty)\cap
\bigcup_{a\in\mathcal K(G)} [a,a+M]\cap\mathbb Z.
$$

**Proof.** No square can use a non-root vertex. A deepest such vertex on a square would need two distinct parents. Every copy of $H$ contains the initial square, proving one direction.

For the converse start with a rainbow square in $G$. At every stage maintain an embedding in which each occupied non-root vertex has its parent edge in the embedded target. After $j<k$ additions the current copy uses $4+j<b$ colours and its maximum depth is at most $j$. At the designated parent at least one child edge has a completely new colour, by properness. Its child is unoccupied. Indeed, if occupied, the invariant would put the very same parent edge in the current copy. Attaching the child preserves the invariant. This reasoning works with any palette, uniformly over all attachment orders.

Now consider an arbitrary subgraph $Q$ of $T_k(G)$, keeping only retained original edges to form $G_Q$. Suppose $G_Q$ admits square avoidance. Give every remaining tree edge its own new colour. The resulting colouring of $Q$ is proper and still avoids rainbow squares, so also avoids $H$. This proves the second assertion by contraposition. It does not require extending a partial colouring on the missing edges of $G$. Nor does the forward growth step assert that a deficient tree in a subgraph still supports the full extension.

The largest degree is $D$, attained at a maximum-degree root. A non-root has degree at most $b+1\le D$. With any $q\ge D$ available colours, every proper root colouring using these labels extends, since each root has at least $b$ unused labels, and at each later vertex only the incoming label has to be excluded. The given $d$-edge-colouring thus extends with $D$ labels. The first assertion proves the minimum-palette formula in both directions. It is important to retain square avoidance on the roots. Iterating the assertion that an old target was absent could fail when new edges supply some of its leaves.

Count the new edges by recording their child vertices. There are $|S|b^j$ at depth $j$ for $1\le j\le k+1$. If the lifted colouring uses exactly $q$ colours, its restriction uses some $a\in\mathcal K(G)$ by the first assertion, and $a\le q\le a+M$. Conversely, fix such an $a$ and an integer $q$ in this range with $q\ge D$. Extend a proper avoiding $a$-colouring as above. Give every new edge a distinct additional tag, keeping the root colours together. This proper refinement still avoids rainbow squares and has exactly $a+M$ classes. Lemma 7 realizes $q$ by a square-avoiding colouring, which also avoids $H$. $\square$

**Consequences.** If the base spectrum is an integer interval $[l,u]$, the lifted spectrum is the integer interval $[\max\{D,l\},u+M]$. For a feasible $q$ one can take $a=\min\{q,u\}$. In particular the lift of $W(K_n)$ for $n\ge5$ has endpoints $\max\{k+9,n\}$ and $n+20n^2+M$.

Even without a base interval assumption, there is no gap between any two feasible lifted sizes when

$$
d\le 2\sum_{j=1}^{k+1} b^j.
$$

Indeed, any used base size $a$ satisfies $2a\le |S|d$, by counting the two orientations of one edge per colour. Hence $a\le M$ and the nonempty intervals before truncation all meet at $M$. This does not assume the existence of a base gap for the square.

Apply Theorem 8 to $W(F)$ to prove the first part of Theorem 3. Apply it to $J_m$ for the second part. The full lift is forcing, and every forcing subgraph retains more than $m-1$ vertices among the roots by Section 5. Minimizing the edges as before preserves that lower bound and the bound on maximum degree. This proves Theorem 3. The extra levels and branching factor were chosen for a uniform argument. No optimality is asserted for $k+9$.

## 7. Two colours at a terminal

Take any loopless base multigraph with at least one edge. For each edge $LR$ replace it by a separate $K_{3,3}$ with the edge $LR$ missing. Concretely the edges of a patch are $La,Lb,Ru,Rv,au,av,bu,bv$ with four new vertices $a,b,u,v$. Denote the resulting simple graph by $N$.

**Theorem 9.** A proper square-avoiding colouring of $N$ from $q$ labels exists exactly when $q\ge3$ and every base edge can be assigned a two-element subset of the labels so that incident base edges have disjoint subsets. This statement also works for infinite vertex and edge sets with a finite palette.

**Proof.** In a patch, either $au=bv$ or $av=bu$ by the central square. In the first case the square $Laub$ gives $La=bu$, since $au=bv$ excludes $au=Lb$. The square $Rubv$ gives $Rv=bu$, since $Ru=bv$ would give $Ru=au$. In the second case interchange $u,v$ to get $La=bv=Ru$. Exchanging $a,b$ now shows that the two ends see the same pair. A degree-three vertex requires three labels. Properness at the terminals gives the disjointness condition.

Conversely, for an assigned pair $x,y$ select any third label $z$. Give $La,Ru$ colour $x$ and $Lb,Rv$ colour $y$. Use the following table for the internal edges, with rows $a,b$ and columns $u,v$.

$$
\begin{pmatrix}y&z\\ z&x\end{pmatrix}.
$$

It is proper, and the patch has only three colours. A square changing patches at an original vertex would have two neighbours from different patches there. Their only possible common neighbour would be that same original vertex, since every new vertex sees exactly one original vertex. Hence all squares are local. $\square$

On the triangle the three pairs must be disjoint, and six labels suffice. The three old vertices have degree four. Orient the base triangle cyclically. For an ordinary colouring use colours $0,1$ at every tail and $2,3$ at every head, in the same orders as above, with internal matrix

$$
\begin{pmatrix}1&2\\ 3&0\end{pmatrix}.
$$

Thus this 15-vertex graph has $\Delta=\chi'=4$ and $p=6$. The nine-vertex example of Gilboa and Hefetz already exhibits a gap at degree four. In their notation with hub 8, their graph admits the following five-colour avoidance certificate, included for comparison.

~~~text
edge    01 12 23 34 45 56 67 07 08 28 48 68 04 26
colour   1  0  2  0  1  2  0  2  0  1  2  3  3  4
~~~

The pair construction uses two incidences at every terminal. It does not provide the many independently usable outputs of a single chain in Theorem 1. In particular, this four-degree example supplies no unboundedness conclusion.

## 8. The subcubic obstruction

Every finite simple graph of maximum degree at most three admits a proper edge-colouring from a palette of five colours in which no four-cycle is rainbow. We give a proof independent of the perfect matching theorem. Five is sufficient for the threshold argument. We make no optimality assertion for the palette bound.

Call a four-cycle a square. We induct on the number of edges. Delete an edge lying on no square if possible. At most four colours are forbidden at its ends when it is restored. Henceforth every edge lies on a square. Any nonempty union of components admitting a proper three-edge-colouring can be removed and coloured separately. Three colours suffice to prevent a rainbow square.

Here is a useful test for such components. Let P and B be disjoint vertex sets, let every neighbour of P lie in B, and let every vertex of B have at least two neighbours in P. Put L = P ∪ N(B). For t in L outside P, pick a neighbour a in B. On a square t a p b t, the vertex p must belong to P, since a has at most one neighbour outside P. Thus b too lies in B. In particular t is outside B, for otherwise t would have at least four neighbours. If t has a third neighbour d, a square using td must use ta or tb as its other edge at t. The next vertex after a or b on the way to d belongs to P, so d lies in B. Consequently L and B are disjoint, and their union is closed, with edges running between these sides.

* If two vertices share three neighbours, take the two poles as P and the three neighbours as B. Give the poles row labels 0 and 1, and every additional vertex of L row label 2. Give B distinct column labels 0,1,2. Row plus column modulo three is proper. Each column sees at most one additional row.
* Suppose u has three neighbours x₁, x₂, x₃, and for each i the two other neighbours share a further neighbour aᵢ distinct from u. Any equality among the aᵢ gives the preceding case, so suppose they are distinct. If two neighbours of u are adjacent, say x₁ and x₂, the other two neighbours of x₁ besides u are a₂ and a₃. The equality x₂ = a₃ would give a loop. Thus x₂ = a₂ and likewise x₁ = a₁. Both see x₃, giving a closed K₄ with a proper three-edge-colouring by its three perfect matchings. Otherwise the sets P = {x₁,x₂,x₃} and B = {u,a₁,a₂,a₃} are disjoint and satisfy the test above. Give xᵢ and aᵢ label i, and all other vertices of L ∪ B label 0. Adjacent vertices have different labels, and every vertex sees distinct labels among its neighbours. Indeed u and the xᵢ have their full star prescribed, each aᵢ has two prescribed neighbours and at most one extra, and any extra vertex on the left can only see the aᵢ. Use the one-factorization of K₄ on these labels.

It remains to treat the case where neither configuration occurs. Call an edge multiple if it belongs to more than one square. Distinct squares through the same edge use different exits at both ends, since a shared exit would give a pair with three common neighbours. No two consecutive edges xy,yz on a square xyzwx are multiple. Otherwise the second squares at xy and yz must both use the same third edge at y. Its three neighbours then satisfy the second configuration above.

Mark every multiple edge and every edge opposite a multiple edge on a square. If a marked edge lies on a specified square, either that edge or its opposite on this very square is multiple. Thus marks occur in opposite pairs and a square cannot have adjacent marks. In fact the marked edges form a matching. If xy and xz are marked with y distinct from z, choose a square through each. Neither could use the other marked edge, so both must pass through the same third edge at x. This edge would be multiple and adjacent on a square to a mark, a contradiction.

The unmarked subgraph has maximum degree at most two. Otherwise three unmarked edges incident to one vertex would be covered by squares, each using two of them, forcing some edge to be multiple. Greedily colour the unmarked edges with three colours and the marked matching with a fourth. Every square either has two opposite matching edges or uses at most three colours. This finishes the induction.

The earlier result of [Gilboa and Hefetz, Proposition 1.5](https://arxiv.org/pdf/1507.07381#page=9) already excludes a subcubic graph forcing a rainbow square in all proper colourings. Their proof colours its bridgeless cubic case with four colours using Petersen's theorem. During deletion and restoration of low-degree vertices, Claim 4.2 calls for new colours, without stating a fixed palette bound for all subcubic inputs. The argument above directly supplies the uniform bound needed here. We do not claim priority or sharpness for that auxiliary estimate.

## 9. Limits of the construction

The two-terminal theorem and the chain solve different interface problems. A copy of the two-terminal patch costs two incidences at a base vertex. At degree four a single base vertex has room for just two such patches. The matching cell permits those comparisons along a chain, but already has a five-edge star at 1 before gluing. Neither observation rules out other cells of maximum degree four.

The universal tree construction only uses targets generated from the four-cycle by adding leaves. The proof requires both a surviving square in every target and a growth order with one parent edge for every new vertex. An extra edge joining two previously embedded vertices has no corresponding choice of an unused child. A large lifted graph with a rainbow copy under every colouring would alone give no order bound on minimal witnesses. The projection in Theorem 8 is essential to that part.

See the [literature report](PRIORITY.md) for other uses of chains, constrained Ramsey formulations and distinctions from global colour quotas. The [formal concordance](CLAIMS.md) records where each claim is checked and which statements are attributed to earlier sources.
