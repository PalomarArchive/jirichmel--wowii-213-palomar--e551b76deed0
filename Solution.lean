/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Jiří Chmel

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: WOWII Conjecture 213 (a Hamiltonian path)

Conjecture 213 of E. DeLaViña's *Written on the Wall II* (conjectures of Graffiti.pc) says
that a simple connected graph $G$ on $n > 1$ vertices has a Hamiltonian path if
$2 + \mathrm{lm}(\overline{G}) \le \gamma_2(\overline{G})$, where $\mathrm{lm}(\overline{G})$ is
the lower median of the degree sequence of the complement $\overline{G}$ and
$\gamma_2(\overline{G})$ is its 2-domination number. `Challenge.lean` states it as
`conjecture213`, with the lower median read as the middle term $d_{\lceil n/2 \rceil}$, and
`conjecture213.variants.literal`, with definition 68 of the catalogue read literally ($d_{(n+1)/2+1}$
for odd $n$); this file proves both.

The file has four parts.
1. The definitions of `Challenge.lean`, copied verbatim.
2. Namespace `Palomar213`: a copy of the authors' Lean proof of the conjecture, the files
   `Defs`, `Selection`, `Structure`, `CaseJ`, `Theorem1`, `Closure`, `Monotone` and `Main` of
   `LeanWowii/W213/`, each from its `namespace W213` line to its end, with every name moved under
   the prefix `Palomar213`. Those files do not use Lean's module system, so a module cannot import
   them. The text of those parts is unchanged: it compiles as it stands under Lean v4.35.0 and
   the module system. Their statement, `W213.Conjecture213Statement`, reads the lower median as
   $d_{\lceil n/2 \rceil}$, the middle term for odd $n$. The docstrings of the copied text
   paraphrase the catalogue in places, also inside quotation marks (for example the one of
   `W213.Conjecture213Statement`); the catalogue's own words are quoted in the docstrings of
   part 1 and of `Challenge.lean`.
3. Bridge lemmas, for every finite graph: the Challenge's `twoDominationNumber` is `W213.gamma2`;
   its Hamiltonian path is `W213.Traceable`; its `sortedDegrees` is `W213.sortedValues` of the
   degrees; its `lowerMedianDegree` (the middle term $d_{\lceil n/2 \rceil}$) equals
   `W213.lowerMedian`, by definition; its `lowerMedianDegreeLiteral` (definition 68 read
   literally: $d_{n/2}$ for even $n$ and $d_{(n+1)/2+1}$ for odd $n$) equals `W213.lowerMedian`
   for even $n$ and is at least `lowerMedianDegree` for every $n$, and the two differ on the path
   with three vertices. So the Challenge's statement `conjecture213`, over all graphs in a
   universe, is equivalent to `W213.Conjecture213Statement`.
4. The theorem `conjecture213`, from `W213.conjecture213` and the bridges, and the theorem
   `conjecture213.variants.literal`, from `conjecture213` and the inequality
   `lowerMedianDegree ≤ lowerMedianDegreeLiteral`.

No `sorry` and no `native_decide` is used.
-/

@[expose] public section

/-! ## 1. The definitions of the Challenge, copied verbatim -/

namespace WrittenOnTheWallII.GraphConjecture213

open SimpleGraph

-- `IsTwoDominating` and `twoDominationNumber` are copied verbatim from the open
-- Formal Conjectures pull request #7320 (WOWII Conjecture 396), at its head commit
-- adb67e65958b.

/-- Every vertex outside the set has at least two neighbors in the set. -/
def IsTwoDominating {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) : Prop :=
  ∀ v ∉ D, 2 ≤ (D.filter fun w => G.Adj v w).card

/-- The minimum order of a 2-dominating set. -/
noncomputable def twoDominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {n | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = n}

/-- The degrees of `G` in nondecreasing order, $d_1 \le d_2 \le \dots \le d_n$,
as a list indexed from `0`, so that $d_k$ is the entry at index `k - 1`. -/
def sortedDegrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v => G.degree v).sort (· ≤ ·)

/-- The term $d_k$ of the degree sequence of `G` in nondecreasing order, for
$1 \le k \le n$ (indexed from `1`). -/
def sortedDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (sortedDegrees G).getD (k - 1) 0

/-- The lower median of the degree sequence of `G`, the middle term $d_{\lceil n/2 \rceil}$.
Definition 68 of Written on the Wall II reads: "Let d_1 ≤ d_2 ≤ ... ≤ d_{n-1} ≤ d_n
be the degree sequence in nondecreasing order. If the graph has an odd number of
vertices, then median of the ordered degree sequence is the d_{(n+1)/2+1} degree;
otherwise it is the average of the degrees d_{n/2} and d_{n/2+1}. If the graph has
an odd number of vertices then the lower and upper median are precisely the median
degree of the graph; if the number of vertices is even, then the lower median is
the d_{n/2} degree and the upper median is the d_{(n+2)/2} degree." (The catalogue
writes the subscripts, bold face and italics in HTML; a subscript is written here
after `_`, in braces when it is longer than one character.)

For odd $n$ the text names $d_{(n+1)/2+1}$, which is not the middle of the sequence.
The middle term $d_{(n+1)/2}$, the median in the usual statistical sense, is used here,
as in E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, Graffiti.pc on the
2-domination number of a graph, Congr. Numer. 203 (2010) 15–32, which defines the upper
median for an odd number of vertices as the (statistical) median, the middle term (p. 14
of the version at https://www.uhd.edu/documents/academics/sciences/gpcon2-dominmay17.pdf);
by definition 68 the lower and upper medians coincide when $n$ is odd.
For even $n$ the two readings agree: this is $d_{n/2}$. In general it is
$d_{\lceil n/2 \rceil}$, the term with index `(n + 1) / 2` counted from `1`. The literal
reading is `lowerMedianDegreeLiteral`. -/
def lowerMedianDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sortedDegree G ((Fintype.card V + 1) / 2)

/-- The lower median of the degree sequence of `G`, read literally from definition 68.
Definition 68 of Written on the Wall II reads: "Let d_1 ≤ d_2 ≤ ... ≤ d_{n-1} ≤ d_n
be the degree sequence in nondecreasing order. If the graph has an odd number of
vertices, then median of the ordered degree sequence is the d_{(n+1)/2+1} degree;
otherwise it is the average of the degrees d_{n/2} and d_{n/2+1}. If the graph has
an odd number of vertices then the lower and upper median are precisely the median
degree of the graph; if the number of vertices is even, then the lower median is
the d_{n/2} degree and the upper median is the d_{(n+2)/2} degree." (The catalogue
writes the subscripts, bold face and italics in HTML; a subscript is written here
after `_`, in braces when it is longer than one character.)

This definition follows that text literally: it is $d_{n/2}$ for even $n$ and
$d_{(n+1)/2+1}$ for odd $n$. For odd $n$ that is not the middle term $d_{(n+1)/2}$,
which `lowerMedianDegree` uses. The literal term is never smaller than the middle
term, so with it the hypothesis of Conjecture 213 is stronger and the statement weaker;
the two readings differ on some connected graphs with $n = 7$. It is used only in
`conjecture213.variants.literal`. -/
def lowerMedianDegreeLiteral {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  if Fintype.card V % 2 = 1 then
    sortedDegree G ((Fintype.card V + 1) / 2 + 1)
  else
    sortedDegree G (Fintype.card V / 2)

end WrittenOnTheWallII.GraphConjecture213

/-! ## 2. The authors' proof, copied under the prefix `Palomar213` -/

namespace Palomar213

/-! From `LeanWowii/W213/Defs.lean`, lines 18-331. -/

namespace W213

set_option linter.unusedSectionVars false

open Finset

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 2-domination -/

section TwoDom

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- "gamma_2 = 2-domination number: the smallest D such that every vertex is in D or adjacent
to 2 vertices of D." A set `D` is 2-dominating if every vertex not in `D` has at least two
neighbours in `D`. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card

instance (D : Finset V) : Decidable (IsTwoDominating G D) := by
  unfold IsTwoDominating; infer_instance

theorem isTwoDominating_univ : IsTwoDominating G (Finset.univ : Finset V) := by
  intro v hv
  exact absurd (Finset.mem_univ v) hv

theorem exists_twoDominating_card : ∃ k, ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k :=
  ⟨_, _, isTwoDominating_univ G, rfl⟩

/-- The 2-domination number: "the smallest D such that every vertex is in D or adjacent to
2 vertices of D", i.e. the least cardinality of a 2-dominating set. -/
noncomputable def gamma2 : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_twoDominating_card G)

/-- `gamma2` is attained by some 2-dominating set. -/
theorem gamma2_spec : ∃ D : Finset V, IsTwoDominating G D ∧ D.card = gamma2 G :=
  @Nat.find_spec _ (Classical.decPred _) (exists_twoDominating_card G)

/-- `gamma2` is at most the size of every 2-dominating set. -/
theorem gamma2_le {D : Finset V} (hD : IsTwoDominating G D) : gamma2 G ≤ D.card :=
  @Nat.find_min' _ (Classical.decPred _) (exists_twoDominating_card G) _ ⟨D, hD, rfl⟩

/-- Characterisation: `gamma2 G ≤ k` iff some 2-dominating set has at most `k` vertices. -/
theorem gamma2_le_iff (k : ℕ) :
    gamma2 G ≤ k ↔ ∃ D : Finset V, IsTwoDominating G D ∧ D.card ≤ k := by
  constructor
  · intro h
    obtain ⟨D, hD, hc⟩ := gamma2_spec G
    exact ⟨D, hD, hc ▸ h⟩
  · rintro ⟨D, hD, hc⟩
    exact (gamma2_le G hD).trans hc

/-- Characterisation: `k ≤ gamma2 G` iff every 2-dominating set has at least `k` vertices. -/
theorem le_gamma2_iff (k : ℕ) :
    k ≤ gamma2 G ↔ ∀ D : Finset V, IsTwoDominating G D → k ≤ D.card := by
  constructor
  · intro h D hD
    exact h.trans (gamma2_le G hD)
  · intro h
    obtain ⟨D, hD, hc⟩ := gamma2_spec G
    exact hc ▸ h D hD

theorem gamma2_le_card : gamma2 G ≤ Fintype.card V := by
  simpa using gamma2_le G (isTwoDominating_univ G)

end TwoDom

/-! ## Sorted lists of naturals: counting lemmas -/

section SortedList

theorem sorted_le_getElem {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) : L[i] ≤ L[j] := by
  rcases Nat.eq_or_lt_of_le hij with h | h
  · subst h; exact le_rfl
  · exact List.pairwise_iff_getElem.mp hs i j hi hj h

/-- In a nondecreasing list, the entry at index `k` is `≤ t` iff at least `k+1` entries are
`≤ t`. -/
theorem sorted_getElem_le_iff {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k < L.length) (t : ℕ) :
    L[k] ≤ t ↔ k + 1 ≤ L.countP (fun x => decide (x ≤ t)) := by
  constructor
  · intro h
    have hall : ∀ x ∈ L.take (k + 1), decide (x ≤ t) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      have hj' : j ≤ k := by omega
      simpa using (sorted_le_getElem hs _ hk hj').trans h
    have h1 := (List.countP_eq_length).mpr hall
    have h2 := (List.take_sublist (k + 1) L).countP_le (p := fun x => decide (x ≤ t))
    rw [h1, List.length_take] at h2
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hnone : ∀ x ∈ L.drop k, ¬ decide (x ≤ t) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      have := sorted_le_getElem hs hk (show k + j < L.length by omega) (Nat.le_add_right k j)
      simp only [decide_eq_true_eq, not_le]
      omega
    have h0 := (List.countP_eq_zero).mpr hnone
    have hsplit := List.countP_append (p := fun x => decide (x ≤ t)) (l₁ := L.take k) (l₂ := L.drop k)
    rw [List.take_append_drop, h0] at hsplit
    have h3 := List.countP_le_length (p := fun x => decide (x ≤ t)) (l := L.take k)
    rw [List.length_take] at h3
    omega

/-- In a nondecreasing list of length `N`, `t ≤` the entry at index `k` iff at least `N - k`
entries are `≥ t`. -/
theorem le_sorted_getElem_iff {L : List ℕ} (hs : L.Pairwise (· ≤ ·)) {k : ℕ}
    (hk : k < L.length) (t : ℕ) :
    t ≤ L[k] ↔ L.length - k ≤ L.countP (fun x => decide (t ≤ x)) := by
  constructor
  · intro h
    have hall : ∀ x ∈ L.drop k, decide (t ≤ x) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hx
      simpa using h.trans
        (sorted_le_getElem hs hk (show k + j < L.length by omega) (Nat.le_add_right k j))
    have h1 := (List.countP_eq_length).mpr hall
    have h2 := (List.drop_sublist k L).countP_le (p := fun x => decide (t ≤ x))
    rw [h1, List.length_drop] at h2
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hnone : ∀ x ∈ L.take (k + 1), ¬ decide (t ≤ x) = true := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hx
      have := sorted_le_getElem hs (by omega) hk (show j ≤ k by omega)
      simp only [decide_eq_true_eq, not_le]
      omega
    have h0 := (List.countP_eq_zero).mpr hnone
    have hsplit := List.countP_append (p := fun x => decide (t ≤ x)) (l₁ := L.take (k + 1))
      (l₂ := L.drop (k + 1))
    rw [List.take_append_drop, h0] at hsplit
    have h3 := List.countP_le_length (p := fun x => decide (t ≤ x)) (l := L.drop (k + 1))
    rw [List.length_drop] at h3
    omega

end SortedList

/-! ## Lower median -/

section Median

/-- The values `f v` sorted in nondecreasing order: `d_1 ≤ d_2 ≤ ... ≤ d_n`. -/
def sortedValues (f : V → ℕ) : List ℕ :=
  (Finset.univ.val.map f).sort (· ≤ ·)

theorem sortedValues_pairwise (f : V → ℕ) : (sortedValues f).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _

theorem length_sortedValues (f : V → ℕ) : (sortedValues f).length = Fintype.card V := by
  simp [sortedValues, Multiset.length_sort, Finset.card_univ]

theorem countP_sortedValues (f : V → ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (sortedValues f).countP (fun x => decide (p x)) =
      (Finset.univ.filter (fun v => p (f v))).card := by
  have h1 : Multiset.countP p (Finset.univ.val.map f) =
      (sortedValues f).countP (fun x => decide (p x)) := by
    rw [sortedValues]
    conv_lhs => rw [← Multiset.sort_eq (Finset.univ.val.map f) (· ≤ ·)]
    rw [Multiset.coe_countP]
  rw [← h1, Multiset.countP_map]
  rfl

/-- The lower median of a family of values `f : V → ℕ`: with the values in nondecreasing
order `d_1 ≤ ... ≤ d_n`, it is `d_{⌈n/2⌉}` (1-based), i.e. index `⌈n/2⌉ - 1 = (n+1)/2 - 1`
(0-based). For `n = 0` it is `0` (a junk value; never used). -/
def lowerMedianOf (f : V → ℕ) : ℕ :=
  (sortedValues f).getD ((Fintype.card V + 1) / 2 - 1) 0

/-- "The lower median of the degree sequence" of `G`: with the degrees in nondecreasing order
`d_1 ≤ ... ≤ d_n`, the lower median is `d_{⌈n/2⌉}` (`d_{n/2}` for even `n`, the median for
odd `n`). -/
def lowerMedian (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  lowerMedianOf (fun v => G.degree v)

theorem lowerMedianOf_eq_getElem (f : V → ℕ) (hn : 0 < Fintype.card V) :
    ∃ h : (Fintype.card V + 1) / 2 - 1 < (sortedValues f).length,
      lowerMedianOf f = (sortedValues f)[(Fintype.card V + 1) / 2 - 1] := by
  have h : (Fintype.card V + 1) / 2 - 1 < (sortedValues f).length := by
    rw [length_sortedValues]; omega
  exact ⟨h, by simp [lowerMedianOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]⟩

/-- Fact A (i), both directions: `lowerMedianOf f ≤ t` iff at least `⌈n/2⌉` vertices have
value `≤ t`. Holds also for `n = 0`. -/
theorem lowerMedianOf_le_iff (f : V → ℕ) (t : ℕ) :
    lowerMedianOf f ≤ t ↔
      (Fintype.card V + 1) / 2 ≤ (Finset.univ.filter (fun v => f v ≤ t)).card := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · have : lowerMedianOf f = 0 := by
      have hl : (sortedValues f) = [] := by
        rw [← List.length_eq_zero_iff, length_sortedValues, hn]
      simp [lowerMedianOf, hl]
    rw [this, hn]; simp
  · obtain ⟨hk, heq⟩ := lowerMedianOf_eq_getElem f hn
    rw [heq, sorted_getElem_le_iff (sortedValues_pairwise f) hk t,
      countP_sortedValues f (fun x => x ≤ t)]
    constructor <;> intro h <;> omega

/-- Fact A (ii), both directions: `t ≤ lowerMedianOf f` iff at least `⌊n/2⌋ + 1` vertices have
value `≥ t` (for `n ≥ 1`). -/
theorem le_lowerMedianOf_iff (f : V → ℕ) (hn : 0 < Fintype.card V) (t : ℕ) :
    t ≤ lowerMedianOf f ↔
      Fintype.card V / 2 + 1 ≤ (Finset.univ.filter (fun v => t ≤ f v)).card := by
  obtain ⟨hk, heq⟩ := lowerMedianOf_eq_getElem f hn
  rw [heq, le_sorted_getElem_iff (sortedValues_pairwise f) hk t,
    countP_sortedValues f (fun x => t ≤ x), length_sortedValues]
  have : Fintype.card V - ((Fintype.card V + 1) / 2 - 1) = Fintype.card V / 2 + 1 := by omega
  rw [this]

/-- Fact A (i), the direction used in the proof. -/
theorem card_le_of_lowerMedianOf_le (f : V → ℕ) {t : ℕ} (h : lowerMedianOf f ≤ t) :
    (Fintype.card V + 1) / 2 ≤ (Finset.univ.filter (fun v => f v ≤ t)).card :=
  (lowerMedianOf_le_iff f t).mp h

/-- Fact A (ii), the direction used in the proof. -/
theorem card_ge_of_le_lowerMedianOf (f : V → ℕ) (hn : 0 < Fintype.card V) {t : ℕ}
    (h : t ≤ lowerMedianOf f) :
    Fintype.card V / 2 + 1 ≤ (Finset.univ.filter (fun v => t ≤ f v)).card :=
  (le_lowerMedianOf_iff f hn t).mp h

/-- The lower median is itself the value of some vertex (for `n ≥ 1`). -/
theorem exists_eq_lowerMedianOf (f : V → ℕ) (hn : 0 < Fintype.card V) :
    ∃ v, f v = lowerMedianOf f := by
  obtain ⟨hk, heq⟩ := lowerMedianOf_eq_getElem f hn
  have hmem : lowerMedianOf f ∈ sortedValues f := by
    rw [heq]; exact List.getElem_mem hk
  have : lowerMedianOf f ∈ (Finset.univ.val.map f) := by
    rw [← Multiset.sort_eq (Finset.univ.val.map f) (· ≤ ·)]
    exact Multiset.mem_coe.mpr hmem
  obtain ⟨v, -, hv⟩ := Multiset.mem_map.mp this
  exact ⟨v, hv⟩

/-- Monotonicity (used in Lemma M): if `f ≤ g` pointwise then the lower median of `f` is at most
that of `g`. -/
theorem lowerMedianOf_mono {f g : V → ℕ} (hfg : ∀ v, f v ≤ g v) :
    lowerMedianOf f ≤ lowerMedianOf g := by
  rw [lowerMedianOf_le_iff]
  have h := (lowerMedianOf_le_iff g (lowerMedianOf g)).mp le_rfl
  refine h.trans (Finset.card_le_card ?_)
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact (hfg v).trans hv

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fact A (i) for `lowerMedian`, both directions. -/
theorem lowerMedian_le_iff (t : ℕ) :
    lowerMedian G ≤ t ↔
      (Fintype.card V + 1) / 2 ≤ (Finset.univ.filter (fun v => G.degree v ≤ t)).card :=
  lowerMedianOf_le_iff _ t

/-- Fact A (ii) for `lowerMedian`, both directions (`n ≥ 1`). -/
theorem le_lowerMedian_iff (hn : 0 < Fintype.card V) (t : ℕ) :
    t ≤ lowerMedian G ↔
      Fintype.card V / 2 + 1 ≤ (Finset.univ.filter (fun v => t ≤ G.degree v)).card :=
  le_lowerMedianOf_iff _ hn t

/-- Fact A (i): if `lowerMedian G ≤ t`, at least `⌈n/2⌉` vertices have degree `≤ t`. -/
theorem card_degree_le_of_lowerMedian_le {t : ℕ} (h : lowerMedian G ≤ t) :
    (Fintype.card V + 1) / 2 ≤ (Finset.univ.filter (fun v => G.degree v ≤ t)).card :=
  (lowerMedian_le_iff G t).mp h

/-- Fact A (ii): if `t ≤ lowerMedian G`, at least `⌊n/2⌋ + 1` vertices have degree `≥ t`. -/
theorem card_degree_ge_of_le_lowerMedian (hn : 0 < Fintype.card V) {t : ℕ}
    (h : t ≤ lowerMedian G) :
    Fintype.card V / 2 + 1 ≤ (Finset.univ.filter (fun v => t ≤ G.degree v)).card :=
  (le_lowerMedian_iff G hn t).mp h

theorem exists_degree_eq_lowerMedian (hn : 0 < Fintype.card V) :
    ∃ v, G.degree v = lowerMedian G :=
  exists_eq_lowerMedianOf _ hn

/-- Monotonicity of `lowerMedian` under pointwise degree comparison (used in Lemma M). -/
theorem lowerMedian_mono {G' : SimpleGraph V} [DecidableRel G'.Adj]
    (h : ∀ v, G'.degree v ≤ G.degree v) : lowerMedian G' ≤ lowerMedian G :=
  lowerMedianOf_mono h

end Median

/-! ## Closed graphs, traceability, the statement -/

section Rest

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` is *closed* (Bondy-Chvátal closure is `G` itself, in the form used by the proof):
"d(u) + d(v) <= n - 2 for all distinct non-adjacent u, v". -/
def IsClosedGraph : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → G.degree u + G.degree v ≤ Fintype.card V - 2

/-- `G` has a Hamiltonian path: "G has a Hamiltonian path", i.e. some walk visits every vertex
exactly once. -/
def Traceable : Prop :=
  ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

end Rest

/-- Conjecture 213 (Graffiti.pc, Written on the Wall II): "If G is a simple connected graph with
n > 1 such that 2 + the lower median of the degree sequence of the complement of G <=
gamma_2(complement of G), then G has a Hamiltonian path." Stated here, not proved. -/
def Conjecture213Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 1 < Fintype.card V → lowerMedian Gᶜ + 2 ≤ gamma2 Gᶜ → Traceable G

end W213

/-! From `LeanWowii/W213/Selection.lean`, lines 14-72. -/

namespace W213

theorem selection_lemma {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : ℕ) (hr : 2 ≤ r) (P : Finset α) (Y' : Finset β) (hY : r ≤ Y'.card)
    (A : β → Finset α) (hA : ∀ y ∈ Y', (A y).card ≤ r - 2) :
    ∃ B ⊆ P, ∃ R ⊆ Y', B.card + R.card = r ∧ 2 ≤ R.card ∧
      ∀ q ∈ P \ B, (R.filter (fun y => q ∈ A y)).card ≤ R.card - 2 := by
  induction r, hr using Nat.le_induction generalizing P Y' A with
  | base =>
    -- every `A y` is empty; take `B = ∅` and any two indices
    obtain ⟨R, hRY, hRc⟩ := Finset.exists_subset_card_eq hY
    refine ⟨∅, Finset.empty_subset _, R, hRY, by simp [hRc], by omega, ?_⟩
    intro q _
    have : R.filter (fun y => q ∈ A y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hy hq
      have h0 := hA y (hRY hy)
      have : (A y).card = 0 := by omega
      rw [Finset.card_eq_zero] at this
      simp [this] at hq
    simp [this]
  | succ r hr ih =>
    obtain ⟨R0, hR0Y, hR0c⟩ := Finset.exists_subset_card_eq hY
    by_cases hgood : ∀ q ∈ P, (R0.filter (fun y => q ∈ A y)).card ≤ r + 1 - 2
    · refine ⟨∅, Finset.empty_subset _, R0, hR0Y, by simp [hR0c], by omega, ?_⟩
      intro q hq
      rw [hR0c]
      exact hgood q (Finset.mem_sdiff.1 hq).1
    · push Not at hgood
      obtain ⟨x, hxP, hx⟩ := hgood
      set Y'' := R0.filter (fun y => x ∈ A y) with hY''
      have hY''c : r ≤ Y''.card := by omega
      have hA' : ∀ y ∈ Y'', ((A y).erase x).card ≤ r - 2 := by
        intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.card_erase_of_mem hy.2]
        have := hA y (hR0Y hy.1)
        omega
      obtain ⟨B', hB'P, R, hRY'', hcard, hR2, hsel⟩ :=
        ih (P.erase x) Y'' hY''c (fun y => (A y).erase x) hA'
      have hxB' : x ∉ B' := fun h => by simpa using hB'P h
      refine ⟨insert x B', ?_, R, ?_, ?_, hR2, ?_⟩
      · exact Finset.insert_subset hxP (hB'P.trans (Finset.erase_subset _ _))
      · exact hRY''.trans ((Finset.filter_subset _ _).trans hR0Y)
      · rw [Finset.card_insert_of_notMem hxB']
        omega
      · intro q hq
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hq
        obtain ⟨hqP, hqx, hqB'⟩ := hq
        have hq' : q ∈ P.erase x \ B' :=
          Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hqx, hqP⟩, hqB'⟩
        have heq : R.filter (fun y => q ∈ A y) = R.filter (fun y => q ∈ (A y).erase x) := by
          apply Finset.filter_congr
          intro y _
          simp [hqx]
        rw [heq]
        exact hsel q hq'

end W213

/-! From `LeanWowii/W213/Structure.lean`, lines 20-475. -/

namespace W213

set_option linter.unusedSectionVars false

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Definitions -/

/-- `T = {v : d_H(v) ≤ m}` with `H = Gᶜ`, `m = lowerMedian Gᶜ`. -/
def setT : Finset V := univ.filter (fun v => Gᶜ.degree v ≤ lowerMedian Gᶜ)

/-- `Q = {v : m ≤ d(v)}`. -/
def setQ : Finset V := univ.filter (fun v => lowerMedian Gᶜ ≤ G.degree v)

/-- `U = {v : d(v) = n - 1}`, the universal vertices. -/
def setU : Finset V := univ.filter (fun v => G.degree v = Fintype.card V - 1)

/-- `Y = V \ Q = {v : d(v) ≤ m - 1}`. -/
def setY : Finset V := univ.filter (fun v => G.degree v < lowerMedian Gᶜ)

/-- `P = Q \ U`. -/
def setP : Finset V := setQ G \ setU G

/-- `r = m - u + 1`. -/
def rS : ℕ := lowerMedian Gᶜ - (setU G).card + 1

/-- Setting S of the proof. -/
structure SettingS : Prop where
  closed : IsClosedGraph G
  connected : G.Connected
  ne_top : G ≠ ⊤
  two_m : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1

variable {G}

@[simp] theorem mem_setT {v : V} : v ∈ setT G ↔ Gᶜ.degree v ≤ lowerMedian Gᶜ := by
  simp [setT]

@[simp] theorem mem_setQ {v : V} : v ∈ setQ G ↔ lowerMedian Gᶜ ≤ G.degree v := by
  simp [setQ]

@[simp] theorem mem_setU {v : V} : v ∈ setU G ↔ G.degree v = Fintype.card V - 1 := by
  simp [setU]

@[simp] theorem mem_setY {v : V} : v ∈ setY G ↔ G.degree v < lowerMedian Gᶜ := by
  simp [setY]

@[simp] theorem mem_setP {v : V} :
    v ∈ setP G ↔ lowerMedian Gᶜ ≤ G.degree v ∧ G.degree v ≠ Fintype.card V - 1 := by
  simp [setP]

theorem mem_setY_iff_not_mem_setQ {v : V} : v ∈ setY G ↔ v ∉ setQ G := by
  simp

theorem setY_eq_compl : setY G = (setQ G)ᶜ := by
  ext v; simp

/-! ## Basic graph facts -/

theorem degree_le_card_sub_one (v : V) : G.degree v ≤ Fintype.card V - 1 := by
  have := G.degree_lt_card_verts v; omega

theorem degree_compl_eq (v : V) : Gᶜ.degree v = Fintype.card V - 1 - G.degree v :=
  SimpleGraph.degree_compl G v

theorem adj_of_mem_setU {u w : V} (hu : u ∈ setU G) (huw : u ≠ w) : G.Adj u w := by
  have h : G.IsUniversal u := (G.degree_eq_card_sub_one u).mp (mem_setU.mp hu)
  exact h huw

/-- A vertex that is not universal has a non-neighbour. -/
theorem exists_nonadj_of_not_mem_setU {v : V} (hv : v ∉ setU G) :
    ∃ w, v ≠ w ∧ ¬ G.Adj v w := by
  have h : ¬ G.IsUniversal v := by
    intro h; exact hv (mem_setU.mpr ((G.degree_eq_card_sub_one v).mpr h))
  simp only [SimpleGraph.IsUniversal, not_forall] at h
  obtain ⟨w, hw, hna⟩ := h
  exact ⟨w, hw, hna⟩

/-- In a connected graph with at least two vertices, every vertex has degree at least 1. -/
theorem degree_pos_of_connected (hc : G.Connected) (hn : 1 < Fintype.card V) (v : V) :
    0 < G.degree v := by
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hn v
  obtain ⟨p⟩ := hc.preconnected v w
  rw [SimpleGraph.degree_pos_iff_exists_adj]
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact ⟨_, h⟩

/-- A non-complete graph has two distinct non-adjacent vertices. -/
theorem exists_nonadj_of_ne_top (h : G ≠ ⊤) : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
  by_contra hc
  push Not at hc
  apply h
  ext a b
  simp only [SimpleGraph.top_adj]
  exact ⟨fun hab => G.ne_of_adj hab, fun hab => hc a b hab⟩

theorem one_lt_card_of_ne_top (h : G ≠ ⊤) : 1 < Fintype.card V := by
  obtain ⟨a, b, hab, -⟩ := exists_nonadj_of_ne_top h
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩

/-- The number of `Gᶜ`-neighbours of `v` inside `D` plus the number of `G`-neighbours of `v`
inside `D` is `|D|`, when `v ∉ D`. -/
theorem card_filter_compl_add (D : Finset V) {v : V} (hv : v ∉ D) :
    (D.filter (Gᶜ.Adj v)).card + (D.filter (G.Adj v)).card = D.card := by
  have h1 : D.filter (Gᶜ.Adj v) = D.filter (fun w => ¬ G.Adj v w) := by
    apply Finset.filter_congr
    intro w hw
    rw [SimpleGraph.compl_adj]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun e => hv (e ▸ hw), h⟩
  rw [h1, add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem card_filter_adj_le_degree (D : Finset V) (v : V) :
    (D.filter (G.Adj v)).card ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter] at hw
  simpa using hw.2

/-! ## Lemma G -/

section LemmaG

/-- Lemma G (a): `|T| ≥ ⌈n/2⌉`. -/
theorem card_setT : (Fintype.card V + 1) / 2 ≤ (setT G).card :=
  card_degree_le_of_lowerMedian_le Gᶜ le_rfl

/-- Lemma G (a): `T ⊆ Q` when `2m ≤ n - 1`. -/
theorem setT_subset_setQ (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) : setT G ⊆ setQ G := by
  intro v hv
  rw [mem_setT, degree_compl_eq] at hv
  rw [mem_setQ]
  have := degree_le_card_sub_one (G := G) v
  omega

/-- A vertex of `T` has degree at least `n - 1 - m`. -/
theorem degree_ge_of_mem_setT {v : V} (hv : v ∈ setT G) :
    Fintype.card V - 1 - lowerMedian Gᶜ ≤ G.degree v := by
  rw [mem_setT, degree_compl_eq] at hv
  have := degree_le_card_sub_one (G := G) v
  omega

/-- Lemma G (b): `Q` is a clique of `G`. Only closedness is needed: the proof's use of
`2m ≤ n - 1` (to get `T ⊆ Q`) can be avoided, since `t ∈ T` and `x ∈ Q` already give
`d(t) + d(x) ≥ n - 1`. -/
theorem setQ_adj (hcl : IsClosedGraph G)
    {a b : V} (ha : a ∈ setQ G) (hb : b ∈ setQ G) (hab : a ≠ b) : G.Adj a b := by
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  -- a vertex of T is adjacent to every other vertex of Q
  have key : ∀ t x, t ∈ setT G → x ∈ setQ G → t ≠ x → G.Adj t x := by
    intro t x ht hx htx
    by_contra hna
    have h1 := hcl t x htx hna
    have h2 := degree_ge_of_mem_setT ht
    rw [mem_setQ] at hx
    omega
  by_contra hna
  by_cases haT : a ∈ setT G
  · exact hna (key a b haT hb hab)
  by_cases hbT : b ∈ setT G
  · exact hna (G.adj_symm (key b a hbT ha hab.symm))
  -- neither is in T: both are adjacent to all of T
  have hdeg : ∀ x, x ∈ setQ G → x ∉ setT G → (setT G).card ≤ G.degree x := by
    intro x hx hxT
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro t ht
    rw [SimpleGraph.mem_neighborFinset]
    exact G.adj_symm (key t x ht hx (fun e => hxT (e ▸ ht)))
  have h1 := hdeg a ha haT
  have h2 := hdeg b hb hbT
  have h3 := hcl a b hab hna
  have h4 := card_setT (G := G)
  omega

/-- Lemma G (d), first part: every non-neighbour of a vertex of `Q` lies in `Y`. -/
theorem mem_setY_of_nonadj (hcl : IsClosedGraph G)
    {q w : V} (hq : q ∈ setQ G) (hqw : q ≠ w) (hna : ¬ G.Adj q w) : w ∈ setY G := by
  rw [mem_setY_iff_not_mem_setQ]
  intro hw
  exact hna (setQ_adj hcl hq hw hqw)

/-- Lemma G (d), in complement form: every `Gᶜ`-neighbour of a vertex of `Q` lies in `Y`. -/
theorem mem_setY_of_compl_adj (hcl : IsClosedGraph G)
    {q w : V} (hq : q ∈ setQ G) (h : Gᶜ.Adj q w) : w ∈ setY G := by
  rw [SimpleGraph.compl_adj] at h
  exact mem_setY_of_nonadj hcl hq h.1 h.2

/-- Lemma G (c): `U ⊆ Q`. -/
theorem setU_subset_setQ (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) : setU G ⊆ setQ G := by
  intro v hv
  rw [mem_setU] at hv
  rw [mem_setQ]
  omega

/-- Lemma G (c): `Y` is nonempty when `G` is closed and not complete. -/
theorem setY_nonempty (hcl : IsClosedGraph G) (hne : G ≠ ⊤) : (setY G).Nonempty := by
  obtain ⟨a, b, hab, hna⟩ := exists_nonadj_of_ne_top hne
  by_contra hY
  rw [Finset.not_nonempty_iff_eq_empty] at hY
  have hQ : ∀ v, v ∈ setQ G := by
    intro v
    by_contra hv
    have : v ∈ setY G := mem_setY_iff_not_mem_setQ.mpr hv
    rw [hY] at this
    simp at this
  exact hna (setQ_adj hcl (hQ a) (hQ b) hab)

/-- Lemma G (c): every `y ∈ Y` is adjacent to every vertex of `U`. -/
theorem adj_setU_of_mem_setY (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1)
    {y u : V} (hy : y ∈ setY G) (hu : u ∈ setU G) : G.Adj y u := by
  have hyu : u ≠ y := by
    rintro rfl
    rw [mem_setY] at hy
    rw [mem_setU] at hu
    omega
  exact G.adj_symm (adj_of_mem_setU hu hyu)

/-- Lemma G (c): `U ⊆ N(y)` for `y ∈ Y`. -/
theorem setU_subset_neighborFinset (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1)
    {y : V} (hy : y ∈ setY G) : setU G ⊆ G.neighborFinset y := by
  intro u hu
  rw [SimpleGraph.mem_neighborFinset]
  exact adj_setU_of_mem_setY hm hy hu

/-- Lemma G (c): `u ≤ d(y) ≤ m - 1` for `y ∈ Y` (stated as `u ≤ d(y)` and `d(y) + 1 ≤ m`). -/
theorem card_setU_le_degree (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1)
    {y : V} (hy : y ∈ setY G) : (setU G).card ≤ G.degree y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card (setU_subset_neighborFinset hm hy)

theorem degree_add_one_le_of_mem_setY {y : V} (hy : y ∈ setY G) :
    G.degree y + 1 ≤ lowerMedian Gᶜ := by
  rw [mem_setY] at hy; omega

/-- Lemma G (c): `u ≤ m - 1`, i.e. `u + 1 ≤ m`. -/
theorem card_setU_add_one_le (hcl : IsClosedGraph G)
    (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) (hne : G ≠ ⊤) :
    (setU G).card + 1 ≤ lowerMedian Gᶜ := by
  obtain ⟨y, hy⟩ := setY_nonempty hcl hne
  have h1 := card_setU_le_degree hm hy
  have h2 := degree_add_one_le_of_mem_setY hy
  omega

/-- Lemma G (c): `r ≥ 2`. -/
theorem two_le_rS (hcl : IsClosedGraph G)
    (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) (hne : G ≠ ⊤) : 2 ≤ rS G := by
  have := card_setU_add_one_le hcl hm hne
  unfold rS; omega

/-- `r + u = m + 1` (in Setting S). -/
theorem rS_add_card_setU (hcl : IsClosedGraph G)
    (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) (hne : G ≠ ⊤) :
    rS G + (setU G).card = lowerMedian Gᶜ + 1 := by
  have := card_setU_add_one_le hcl hm hne
  unfold rS; omega

/-- Lemma G (d), second part: every vertex of `P` has a non-neighbour. -/
theorem exists_nonadj_of_mem_setP {q : V} (hq : q ∈ setP G) : ∃ w, q ≠ w ∧ ¬ G.Adj q w := by
  apply exists_nonadj_of_not_mem_setU
  simp only [setP, Finset.mem_sdiff] at hq
  exact hq.2

/-- Lemma G (e): every vertex of `P` has degree at most `n - 3`. -/
theorem degree_add_three_le_of_mem_setP (hcl : IsClosedGraph G) (hc : G.Connected)
    {q : V} (hq : q ∈ setP G) : G.degree q + 3 ≤ Fintype.card V := by
  obtain ⟨y, hqy, hna⟩ := exists_nonadj_of_mem_setP hq
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨q, y, hqy⟩
  have h1 := hcl q y hqy hna
  have h2 := degree_pos_of_connected hc hn y
  omega

/-- Lemma G (e): every vertex of `P` has at least two non-neighbours (`Gᶜ`-degree `≥ 2`). -/
theorem two_le_degree_compl_of_mem_setP (hcl : IsClosedGraph G) (hc : G.Connected)
    {q : V} (hq : q ∈ setP G) : 2 ≤ Gᶜ.degree q := by
  have := degree_add_three_le_of_mem_setP hcl hc hq
  rw [degree_compl_eq]
  omega

/-- Lemma G (d)+(e): every vertex `q` of `P` has at least two `Gᶜ`-neighbours inside `Y`. -/
theorem two_le_card_filter_setY_of_mem_setP (hcl : IsClosedGraph G) (hc : G.Connected)
    {q : V} (hq : q ∈ setP G) : 2 ≤ ((setY G).filter (Gᶜ.Adj q)).card := by
  have h := two_le_degree_compl_of_mem_setP hcl hc hq
  have hqQ : q ∈ setQ G := (Finset.mem_sdiff.mp hq).1
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  refine h.trans (Finset.card_le_card ?_)
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw
  exact Finset.mem_filter.mpr ⟨mem_setY_of_compl_adj hcl hqQ hw, hw⟩

/-- Lemma G (d)+(e), for any `D ⊇ Y`: every vertex of `P` has two `Gᶜ`-neighbours in `D`. -/
theorem two_le_card_filter_of_setY_subset (hcl : IsClosedGraph G) (hc : G.Connected)
    {D : Finset V} (hD : setY G ⊆ D)
    {q : V} (hq : q ∈ setP G) : 2 ≤ (D.filter (Gᶜ.Adj q)).card :=
  (two_le_card_filter_setY_of_mem_setP hcl hc hq).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ hD))

/-- Lemma G (f): `|N(y) ∩ P| + u + 1 ≤ m` for `y ∈ Y`. -/
theorem card_filter_setP_add_le (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1)
    {y : V} (hy : y ∈ setY G) :
    ((setP G).filter (G.Adj y)).card + (setU G).card + 1 ≤ lowerMedian Gᶜ := by
  have hdisj : Disjoint ((setP G).filter (G.Adj y)) (setU G) := by
    rw [Finset.disjoint_left]
    intro v hv hvU
    have := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
    exact this hvU
  have hsub : (setP G).filter (G.Adj y) ∪ setU G ⊆ G.neighborFinset y := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.mp hv).2
    · exact setU_subset_neighborFinset hm hy hv
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := degree_add_one_le_of_mem_setY hy
  omega

/-- Lemma G (f): every `y ∈ Y` has at most `r - 2` neighbours in `P`. -/
theorem card_filter_setP_le_rS_sub_two (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1)
    {y : V} (hy : y ∈ setY G) : ((setP G).filter (G.Adj y)).card ≤ rS G - 2 := by
  have := card_filter_setP_add_le hm hy
  unfold rS; omega

/-- Lemma G (g): `U`, `P`, `Y` are pairwise disjoint. -/
theorem disjoint_setU_setP : Disjoint (setU G) (setP G) := by
  rw [Finset.disjoint_left]
  intro v hU hP
  exact (Finset.mem_sdiff.mp hP).2 hU

theorem disjoint_setP_setY : Disjoint (setP G) (setY G) := by
  rw [Finset.disjoint_left]
  intro v hP hY
  exact (mem_setY_iff_not_mem_setQ.mp hY) (Finset.mem_sdiff.mp hP).1

theorem disjoint_setU_setY (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) :
    Disjoint (setU G) (setY G) := by
  rw [Finset.disjoint_left]
  intro v hU hY
  exact (mem_setY_iff_not_mem_setQ.mp hY) (setU_subset_setQ hm hU)

/-- Lemma G (g): every vertex lies in `U`, `P` or `Y`. -/
theorem mem_setU_or_setP_or_setY (v : V) : v ∈ setU G ∨ v ∈ setP G ∨ v ∈ setY G := by
  by_cases hU : v ∈ setU G
  · exact Or.inl hU
  by_cases hQ : v ∈ setQ G
  · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hQ, hU⟩))
  · exact Or.inr (Or.inr (mem_setY_iff_not_mem_setQ.mpr hQ))

/-- Lemma G (g): `U ∪ P ∪ Y = V`. -/
theorem setU_union_setP_union_setY : setU G ∪ setP G ∪ setY G = Finset.univ := by
  ext v
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  rcases mem_setU_or_setP_or_setY (G := G) v with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Lemma G (g): `u + |P| + |Y| = n`. -/
theorem card_setU_add_card_setP_add_card_setY (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) :
    (setU G).card + (setP G).card + (setY G).card = Fintype.card V := by
  rw [← Finset.card_union_of_disjoint disjoint_setU_setP,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_setU_setY hm, disjoint_setP_setY⟩),
    setU_union_setP_union_setY, Finset.card_univ]

end LemmaG

/-! ## Lemma 3 -/

/-- Lemma 3: if `y ∈ Y` (i.e. `d(y) ≤ m - 1`), `y ∉ D` and `|D| ≥ m + 1`, then at least two
vertices of `D` are `Gᶜ`-adjacent to `y`. (No other hypothesis is needed.) -/
theorem two_le_card_filter_of_mem_setY {D : Finset V} (hD : lowerMedian Gᶜ + 1 ≤ D.card)
    {y : V} (hy : y ∈ setY G) (hyD : y ∉ D) : 2 ≤ (D.filter (Gᶜ.Adj y)).card := by
  have h1 := card_filter_compl_add (G := G) D hyD
  have h2 := card_filter_adj_le_degree (G := G) D y
  have h3 := degree_add_one_le_of_mem_setY hy
  omega

/-! ## Lemma G bundled under Setting S -/

section Bundled

variable (hS : SettingS G)
include hS

theorem SettingS.one_lt_card : 1 < Fintype.card V := one_lt_card_of_ne_top hS.ne_top

/-- (a) -/
theorem SettingS.lemmaG_a :
    (Fintype.card V + 1) / 2 ≤ (setT G).card ∧ setT G ⊆ setQ G :=
  ⟨card_setT, setT_subset_setQ hS.two_m⟩

/-- (b) -/
theorem SettingS.lemmaG_b {a b : V} (ha : a ∈ setQ G) (hb : b ∈ setQ G) (hab : a ≠ b) :
    G.Adj a b := setQ_adj hS.closed ha hb hab

/-- (c) -/
theorem SettingS.lemmaG_c :
    (setY G).Nonempty ∧ setU G ⊆ setQ G ∧
      (∀ y ∈ setY G, ∀ u ∈ setU G, G.Adj y u) ∧
      (∀ y ∈ setY G, (setU G).card ≤ G.degree y ∧ G.degree y + 1 ≤ lowerMedian Gᶜ) ∧
      (setU G).card + 1 ≤ lowerMedian Gᶜ ∧ 2 ≤ rS G :=
  ⟨setY_nonempty hS.closed hS.ne_top, setU_subset_setQ hS.two_m,
    fun _ hy _ hu => adj_setU_of_mem_setY hS.two_m hy hu,
    fun _ hy => ⟨card_setU_le_degree hS.two_m hy, degree_add_one_le_of_mem_setY hy⟩,
    card_setU_add_one_le hS.closed hS.two_m hS.ne_top,
    two_le_rS hS.closed hS.two_m hS.ne_top⟩

/-- (d) -/
theorem SettingS.lemmaG_d :
    (∀ q ∈ setQ G, ∀ w, Gᶜ.Adj q w → w ∈ setY G) ∧
      (∀ q ∈ setP G, ∃ w, q ≠ w ∧ ¬ G.Adj q w) :=
  ⟨fun _ hq _ h => mem_setY_of_compl_adj hS.closed hq h,
    fun _ hq => exists_nonadj_of_mem_setP hq⟩

/-- (e) -/
theorem SettingS.lemmaG_e {q : V} (hq : q ∈ setP G) :
    2 ≤ Gᶜ.degree q ∧ 2 ≤ ((setY G).filter (Gᶜ.Adj q)).card :=
  ⟨two_le_degree_compl_of_mem_setP hS.closed hS.connected hq,
    two_le_card_filter_setY_of_mem_setP hS.closed hS.connected hq⟩

/-- (f) -/
theorem SettingS.lemmaG_f {y : V} (hy : y ∈ setY G) :
    ((setP G).filter (G.Adj y)).card ≤ rS G - 2 :=
  card_filter_setP_le_rS_sub_two hS.two_m hy

/-- (g) -/
theorem SettingS.lemmaG_g :
    Disjoint (setU G) (setP G) ∧ Disjoint (setP G) (setY G) ∧ Disjoint (setU G) (setY G) ∧
      setU G ∪ setP G ∪ setY G = Finset.univ ∧
      (setU G).card + (setP G).card + (setY G).card = Fintype.card V :=
  ⟨disjoint_setU_setP, disjoint_setP_setY, disjoint_setU_setY hS.two_m,
    setU_union_setP_union_setY, card_setU_add_card_setP_add_card_setY hS.two_m⟩

/-- `r + u = m + 1`. -/
theorem SettingS.rS_add_card_setU : rS G + (setU G).card = lowerMedian Gᶜ + 1 :=
  W213.rS_add_card_setU hS.closed hS.two_m hS.ne_top

/-- Lemma 3 under Setting S. -/
theorem SettingS.lemma3 {D : Finset V} (hD : lowerMedian Gᶜ + 1 ≤ D.card)
    {y : V} (hy : y ∈ setY G) (hyD : y ∉ D) : 2 ≤ (D.filter (Gᶜ.Adj y)).card :=
  two_le_card_filter_of_mem_setY hD hy hyD

/-- (d)+(e) for any `D ⊇ Y`, under Setting S (used in Case 2b of Theorem 1). -/
theorem SettingS.two_le_of_setY_subset {D : Finset V} (hD : setY G ⊆ D)
    {q : V} (hq : q ∈ setP G) : 2 ≤ (D.filter (Gᶜ.Adj q)).card :=
  two_le_card_filter_of_setY_subset hS.closed hS.connected hD hq

end Bundled

end W213

/-! From `LeanWowii/W213/CaseJ.lean`, lines 15-71. -/

namespace W213

set_option linter.unusedSectionVars false

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma J (a): if `n ≥ 2` and `n ≤ 2 * lowerMedian X`, then `gamma2 X ≤ lowerMedian X + 1`. -/
theorem lemmaJ (X : SimpleGraph V) [DecidableRel X.Adj] (hn : 2 ≤ Fintype.card V)
    (hm : Fintype.card V ≤ 2 * lowerMedian X) : gamma2 X ≤ lowerMedian X + 1 := by
  set n := Fintype.card V with hn_def
  set m := lowerMedian X with hm_def
  have hpos : 0 < n := by omega
  -- m ≤ n - 1
  obtain ⟨v0, hv0⟩ := exists_degree_eq_lowerMedian X hpos
  have hmlt : m < n := by
    have := X.degree_lt_card_verts v0
    rw [hm_def, ← hv0]; exact this
  -- W
  set W := Finset.univ.filter (fun v => m ≤ X.degree v) with hW
  have hWcard : n / 2 + 1 ≤ W.card := card_degree_ge_of_le_lowerMedian X hpos le_rfl
  have ha : n - m - 1 ≤ W.card := by omega
  obtain ⟨A, hAW, hAcard⟩ := Finset.exists_subset_card_eq ha
  set D := Finset.univ \ A with hD
  have hDcard : D.card = m + 1 := by
    rw [hD, Finset.card_univ_sdiff, hAcard]; omega
  refine (gamma2_le_iff X (m + 1)).mpr ⟨D, ?_, hDcard.le⟩
  intro x hx
  have hxA : x ∈ A := by simpa [hD] using hx
  have hxdeg : m ≤ X.degree x := by
    have := hAW hxA; simpa [hW] using this
  -- split the neighbourhood of x into the parts in D and in A
  have hsplit : (Finset.univ.filter (X.Adj x)).card =
      (D.filter (X.Adj x)).card + (A.filter (X.Adj x)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext w; simp [hD]; tauto
    · exact Finset.disjoint_filter_filter (Finset.sdiff_disjoint)
  have hdeg : (Finset.univ.filter (X.Adj x)).card = X.degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have hAx : (A.filter (X.Adj x)).card ≤ A.card - 1 := by
    have hsub : A.filter (X.Adj x) ⊆ A.erase x := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact Finset.mem_erase.mpr ⟨fun h => X.irrefl (h ▸ hw.2), hw.1⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hxA] at this
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
  omega

/-- Lemma J for the complement, in the form used by Theorem 1 / Conjecture 213. -/
theorem lemmaJ_compl (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hm : Fintype.card V ≤ 2 * lowerMedian Gᶜ) : gamma2 Gᶜ ≤ lowerMedian Gᶜ + 1 :=
  lemmaJ Gᶜ hn hm

end W213

/-! From `LeanWowii/W213/Theorem1.lean`, lines 24-125. -/

namespace W213

set_option linter.unusedSectionVars false

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Case 2a of Theorem 1. -/
theorem theorem1_case2a {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcl : IsClosedGraph G) (hne : G ≠ ⊤)
    (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) (hY : rS G ≤ (setY G).card) :
    gamma2 Gᶜ ≤ lowerMedian Gᶜ + 1 := by
  have hr := two_le_rS hcl hm hne
  have hru := rS_add_card_setU hcl hm hne
  obtain ⟨B, hBP, R, hRY, hcard, hR2, hsel⟩ :=
    selection_lemma (rS G) hr (setP G) (setY G) hY (fun y => (setP G).filter (G.Adj y))
      (fun y hy => card_filter_setP_le_rS_sub_two hm hy)
  set D := setU G ∪ B ∪ R with hD_def
  have hdUB : Disjoint (setU G) B := disjoint_setU_setP.mono_right hBP
  have hdUBR : Disjoint (setU G ∪ B) R :=
    Finset.disjoint_union_left.mpr
      ⟨(disjoint_setU_setY hm).mono_right hRY, (disjoint_setP_setY.mono_left hBP).mono_right hRY⟩
  have hDcard : D.card = lowerMedian Gᶜ + 1 := by
    rw [hD_def, Finset.card_union_of_disjoint hdUBR, Finset.card_union_of_disjoint hdUB]
    omega
  have hdom : IsTwoDominating Gᶜ D := by
    intro v hv
    have hvU : v ∉ setU G := fun h => hv (by rw [hD_def]; simp [h])
    have hvB : v ∉ B := fun h => hv (by rw [hD_def]; simp [h])
    have hvR : v ∉ R := fun h => hv (by rw [hD_def]; simp [h])
    rcases mem_setU_or_setP_or_setY (G := G) v with h | h | h
    · exact absurd h hvU
    · -- v ∈ P \ B: at least two vertices of R are non-adjacent to v
      have hs := hsel v (Finset.mem_sdiff.mpr ⟨h, hvB⟩)
      have hfeq : R.filter (fun y => v ∈ (setP G).filter (G.Adj y)) = R.filter (G.Adj v) := by
        apply Finset.filter_congr
        intro y _
        simp only [Finset.mem_filter, h, true_and]
        exact ⟨fun e => e.symm, fun e => e.symm⟩
      rw [hfeq] at hs
      have hsplit := card_filter_compl_add (G := G) R hvR
      have hsub : R.filter (Gᶜ.Adj v) ⊆ D.filter (Gᶜ.Adj v) :=
        Finset.filter_subset_filter _ (by rw [hD_def]; exact Finset.subset_union_right)
      have := Finset.card_le_card hsub
      omega
    · exact two_le_card_filter_of_mem_setY (by omega) h hv
  have := gamma2_le Gᶜ hdom
  omega

/-- Case 2b of Theorem 1. -/
theorem theorem1_case2b {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcl : IsClosedGraph G) (hc : G.Connected) (hne : G ≠ ⊤)
    (hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1) (hY : (setY G).card < rS G) :
    gamma2 Gᶜ ≤ lowerMedian Gᶜ + 1 := by
  have hru := rS_add_card_setU hcl hm hne
  have hsum := card_setU_add_card_setP_add_card_setY hm
  have hc0 : lowerMedian Gᶜ + 1 - (setU G).card - (setY G).card ≤ (setP G).card := by
    have := one_lt_card_of_ne_top hne
    omega
  obtain ⟨B0, hB0P, hB0card⟩ := Finset.exists_subset_card_eq hc0
  set D := setU G ∪ setY G ∪ B0 with hD_def
  have hDcard : D.card ≤ lowerMedian Gᶜ + 1 := by
    have h1 := Finset.card_union_le (setU G ∪ setY G) B0
    have h2 := Finset.card_union_le (setU G) (setY G)
    rw [hD_def]
    omega
  have hYD : setY G ⊆ D := by
    rw [hD_def]
    exact Finset.subset_union_left.trans' Finset.subset_union_right
  have hdom : IsTwoDominating Gᶜ D := by
    intro v hv
    have hvU : v ∉ setU G := fun h => hv (by rw [hD_def]; simp [h])
    have hvY : v ∉ setY G := fun h => hv (hYD h)
    rcases mem_setU_or_setP_or_setY (G := G) v with h | h | h
    · exact absurd h hvU
    · exact two_le_card_filter_of_setY_subset hcl hc hYD h
    · exact absurd h hvY
  exact (gamma2_le Gᶜ hdom).trans hDcard

/-- **Theorem 1.** Every closed, connected, non-complete graph `G` satisfies
`gamma2 Gᶜ ≤ lowerMedian Gᶜ + 1`. -/
theorem theorem1 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcl : IsClosedGraph G) (hc : G.Connected) (hne : G ≠ ⊤) :
    gamma2 Gᶜ ≤ lowerMedian Gᶜ + 1 := by
  have hn := one_lt_card_of_ne_top hne
  by_cases h1 : Fintype.card V ≤ 2 * lowerMedian Gᶜ
  · exact lemmaJ_compl G (by omega) h1
  · have hm : 2 * lowerMedian Gᶜ ≤ Fintype.card V - 1 := by omega
    by_cases hY : rS G ≤ (setY G).card
    · exact theorem1_case2a hcl hne hm hY
    · exact theorem1_case2b hcl hc hne hm (by omega)

/-- **Corollary 2 (Claim C).** No closed, connected, non-complete graph satisfies
`lowerMedian Gᶜ + 2 ≤ gamma2 Gᶜ`. -/
theorem corollary2 {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcl : IsClosedGraph G) (hc : G.Connected) (hne : G ≠ ⊤) :
    ¬ lowerMedian Gᶜ + 2 ≤ gamma2 Gᶜ := by
  have := theorem1 hcl hc hne
  omega

end W213

/-! From `LeanWowii/W213/Closure.lean`, lines 25-358. -/

namespace W213

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Closure

variable (G : SimpleGraph V)

/-- A Hamiltonian path written as its list of vertices. -/
def IsHamList (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ x, x ∈ L) ∧ L.IsChain G.Adj

/-- `G` has a Hamiltonian path iff some vertex list is a Hamiltonian path. -/
theorem traceable_iff_exists_isHamList : Traceable G ↔ ∃ L, IsHamList G L := by
  constructor
  · rintro ⟨a, b, p, hp⟩
    exact ⟨p.support, p.support_ne_nil, hp.isPath.support_nodup, hp.mem_support,
      p.isChain_adj_support⟩
  · rintro ⟨L, hne, hnd, hmem, hch⟩
    refine ⟨_, _, SimpleGraph.Walk.ofSupport L hne hch, ?_⟩
    rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
      SimpleGraph.Walk.support_ofSupport]
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, hmem⟩
    rw [SimpleGraph.Walk.support_ofSupport]
    exact hnd

variable {G}

theorem isChain_reverse_adj {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

/-- A permutation of a Hamiltonian vertex list that is a chain is again one. -/
theorem isHamList_of_perm {L L' : List V} (hp : L'.Perm L) (hne : L ≠ []) (hnd : L.Nodup)
    (hcov : ∀ x, x ∈ L) (hch : L'.IsChain G.Adj) : IsHamList G L' := by
  refine ⟨?_, hp.nodup_iff.2 hnd, fun x => hp.mem_iff.2 (hcov x), hch⟩
  intro h
  subst h
  exact hne (List.Perm.nil_eq hp).symm

/-- A nodup chain in `G ⊔ edge u v` is a chain in `G`, or splits at the edge `uv`. -/
theorem split_of_isChain_sup_edge {u v : V} :
    ∀ L : List V, L.Nodup → L.IsChain (G ⊔ SimpleGraph.edge u v).Adj →
    L.IsChain G.Adj ∨ ∃ A B : List V, L = A ++ B ∧ A.IsChain G.Adj ∧ B.IsChain G.Adj ∧
      ((A.getLast? = some u ∧ B.head? = some v) ∨ (A.getLast? = some v ∧ B.head? = some u))
  | [], _, _ => Or.inl List.IsChain.nil
  | [a], _, _ => Or.inl (List.IsChain.singleton a)
  | a :: b :: l, hnd, hch => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hab, hrest⟩ := hch
    have hnd' : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
    have hanot : a ∉ b :: l := (List.nodup_cons.1 hnd).1
    have hab' : G.Adj a b ∨ (a = u ∧ b = v ∨ a = v ∧ b = u) := by
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
      tauto
    rcases split_of_isChain_sup_edge (b :: l) hnd' hrest with h | ⟨A, B, hL, hA, hB, hend⟩
    · by_cases hG : G.Adj a b
      · exact Or.inl (List.IsChain.cons_cons hG h)
      · right
        refine ⟨[a], b :: l, rfl, List.IsChain.singleton a, h, ?_⟩
        rcases hab' with hab' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hab' hG
        · left; simp
        · right; simp
    · by_cases hG : G.Adj a b
      · right
        refine ⟨a :: A, B, by simp [hL], ?_, hB, ?_⟩
        · cases A with
          | nil => simp at hend
          | cons c A' =>
            simp only [List.cons_append, List.cons.injEq] at hL
            obtain ⟨rfl, -⟩ := hL
            exact List.IsChain.cons_cons hG hA
        · cases A with
          | nil => simp at hend
          | cons c A' =>
            simpa [List.getLast?_cons] using hend
      · exfalso
        have huv : u ∈ b :: l ∧ v ∈ b :: l := by
          rw [hL]
          rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨List.mem_append_left _ (List.mem_of_mem_getLast? h1),
              List.mem_append_right _ (List.mem_of_mem_head? h2)⟩
          · exact ⟨List.mem_append_right _ (List.mem_of_mem_head? h2),
              List.mem_append_left _ (List.mem_of_mem_getLast? h1)⟩
        rcases hab' with hab' | ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hG hab'
        · exact hanot huv.1
        · exact hanot huv.2

variable [DecidableRel G.Adj]

/-- The core of the closure step: a Hamiltonian path of `G + uv` through `uv`, cut into
`A` (ending at `u`) and `B` (starting at `v`), gives a Hamiltonian path of `G` when
`n - 1 ≤ d(u) + d(v)`. -/
theorem exists_isHamList_of_split {u v : V} (A B : List V) (hnd : (A ++ B).Nodup)
    (hcov : ∀ x, x ∈ A ++ B) (hA : A.IsChain G.Adj) (hB : B.IsChain G.Adj)
    (hu : A.getLast? = some u) (hv : B.head? = some v)
    (hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v) : ∃ L, IsHamList G L := by
  have hAne : A ≠ [] := by rintro rfl; simp at hu
  have hBne : B ≠ [] := by rintro rfl; simp at hv
  have hLne : A ++ B ≠ [] := by simp [hAne]
  obtain ⟨a, ha⟩ : ∃ a, A.head? = some a := Option.isSome_iff_exists.1 (by
    cases A with
    | nil => exact absurd rfl hAne
    | cons c A' => simp)
  obtain ⟨b, hb⟩ : ∃ b, B.getLast? = some b := Option.isSome_iff_exists.1 (by
    cases B using List.reverseRecOn with
    | nil => exact absurd rfl hBne
    | append_singleton B' c => simp)
  -- the two easy cases
  by_cases hav : G.Adj a v
  · refine ⟨A.reverse ++ B, isHamList_of_perm (List.Perm.append_right B (List.reverse_perm A))
      hLne hnd hcov ?_⟩
    refine (isChain_reverse_adj hA).append hB ?_
    intro x hx y hy
    rw [List.getLast?_reverse, ha] at hx
    rw [hv] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    exact hav
  by_cases hub : G.Adj u b
  · refine ⟨A ++ B.reverse, isHamList_of_perm (List.Perm.append_left A (List.reverse_perm B))
      hLne hnd hcov ?_⟩
    refine hA.append (isChain_reverse_adj hB) ?_
    intro x hx y hy
    rw [hu] at hx
    rw [List.head?_reverse, hb] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    exact hub
  -- the counting case
  set n := Fintype.card V with hn
  have hlen : (A ++ B).length = n := by
    rw [← List.toFinset_card_of_nodup hnd, hn, ← Finset.card_univ]
    congr 1
    ext x
    simpa using hcov x
  set k := A.length with hkdef
  have hk : 0 < k := List.length_pos_iff.2 hAne
  have hBl : 0 < B.length := List.length_pos_iff.2 hBne
  have hkn : k < n := by rw [← hlen, List.length_append]; omega
  have hLk1 : (A ++ B)[k - 1]? = some u := by
    rw [List.getElem?_append_left (by omega), ← hu, List.getLast?_eq_getElem?]
  have hLk : (A ++ B)[k]? = some v := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, ← List.head?_eq_getElem?, hv]
  have hL0 : (A ++ B)[0]? = some a := by
    rw [List.getElem?_append_left hk, ← List.head?_eq_getElem?, ha]
  have hLn : (A ++ B)[n - 1]? = some b := by
    rw [← hlen, ← List.getLast?_eq_getElem?, List.getLast?_append, hb]
    rfl
  set f : ℕ → V := fun i => ((A ++ B)[i]?).getD u with hf
  set g : ℕ → V := fun i => ((A ++ B)[i + 1]?).getD v with hg
  set U := (range (n - 1)).filter (fun i => G.Adj u (f i)) with hU
  set W := (range (n - 1)).filter (fun i => G.Adj (g i) v) with hW
  have hUsub : G.neighborFinset u ⊆ U.image f := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 (hcov x)
    have hi' : (A ++ B)[i]? = some x := by rw [List.getElem?_eq_getElem hi, hix]
    have hin : i ≠ n - 1 := by
      rintro rfl
      rw [hLn, Option.some.injEq] at hi'
      subst hi'
      exact hub hx
    rw [Finset.mem_image]
    refine ⟨i, ?_, ?_⟩
    · rw [hU, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simp only [hf, hi', Option.getD_some]
      exact hx
    · simp only [hf, hi', Option.getD_some]
  have hWsub : G.neighborFinset v ⊆ W.image g := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.1 (hcov y)
    have hj' : (A ++ B)[j]? = some y := by rw [List.getElem?_eq_getElem hj, hjy]
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [hL0, Option.some.injEq] at hj'
      subst hj'
      exact hav hy.symm
    have hj1 : j - 1 + 1 = j := by omega
    rw [Finset.mem_image]
    refine ⟨j - 1, ?_, ?_⟩
    · rw [hW, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simp only [hg, hj1, hj', Option.getD_some]
      exact hy.symm
    · simp only [hg, hj1, hj', Option.getD_some]
  have hkU : k - 1 ∉ U := by
    rw [hU, Finset.mem_filter]
    rintro ⟨-, h⟩
    simp only [hf, hLk1, Option.getD_some] at h
    exact G.irrefl h
  have hkW : k - 1 ∉ W := by
    rw [hW, Finset.mem_filter]
    rintro ⟨-, h⟩
    have hk1 : k - 1 + 1 = k := by omega
    simp only [hg, hk1, hLk, Option.getD_some] at h
    exact G.irrefl h
  have hUW : U ∪ W ⊆ (range (n - 1)).erase (k - 1) := by
    intro i hi
    rw [Finset.mem_erase]
    rcases Finset.mem_union.1 hi with hi | hi
    · exact ⟨fun h => hkU (h ▸ hi), (Finset.mem_filter.1 hi).1⟩
    · exact ⟨fun h => hkW (h ▸ hi), (Finset.mem_filter.1 hi).1⟩
  have hcardE : ((range (n - 1)).erase (k - 1)).card = n - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]
  have hdu : G.degree u ≤ U.card := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hUsub).trans Finset.card_image_le
  have hdv : G.degree v ≤ W.card := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hWsub).trans Finset.card_image_le
  have hunion := Finset.card_union_add_card_inter U W
  have hle := Finset.card_le_card hUW
  have hpos : 0 < (U ∩ W).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_inter, hU, hW, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨⟨hin, hui⟩, -, hiv⟩ := hi
  have hik : i ≠ k - 1 := by
    rintro rfl
    exact hkU (by rw [hU, Finset.mem_filter, Finset.mem_range]; exact ⟨hin, hui⟩)
  by_cases hcase : i + 1 < k
  · -- reverse the segment `A[i+1..k-1]`
    have hfi : f i = A[i] := by
      simp only [hf, List.getElem?_append_left (show i < A.length by omega),
        List.getElem?_eq_getElem (show i < A.length by omega), Option.getD_some]
    have hgi : g i = A[i + 1] := by
      simp only [hg, List.getElem?_append_left (show i + 1 < A.length by omega),
        List.getElem?_eq_getElem (show i + 1 < A.length by omega), Option.getD_some]
    rw [hfi] at hui
    rw [hgi] at hiv
    refine ⟨A.take (i + 1) ++ (A.drop (i + 1)).reverse ++ B,
      isHamList_of_perm ?_ hLne hnd hcov ?_⟩
    · have := ((List.reverse_perm (A.drop (i + 1))).append_left (A.take (i + 1))).append_right B
      rwa [List.take_append_drop] at this
    · refine ((hA.take _).append (isChain_reverse_adj (hA.drop _)) ?_).append hB ?_
      · intro x hx y hy
        rw [List.getLast?_take, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ i + 1 = 0 by omega)),
          List.getElem?_eq_getElem (show i + 1 - 1 < A.length by omega)] at hx
        rw [List.head?_reverse, List.getLast?_drop,
          ite_eq_right_of_eq_false _ _ (eq_false (show ¬ A.length ≤ i + 1 by omega)), hu] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact hui.symm
      · intro x hx y hy
        rw [List.getLast?_append, List.getLast?_reverse, List.head?_drop,
          List.getElem?_eq_getElem (show i + 1 < A.length by omega)] at hx
        rw [hv] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact hiv
  · -- reverse the segment `B[0..i-k]`
    have hki : k ≤ i := by omega
    set j := i - k with hj
    have hjB : j + 1 < B.length := by rw [← hlen, List.length_append] at hin; omega
    have hfi : f i = B[j] := by
      simp only [hf, List.getElem?_append_right (show A.length ≤ i by omega), ← hkdef, ← hj,
        List.getElem?_eq_getElem (show j < B.length by omega), Option.getD_some]
    have hgi : g i = B[j + 1] := by
      have : i + 1 - k = j + 1 := by omega
      simp only [hg, List.getElem?_append_right (show A.length ≤ i + 1 by omega), ← hkdef, this,
        List.getElem?_eq_getElem hjB, Option.getD_some]
    rw [hfi] at hui
    rw [hgi] at hiv
    refine ⟨A ++ (B.take (j + 1)).reverse ++ B.drop (j + 1),
      isHamList_of_perm ?_ hLne hnd hcov ?_⟩
    · have := ((List.reverse_perm (B.take (j + 1))).append_left A).append_right (B.drop (j + 1))
      rwa [List.append_assoc A (B.take (j + 1)), List.take_append_drop] at this
    · refine (hA.append (isChain_reverse_adj (hB.take _)) ?_).append (hB.drop _) ?_
      · intro x hx y hy
        rw [hu] at hx
        rw [List.head?_reverse, List.getLast?_take,
          ite_eq_right_of_eq_false _ _ (eq_false (show ¬ j + 1 = 0 by omega)),
          List.getElem?_eq_getElem (show j + 1 - 1 < B.length by omega)] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact hui
      · intro x hx y hy
        rw [List.getLast?_append, List.getLast?_reverse, List.head?_take,
          ite_eq_right_of_eq_false _ _ (eq_false (show ¬ j + 1 = 0 by omega)), hv] at hx
        rw [List.head?_drop, List.getElem?_eq_getElem hjB] at hy
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact hiv.symm

/-- **Lemma C, closure step for Hamiltonian paths.** If `n - 1 ≤ d(u) + d(v)` and `G ⊔ edge u v`
has a Hamiltonian path, then `G` has one. (Distinctness and non-adjacency of `u, v` are not
needed: if `u = v` or `u ~ v` then `G ⊔ edge u v = G`.) -/
theorem traceable_of_traceable_sup_edge' {u v : V}
    (hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v)
    (h : Traceable (G ⊔ SimpleGraph.edge u v)) : Traceable G := by
  rw [traceable_iff_exists_isHamList] at h ⊢
  obtain ⟨L, hne, hnd, hcov, hch⟩ := h
  rcases split_of_isChain_sup_edge L hnd hch with hG | ⟨A, B, rfl, hA, hB, hend⟩
  · exact ⟨L, hne, hnd, hcov, hG⟩
  · rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact exists_isHamList_of_split A B hnd hcov hA hB hu hv hdeg
    · refine exists_isHamList_of_split (u := u) (v := v) B.reverse A.reverse ?_ ?_
        (isChain_reverse_adj hB) (isChain_reverse_adj hA) (by rw [List.getLast?_reverse, hv])
        (by rw [List.head?_reverse, hu]) hdeg
      · rw [← List.reverse_append, List.nodup_reverse]
        exact hnd
      · intro x
        rw [← List.reverse_append, List.mem_reverse]
        exact hcov x

/-- **Lemma C, closure step** in the form stated in the proof: for distinct non-adjacent `u, v`
with `d(u) + d(v) ≥ n - 1`, if `G + uv` is traceable then so is `G`. -/
theorem traceable_of_traceable_sup_edge {u v : V} (_hne : u ≠ v) (_hnadj : ¬ G.Adj u v)
    (hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v)
    (h : Traceable (G ⊔ SimpleGraph.edge u v)) : Traceable G :=
  traceable_of_traceable_sup_edge' hdeg h

/-- **Lemma C.** A graph with no Hamiltonian path such that adding any non-edge creates one
(an edge-maximal non-traceable graph) is closed: `d(u) + d(v) ≤ n - 2` for all distinct
non-adjacent `u, v`. -/
theorem isClosedGraph_of_maximal_nontraceable (hnt : ¬ Traceable G)
    (hmax : ∀ u v, u ≠ v → ¬ G.Adj u v → Traceable (G ⊔ SimpleGraph.edge u v)) :
    IsClosedGraph G := by
  intro u v hne hnadj
  by_contra hlt
  exact hnt (traceable_of_traceable_sup_edge hne hnadj (by omega) (hmax u v hne hnadj))

end Closure

end W213

/-! From `LeanWowii/W213/Monotone.lean`, lines 20-135. -/

namespace W213

set_option linter.unusedSectionVars false

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section General

/-- Degrees are monotone under taking spanning supergraphs. -/
theorem degree_le_of_le {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (h : H' ≤ H) (v : V) : H'.degree v ≤ H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro w hw
  rw [SimpleGraph.mem_neighborFinset] at hw ⊢
  exact h hw

/-- A 2-dominating set of a spanning subgraph `H'` of `H` is 2-dominating in `H`. -/
theorem IsTwoDominating.mono {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (h : H' ≤ H) {D : Finset V} (hD : IsTwoDominating H' D) : IsTwoDominating H D := by
  intro v hv
  refine (hD v hv).trans (Finset.card_le_card ?_)
  intro w hw
  simp only [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, h hw.2⟩

/-- Removing edges does not decrease the 2-domination number: `H' ≤ H → γ₂(H) ≤ γ₂(H')`. -/
theorem gamma2_anti {H H' : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel H'.Adj]
    (h : H' ≤ H) : gamma2 H ≤ gamma2 H' := by
  obtain ⟨D, hD, hc⟩ := gamma2_spec H'
  rw [← hc]
  exact gamma2_le H (hD.mono h)

/-- Removing edges does not increase the lower median of the degree sequence. -/
theorem lowerMedian_mono_of_le {H H' : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel H'.Adj] (h : H' ≤ H) : lowerMedian H' ≤ lowerMedian H :=
  lowerMedian_mono H (degree_le_of_le h)

/-- For a spanning supergraph `G'` of `G`: `γ₂(Gᶜ) ≤ γ₂(G'ᶜ)`. -/
theorem gamma2_compl_le_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : G ≤ G') : gamma2 Gᶜ ≤ gamma2 G'ᶜ :=
  gamma2_anti (compl_le_compl h)

/-- For a spanning supergraph `G'` of `G`: `lm(G'ᶜ) ≤ lm(Gᶜ)`. -/
theorem lowerMedian_compl_le_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (h : G ≤ G') : lowerMedian G'ᶜ ≤ lowerMedian Gᶜ :=
  lowerMedian_mono_of_le (compl_le_compl h)

/-- Lemma M for a spanning supergraph, slack form over `ℤ`:
`σ(G) ≤ σ(G')` where `σ(G) = γ₂(Gᶜ) - lm(Gᶜ) - 2`. -/
theorem slack_le_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : G ≤ G') :
    (gamma2 Gᶜ : ℤ) - lowerMedian Gᶜ - 2 ≤ (gamma2 G'ᶜ : ℤ) - lowerMedian G'ᶜ - 2 := by
  have h1 := gamma2_compl_le_of_le h
  have h2 := lowerMedian_compl_le_of_le h
  omega

/-- Lemma M for a spanning supergraph, hypothesis form: the hypothesis of Conjecture 213,
`lm(Gᶜ) + 2 ≤ γ₂(Gᶜ)`, passes from `G` to every spanning supergraph `G'`. -/
theorem hyp_of_le {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : G ≤ G') (hyp : lowerMedian Gᶜ + 2 ≤ gamma2 Gᶜ) :
    lowerMedian G'ᶜ + 2 ≤ gamma2 G'ᶜ := by
  have h1 := gamma2_compl_le_of_le h
  have h2 := lowerMedian_compl_le_of_le h
  omega

end General

section AddEdge

variable (G : SimpleGraph V)

/-- The complement of `G + uv` is `Gᶜ - uv`. -/
theorem compl_sup_edge (u v : V) : (G ⊔ SimpleGraph.edge u v)ᶜ = Gᶜ \ SimpleGraph.edge u v := by
  rw [compl_sup, sdiff_eq]

/-- Adding an edge keeps connectivity. -/
theorem connected_sup_edge {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    (G ⊔ SimpleGraph.edge u v).Connected :=
  hG.mono le_sup_left

variable [DecidableRel G.Adj]

/-- Lemma M, first half: `γ₂((G + uv)ᶜ) ≥ γ₂(Gᶜ)`. Holds for every `u, v`
(the non-edge hypothesis is not needed). -/
theorem gamma2_compl_le_sup_edge (u v : V)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    gamma2 Gᶜ ≤ gamma2 (G ⊔ SimpleGraph.edge u v)ᶜ :=
  gamma2_compl_le_of_le le_sup_left

/-- Lemma M, second half: `lm((G + uv)ᶜ) ≤ lm(Gᶜ)`. Holds for every `u, v`. -/
theorem lowerMedian_compl_sup_edge_le (u v : V)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    lowerMedian (G ⊔ SimpleGraph.edge u v)ᶜ ≤ lowerMedian Gᶜ :=
  lowerMedian_compl_le_of_le le_sup_left

/-- Lemma M (as in the proof): for a non-edge `e = uv` of `G`,
`σ(G + e) ≥ σ(G)` with `σ(G) = γ₂(Gᶜ) - lm(Gᶜ) - 2` (over `ℤ`).
The hypotheses `u ≠ v` and `¬ G.Adj u v` are recorded for fidelity; they are not used. -/
theorem lemmaM {u v : V} (_huv : u ≠ v) (_hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj] :
    (gamma2 Gᶜ : ℤ) - lowerMedian Gᶜ - 2 ≤
      (gamma2 (G ⊔ SimpleGraph.edge u v)ᶜ : ℤ) - lowerMedian (G ⊔ SimpleGraph.edge u v)ᶜ - 2 :=
  slack_le_of_le le_sup_left

/-- Lemma M, hypothesis form for one added edge. -/
theorem hyp_sup_edge (u v : V) [DecidableRel (G ⊔ SimpleGraph.edge u v).Adj]
    (hyp : lowerMedian Gᶜ + 2 ≤ gamma2 Gᶜ) :
    lowerMedian (G ⊔ SimpleGraph.edge u v)ᶜ + 2 ≤ gamma2 (G ⊔ SimpleGraph.edge u v)ᶜ :=
  hyp_of_le le_sup_left hyp

end AddEdge

end W213

/-! From `LeanWowii/W213/Main.lean`, lines 22-75. -/

namespace W213

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete graph on a nonempty vertex set has a Hamiltonian path. -/
theorem traceable_top [Nonempty V] : Traceable (⊤ : SimpleGraph V) := by
  rw [traceable_iff_exists_isHamList]
  refine ⟨Finset.univ.toList, ?_, Finset.nodup_toList _, fun x => by simp, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [Finset.length_toList, List.length_nil, Finset.card_univ] at this
    exact Fintype.card_ne_zero this
  · exact (Finset.nodup_toList _).isChain.imp (fun _ _ h => (SimpleGraph.top_adj _ _).mpr h)

/-- A non-traceable graph `G'` that is maximal among non-traceable graphs: adding any non-edge
makes it traceable. -/
theorem traceable_sup_edge_of_maximal {G' : SimpleGraph V}
    (hmax : Maximal (fun H : SimpleGraph V => ¬ Traceable H) G') :
    ∀ a b, a ≠ b → ¬ G'.Adj a b → Traceable (G' ⊔ SimpleGraph.edge a b) := by
  intro a b hab hna
  by_contra hnt
  have hle : G' ⊔ SimpleGraph.edge a b ≤ G' := hmax.2 hnt le_sup_left
  apply hna
  apply hle
  exact Or.inr ((SimpleGraph.edge_adj a b a b).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)

/-- **Conjecture 213**, for one vertex type. -/
theorem conjecture213 (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hn : 1 < Fintype.card V) (hyp : lowerMedian Gᶜ + 2 ≤ gamma2 Gᶜ) : Traceable G := by
  classical
  by_contra hnt
  obtain ⟨G', hGG', hmax⟩ :=
    (Set.toFinite {H : SimpleGraph V | ¬ Traceable H}).exists_le_maximal (a := G) hnt
  have hnt' : ¬ Traceable G' := hmax.1
  have hcl : IsClosedGraph G' :=
    isClosedGraph_of_maximal_nontraceable hnt' (traceable_sup_edge_of_maximal hmax)
  have hc' : G'.Connected := hc.mono hGG'
  have hne : G' ≠ ⊤ := by
    rintro rfl
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact hnt' traceable_top
  exact corollary2 hcl hc' hne (hyp_of_le hGG' hyp)

/-- **Conjecture 213** in the form stated in `Defs.lean`. -/
theorem conjecture213Statement : Conjecture213Statement.{u} := by
  intro V _ _ G _ hc hn hyp
  exact conjecture213 G hc hn hyp

end W213

end Palomar213

/-! ## 3. Bridge lemmas, for every finite graph -/

namespace Palomar213

/-- The path on three vertices, `0 - 1 - 2`, as in the sanity checks of the Formal Conjectures
file. -/
abbrev path3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j => j.val = i.val + 1

end Palomar213

namespace WrittenOnTheWallII.GraphConjecture213

open SimpleGraph

section Bridge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Challenge's 2-domination is `W213.IsTwoDominating`: the two bodies differ only by an
η-expansion and by the binder notation `∀ v ∉ D`. -/
theorem isTwoDominating_iff (D : Finset V) :
    IsTwoDominating G D ↔ Palomar213.W213.IsTwoDominating G D :=
  Iff.rfl

/-- Bridge 1: the Challenge's `twoDominationNumber` (an infimum) is `W213.gamma2`
(a `Nat.find`). -/
theorem twoDominationNumber_eq_gamma2 :
    twoDominationNumber G = Palomar213.W213.gamma2 G := by
  have hne : {n | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = n}.Nonempty :=
    ⟨_, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, rfl⟩
  apply le_antisymm
  · obtain ⟨D, hD, hc⟩ := Palomar213.W213.gamma2_spec G
    exact Nat.sInf_le ⟨D, hD, hc⟩
  · obtain ⟨D, hD, hc⟩ := Nat.sInf_mem hne
    exact (Palomar213.W213.gamma2_le G hD).trans_eq hc

omit [Fintype V] [DecidableRel G.Adj] in
/-- Bridge 2: the Challenge's Hamiltonian path is `W213.Traceable`. Neither uses `Fintype V`:
Mathlib's `Walk.IsHamiltonian` asks that every vertex occur exactly once in the support. -/
theorem hamiltonianPath_iff_traceable :
    (∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) ↔ Palomar213.W213.Traceable G :=
  Iff.rfl

/-- Bridge 3: the Challenge's `sortedDegrees` is `W213.sortedValues` of the degrees. -/
theorem sortedDegrees_eq_sortedValues :
    sortedDegrees G = Palomar213.W213.sortedValues (fun v => G.degree v) :=
  rfl

/-- Bridge 3: the Challenge's `lowerMedianDegree`, the middle term $d_{\lceil n/2 \rceil}$, is
`W213.lowerMedian`, for every finite graph. Both are the entry at index `(n + 1) / 2 - 1`
(counted from `0`) of the same sorted list, so the equality holds by definition. -/
theorem lowerMedianDegree_eq_lowerMedian :
    lowerMedianDegree G = Palomar213.W213.lowerMedian G :=
  rfl

/-- Bridge 3: for even $n$ the Challenge's `lowerMedianDegreeLiteral`, $d_{n/2}$, is
`W213.lowerMedian`, $d_{\lceil n/2 \rceil}$. -/
theorem lowerMedianDegreeLiteral_eq_lowerMedian_of_even (h : Fintype.card V % 2 = 0) :
    lowerMedianDegreeLiteral G = Palomar213.W213.lowerMedian G := by
  have h1 : (Fintype.card V + 1) / 2 - 1 = Fintype.card V / 2 - 1 := by omega
  unfold lowerMedianDegreeLiteral
  split
  · omega
  · rw [sortedDegree, Palomar213.W213.lowerMedian, Palomar213.W213.lowerMedianOf,
      sortedDegrees_eq_sortedValues, h1]

/-- Bridge 3: for odd $n$ the Challenge's `lowerMedianDegreeLiteral` is $d_{(n+1)/2+1}$, the
entry at index $(n+1)/2$ (counted from `0`) of the same sorted list. -/
theorem lowerMedianDegreeLiteral_eq_of_odd (h : Fintype.card V % 2 = 1) :
    lowerMedianDegreeLiteral G =
      (Palomar213.W213.sortedValues (fun v => G.degree v)).getD ((Fintype.card V + 1) / 2) 0 := by
  unfold lowerMedianDegreeLiteral
  split
  · rw [sortedDegree, sortedDegrees_eq_sortedValues, Nat.add_sub_cancel]
  · omega

/-- Bridge 3: `W213.lowerMedian` is at most the Challenge's `lowerMedianDegreeLiteral`, for every
finite graph. For $n = 1$ both are `0`. -/
theorem lowerMedian_le_lowerMedianDegreeLiteral :
    Palomar213.W213.lowerMedian G ≤ lowerMedianDegreeLiteral G := by
  rcases Nat.even_or_odd (Fintype.card V) with he | ho
  · rw [lowerMedianDegreeLiteral_eq_lowerMedian_of_even G (Nat.even_iff.mp he)]
  · have hodd := Nat.odd_iff.mp ho
    rw [lowerMedianDegreeLiteral_eq_of_odd G hodd]
    have hlen := Palomar213.W213.length_sortedValues (fun v => G.degree v)
    have hs := Palomar213.W213.sortedValues_pairwise (fun v => G.degree v)
    obtain ⟨hk, heq⟩ :=
      Palomar213.W213.lowerMedianOf_eq_getElem (fun v => G.degree v) (by omega)
    rw [Palomar213.W213.lowerMedian, heq]
    by_cases hlt : (Fintype.card V + 1) / 2 < Fintype.card V
    · have hlt' : (Fintype.card V + 1) / 2 < (Palomar213.W213.sortedValues
          (fun v => G.degree v)).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact Palomar213.W213.sorted_le_getElem hs hk hlt' (by omega)
    · -- `n = 1`: the only vertex has degree `0`.
      obtain ⟨v, hv⟩ :=
        Palomar213.W213.exists_eq_lowerMedianOf (fun v => G.degree v) (by omega)
      have hdeg := G.degree_lt_card_verts v
      rw [heq] at hv
      omega

/-- Bridge 3: the Challenge's `lowerMedianDegree` (the middle term) is at most its
`lowerMedianDegreeLiteral` (the term definition 68 names), for every finite graph. -/
theorem lowerMedianDegree_le_lowerMedianDegreeLiteral :
    lowerMedianDegree G ≤ lowerMedianDegreeLiteral G :=
  (lowerMedianDegree_eq_lowerMedian G).trans_le (lowerMedian_le_lowerMedianDegreeLiteral G)

/-- The inequality `lowerMedianDegree G ≤ lowerMedianDegreeLiteral G` can be strict for odd $n$:
on the path with three vertices (degrees `1, 1, 2`) the middle term is $d_2 = 1$, while the
literal reading gives $d_3 = 2$. -/
theorem lowerMedianDegree_path3 :
    lowerMedianDegree Palomar213.path3 = 1 ∧ lowerMedianDegreeLiteral Palomar213.path3 = 2 := by
  have h : sortedDegrees Palomar213.path3 = [1, 1, 2] :=
    List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)
      (Multiset.coe_eq_coe.mp (by rw [sortedDegrees, Multiset.sort_eq]; decide))
  simp only [lowerMedianDegree, lowerMedianDegreeLiteral, sortedDegree, h]
  decide

end Bridge

/-- Bridge 4: the Challenge's statement `conjecture213`, quantified over all graphs in a
universe, is equivalent to `W213.Conjecture213Statement`. Both directions are translations of
definitions by bridges 1 to 3; the statements differ only in the order of `2 + ·` and in the
definitions of the 2-domination number and of a Hamiltonian path, which bridges 1 and 2 match.
It is not a definitional equivalence, because `twoDominationNumber` (an infimum) and
`W213.gamma2` (a `Nat.find`) are equal only by a proof. -/
theorem statement_iff_conjecture213Statement.{u} :
    (∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card V →
        2 + lowerMedianDegree Gᶜ ≤ twoDominationNumber Gᶜ →
          ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) ↔
      Palomar213.W213.Conjecture213Statement.{u} := by
  constructor
  · intro h V _ _ G _ hG hn hyp
    refine h V G hG hn ?_
    rw [twoDominationNumber_eq_gamma2 Gᶜ, lowerMedianDegree_eq_lowerMedian Gᶜ]
    omega
  · intro h V _ _ G _ hG hn hyp
    refine h V G hG hn ?_
    rw [← twoDominationNumber_eq_gamma2 Gᶜ, ← lowerMedianDegree_eq_lowerMedian Gᶜ]
    omega

/-! ## 4. The theorems -/

/-- WOWII Conjecture 213, as stated in `Challenge.lean`. The proof is the authors'
`W213.conjecture213`; the bridges turn the Challenge's hypothesis into its hypothesis and its
conclusion `W213.Traceable G` into the Challenge's conclusion. -/
theorem conjecture213 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 1 < Fintype.card V)
    (h : 2 + lowerMedianDegree Gᶜ ≤ twoDominationNumber Gᶜ) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  (hamiltonianPath_iff_traceable G).mpr <|
    Palomar213.W213.conjecture213 G hG hn <| by
      rw [← twoDominationNumber_eq_gamma2 Gᶜ, ← lowerMedianDegree_eq_lowerMedian Gᶜ]
      omega

/-- WOWII Conjecture 213 with the literal reading of definition 68, as stated in
`Challenge.lean`. It follows from `conjecture213`, because `lowerMedianDegree` is at most
`lowerMedianDegreeLiteral`, so the hypothesis here is the stronger one. -/
theorem conjecture213.variants.literal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 1 < Fintype.card V)
    (h : 2 + lowerMedianDegreeLiteral Gᶜ ≤ twoDominationNumber Gᶜ) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  conjecture213 G hG hn ((Nat.add_le_add_left
    (lowerMedianDegree_le_lowerMedianDegreeLiteral Gᶜ) 2).trans h)

end WrittenOnTheWallII.GraphConjecture213
