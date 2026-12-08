import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-- A zero row is omitted, and a positive row contributes one occurrence. -/
def LyudogovskiyFirstOccurrence.part (k : ℕ) : Multiset ℕ :=
  if k = 0 then 0 else {k}

/-- A transfer between two distinct part occurrences, allowing a virtual zero recipient. -/
def LyudogovskiyFirstOccurrence.unitTransfer {n : ℕ} (p q : Nat.Partition n) : Prop :=
  p ≠ q ∧ ∃ (s : Multiset ℕ) (a b : ℕ),
    p.parts = {a + 1} + LyudogovskiyFirstOccurrence.part b + s ∧
    q.parts = LyudogovskiyFirstOccurrence.part a + {b + 1} + s

/-- The partition graph on all integer partitions of n. -/
def LyudogovskiyFirstOccurrence.graph (n : ℕ) : SimpleGraph (Nat.Partition n) where
  Adj := LyudogovskiyFirstOccurrence.unitTransfer
  symm := by
    constructor
    intro p q h
    obtain ⟨hne, s, a, b, hp, hq⟩ := h
    refine ⟨hne.symm, s, b, a, ?_, ?_⟩
    · simpa [add_comm, add_left_comm, add_assoc] using hq
    · simpa [add_comm, add_left_comm, add_assoc] using hp
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All finite cliques. -/
noncomputable def LyudogovskiyFirstOccurrence.cliques (n : ℕ) :
    Finset (Finset (Nat.Partition n)) := by
  classical
  exact Finset.univ.powerset.filter
    (fun s => (LyudogovskiyFirstOccurrence.graph n).IsClique (s : Set (Nat.Partition n)))

/-- Largest dimension of a clique containing p (cardinality minus one). -/
noncomputable def LyudogovskiyFirstOccurrence.localDimension {n : ℕ}
    (p : Nat.Partition n) : ℕ :=
  ((LyudogovskiyFirstOccurrence.cliques n).filter (p ∈ ·)).sup (fun s => s.card - 1)

/-- The exact local-dimension layer. -/
noncomputable def LyudogovskiyFirstOccurrence.layer (r n : ℕ) :
    Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p => LyudogovskiyFirstOccurrence.localDimension p = r)

/-- The least positive n with a nonempty exact layer (Nat.sInf is zero for an empty set). -/
noncomputable def LyudogovskiyFirstOccurrence.threshold (r : ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ (LyudogovskiyFirstOccurrence.layer r n).Nonempty}

def LyudogovskiyFirstOccurrence.triangular (r : ℕ) : ℕ := r * (r + 1) / 2

/-- The staircase (r,r-1,...,1) as a finite Young diagram, in zero-based coordinates. -/
def LyudogovskiyFirstOccurrence.staircase (r : ℕ) : YoungDiagram where
  cells := ((Finset.range r).product (Finset.range r)).filter (fun c => c.1 + c.2 < r)
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ hxy hy
    have hy' := Finset.mem_filter.mp hy
    have hij := Finset.mem_product.mp hy'.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (lt_of_le_of_lt hxy.1 (Finset.mem_range.mp hij.1))
    · exact Finset.mem_range.mpr (lt_of_le_of_lt hxy.2 (Finset.mem_range.mp hij.2))
    · exact lt_of_le_of_lt (Nat.add_le_add hxy.1 hxy.2) hy'.2

/-- All genuine one-cell Young extensions of the staircase among partitions of n. -/
noncomputable def LyudogovskiyFirstOccurrence.firstFamily (r n : ℕ) :
    Finset (Nat.Partition n) :=
  Finset.univ.filter (fun p =>
    (LyudogovskiyFirstOccurrence.staircase r).cells ⊆ (YoungDiagram.ofPartition p).cells ∧
    ((YoungDiagram.ofPartition p).cells \ (LyudogovskiyFirstOccurrence.staircase r).cells).card = 1)

/-- Lyudogovskiy, arXiv:2603.23228v1, Conjecture 5.2 and Problem 6.2. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    LyudogovskiyFirstOccurrence.layer r (LyudogovskiyFirstOccurrence.threshold r) =
      LyudogovskiyFirstOccurrence.firstFamily r (LyudogovskiyFirstOccurrence.threshold r) ∧
    LyudogovskiyFirstOccurrence.layer r (LyudogovskiyFirstOccurrence.triangular r + 1) =
      LyudogovskiyFirstOccurrence.firstFamily r (LyudogovskiyFirstOccurrence.triangular r + 1) ∧
    (LyudogovskiyFirstOccurrence.firstFamily r (LyudogovskiyFirstOccurrence.threshold r)).card = r + 1
