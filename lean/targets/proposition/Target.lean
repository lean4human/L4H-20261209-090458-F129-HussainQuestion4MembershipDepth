import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic

universe u

/-- The subtree after the deterministic tree's unique unlabelled root edge. -/
inductive HussainQ4.DeterministicTree (A : Type u) (n : Nat)
  | terminal (label : Bool)
  | query (coordinate : Fin n) (letters : Set A) (present : letters.Nonempty)
      (next : letters → DeterministicTree A n)

/-- A complete deterministic path records each query and its answer. -/
inductive HussainQ4.DeterministicPath {A : Type u} {n : Nat} :
    DeterministicTree A n → List (Fin n × A) → Bool → Prop
  | terminal (label : Bool) : DeterministicPath (.terminal label) [] label
  | step {i : Fin n} {letters : Set A} {present : letters.Nonempty}
      {next : letters → DeterministicTree A n} {path : List (Fin n × A)} {label : Bool}
      (answer : letters) (tail : DeterministicPath (next answer) path label) :
      DeterministicPath (.query i letters present next) ((i, answer.val) :: path) label

/-- The subtree after one unlabelled root edge of an arbitrary tree.
The branch index permits multiple outgoing edges with the same letter. -/
inductive HussainQ4.ArbitraryBranch (A : Type u) (n : Nat)
  | terminal (label : Bool)
  | query (coordinate : Fin n) (extra : Nat) (letter : Fin (extra + 1) → A)
      (next : Fin (extra + 1) → ArbitraryBranch A n)

/-- A complete path below a chosen arbitrary root edge. -/
inductive HussainQ4.ArbitraryPath {A : Type u} {n : Nat} :
    ArbitraryBranch A n → List (Fin n × A) → Bool → Prop
  | terminal (label : Bool) : ArbitraryPath (.terminal label) [] label
  | step {i : Fin n} {extra : Nat} {letter : Fin (extra + 1) → A}
      {next : Fin (extra + 1) → ArbitraryBranch A n} {path : List (Fin n × A)}
      {label : Bool} (branch : Fin (extra + 1)) (tail : ArbitraryPath (next branch) path label) :
      ArbitraryPath (.query i extra letter next) ((i, letter branch) :: path) label

def HussainQ4.Compatible {A : Type u} {n : Nat}
    (w : Fin n → A) (path : List (Fin n × A)) : Prop :=
  ∀ edge ∈ path, w edge.1 = edge.2

def HussainQ4.DeterministicAtDepth {A : Type u} {n : Nat}
    (f : (Fin n → A) → Bool) (d : Nat) : Prop :=
  ∃ tree : DeterministicTree A n,
    (∀ ⦃path label⦄, DeterministicPath tree path label → path.length ≤ d) ∧
    (∀ w, ∃ path label, DeterministicPath tree path label ∧ Compatible w path) ∧
    ∀ w path label, DeterministicPath tree path label → Compatible w path → label = f w

def HussainQ4.ArbitraryAtDepth {A : Type u} {n : Nat}
    (f : (Fin n → A) → Bool) (d : Nat) : Prop :=
  ∃ (roots : Nat) (trees : Fin roots → ArbitraryBranch A n),
    (∀ root path label, ArbitraryPath (trees root) path label → path.length ≤ d) ∧
    (∀ w, ∃ root path label, ArbitraryPath (trees root) path label ∧ Compatible w path) ∧
    ∀ w root path label, ArbitraryPath (trees root) path label → Compatible w path → label = f w

def HussainQ4.SubwordClosed {A : Type u} (L : Set (List A)) : Prop :=
  ∀ ⦃small large⦄, List.Sublist small large → large ∈ L → small ∈ L

noncomputable def HussainQ4.membership {A : Type u} {n : Nat}
    (L : Set (List A)) (w : Fin n → A) : Bool :=
  @decide (List.ofFn w ∈ L) (Classical.propDecidable _)

/-- Hussain, arXiv:2611.27454v1, §6, Question 4. The two least feasible depths coincide. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type) [Fintype A], 2 ≤ Fintype.card A →
    ∀ (L : Set (List A)) (n : Nat), 1 ≤ n → HussainQ4.SubwordClosed L →
    ∃ d : Nat,
      HussainQ4.DeterministicAtDepth (HussainQ4.membership (n := n) L) d ∧
      HussainQ4.ArbitraryAtDepth (HussainQ4.membership (n := n) L) d ∧
      ∀ e < d,
        ¬ HussainQ4.DeterministicAtDepth (HussainQ4.membership (n := n) L) e ∧
        ¬ HussainQ4.ArbitraryAtDepth (HussainQ4.membership (n := n) L) e
