-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Observer.Budget.HussainMembershipDepth

open D5.S3.Observer.Budget.HussainRecognitionDepth
open D5.S3.Observer.Budget.HussainMembershipDepth

universe u

private theorem deterministicToUpstream {A : Type u} {n : Nat}
    (tree : HussainQ4.DeterministicTree A n) :
    ∃ tree' : SourceTree A (Fin n) Bool, ∀ path label,
      CompletePath tree' path label ↔ HussainQ4.DeterministicPath tree path label := by
  induction tree with
  | terminal label =>
      refine ⟨.terminal label, ?_⟩
      intro path output
      constructor <;> intro complete <;> cases complete <;> exact .terminal _
  | query i letters present next ih =>
      choose next' paths using ih
      refine ⟨.query i letters present next', ?_⟩
      intro path label
      constructor
      · intro complete
        cases complete with
        | step answer tail => exact .step answer ((paths answer _ _).mp tail)
      · intro complete
        cases complete with
        | step answer tail => exact .step answer ((paths answer _ _).mpr tail)

private theorem deterministicFromUpstream {A : Type u} {n : Nat}
    (tree : SourceTree A (Fin n) Bool) :
    ∃ tree' : HussainQ4.DeterministicTree A n, ∀ path label,
      HussainQ4.DeterministicPath tree' path label ↔ CompletePath tree path label := by
  induction tree with
  | terminal label =>
      refine ⟨.terminal label, ?_⟩
      intro path output
      constructor <;> intro complete <;> cases complete <;> exact .terminal _
  | query i letters present next ih =>
      choose next' paths using ih
      refine ⟨.query i letters present next', ?_⟩
      intro path label
      constructor
      · intro complete
        cases complete with
        | step answer tail => exact .step answer ((paths answer _ _).mp tail)
      · intro complete
        cases complete with
        | step answer tail => exact .step answer ((paths answer _ _).mpr tail)

private theorem arbitraryToUpstream {A : Type u} {n : Nat}
    (tree : HussainQ4.ArbitraryBranch A n) :
    ∃ tree' : ArbitraryBranch A (Fin n), ∀ path label,
      ArbitraryPath tree' path label ↔ HussainQ4.ArbitraryPath tree path label := by
  induction tree with
  | terminal label =>
      refine ⟨.terminal label, ?_⟩
      intro path output
      constructor <;> intro complete <;> cases complete <;> exact .terminal _
  | query i extra letter next ih =>
      choose next' paths using ih
      refine ⟨.query i extra letter next', ?_⟩
      intro path label
      constructor
      · intro complete
        cases complete with
        | step branch tail => exact .step branch ((paths branch _ _).mp tail)
      · intro complete
        cases complete with
        | step branch tail => exact .step branch ((paths branch _ _).mpr tail)

private theorem arbitraryFromUpstream {A : Type u} {n : Nat}
    (tree : ArbitraryBranch A (Fin n)) :
    ∃ tree' : HussainQ4.ArbitraryBranch A n, ∀ path label,
      HussainQ4.ArbitraryPath tree' path label ↔ ArbitraryPath tree path label := by
  induction tree with
  | terminal label =>
      refine ⟨.terminal label, ?_⟩
      intro path output
      constructor <;> intro complete <;> cases complete <;> exact .terminal _
  | query i extra letter next ih =>
      choose next' paths using ih
      refine ⟨.query i extra letter next', ?_⟩
      intro path label
      constructor
      · intro complete
        cases complete with
        | step branch tail => exact .step branch ((paths branch _ _).mp tail)
      · intro complete
        cases complete with
        | step branch tail => exact .step branch ((paths branch _ _).mpr tail)

private theorem deterministicAtDepth_iff {A : Type u} {n : Nat}
    (f : (Fin n → A) → Bool) (depth : Nat) :
    HussainQ4.DeterministicAtDepth f depth ↔ DeterministicAtDepth f depth := by
  constructor
  · rintro ⟨tree, bound, covers, sound⟩
    obtain ⟨tree', paths⟩ := deterministicToUpstream tree
    refine ⟨tree', ?_, ?_, ?_⟩
    · intro path label complete
      exact bound ((paths path label).mp complete)
    · intro word _
      obtain ⟨path, label, complete, agrees⟩ := covers word
      exact ⟨path, label, (paths path label).mpr complete, agrees⟩
    · intro word _ path label complete agrees
      exact sound word path label ((paths path label).mp complete) agrees
  · rintro ⟨tree, bound, covers, sound⟩
    obtain ⟨tree', paths⟩ := deterministicFromUpstream tree
    refine ⟨tree', ?_, ?_, ?_⟩
    · intro path label complete
      exact bound ((paths path label).mp complete)
    · intro word
      obtain ⟨path, label, complete, agrees⟩ := covers word (Set.mem_univ word)
      exact ⟨path, label, (paths path label).mpr complete, agrees⟩
    · intro word path label complete agrees
      exact sound word (Set.mem_univ word) path label ((paths path label).mp complete) agrees

private theorem arbitraryAtDepth_iff {A : Type u} {n : Nat}
    (f : (Fin n → A) → Bool) (depth : Nat) :
    HussainQ4.ArbitraryAtDepth f depth ↔ ArbitraryAtDepth f depth := by
  constructor
  · rintro ⟨roots, trees, bound, covers, sound⟩
    choose trees' paths using fun root => arbitraryToUpstream (trees root)
    refine ⟨roots, trees', ?_, ?_, ?_⟩
    · intro root path label complete
      exact bound root path label ((paths root path label).mp complete)
    · intro word
      obtain ⟨root, path, label, complete, agrees⟩ := covers word
      exact ⟨root, path, label, (paths root path label).mpr complete, agrees⟩
    · intro word root path label complete agrees
      exact sound word root path label ((paths root path label).mp complete) agrees
  · rintro ⟨roots, trees, bound, covers, sound⟩
    choose trees' paths using fun root => arbitraryFromUpstream (trees root)
    refine ⟨roots, trees', ?_, ?_, ?_⟩
    · intro root path label complete
      exact bound root path label ((paths root path label).mp complete)
    · intro word
      obtain ⟨root, path, label, complete, agrees⟩ := covers word
      exact ⟨root, path, label, (paths root path label).mpr complete, agrees⟩
    · intro word root path label complete agrees
      exact sound word root path label ((paths root path label).mp complete) agrees

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro universal
  apply D5.S3.Observer.Budget.HussainMembershipDepth.result
  intro A alphabet size L n positive closed
  obtain ⟨depth, det, arb, minimal⟩ := universal A size L n positive closed
  have detDepth : deterministicMembershipDepth L n = depth := by
    unfold deterministicMembershipDepth
    apply (Nat.find_eq_iff _).mpr
    exact ⟨(deterministicAtDepth_iff _ _).mp det, fun e he h =>
      (minimal e he).1 ((deterministicAtDepth_iff _ _).mpr h)⟩
  have arbDepth : arbitraryMembershipDepth L n = depth := by
    unfold arbitraryMembershipDepth
    apply (Nat.find_eq_iff _).mpr
    exact ⟨(arbitraryAtDepth_iff _ _).mp arb, fun e he h =>
      (minimal e he).2 ((arbitraryAtDepth_iff _ _).mpr h)⟩
  exact detDepth.trans arbDepth.symm
