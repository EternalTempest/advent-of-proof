inductive Alphabet : Type where
  | star : Alphabet
  | P : Alphabet
  | Q : Alphabet
  deriving DecidableEq, Repr

open Alphabet

inductive StarOnly : List Alphabet → Prop where
  | base : StarOnly []
  | cons (z : List Alphabet) : StarOnly z → StarOnly (z ++ [star])

inductive Theorem : List Alphabet → Type where
  | Axiom {z : List Alphabet} :
      StarOnly z → Theorem (z ++ P :: Q :: z)
  | Production {x y z s : List Alphabet} : StarOnly x → StarOnly y → StarOnly z →
      Theorem s → s = x ++ P :: (y ++ Q :: z) →
      Theorem (x ++ P :: (y ++ star :: Q :: (z ++ [star])))


def f (m n: Nat): Nat := m + n

inductive Model : Nat × Nat × Nat → Type where
  | pqpred {m n : Nat} : Model (m, n, f m n)

def count_prefix_stars (s: List Alphabet): Nat :=
  match s with
  | [] | .P :: _ | .Q :: _ => 0
  | .star :: as => 1 + count_prefix_stars as


def fwd {s : List Alphabet} (h : Theorem s) : Σ m : Nat × Nat × Nat, Model m :=
  match _ : h with
  | @Theorem.Axiom x so_x =>
       ⟨(x.length, 0, x.length), .pqpred⟩
  | @Theorem.Production x y _ _ _ _ _ _ _ =>
      ⟨(x.length, y.length + 1, x.length + y.length + 1), .pqpred⟩




theorem replicate_staronly (n: Nat): StarOnly (List.replicate n star) :=
  match n with
  | .zero => by simp; exact .base
  | .succ m => by simp [List.replicate_succ']; exact .cons _ (replicate_staronly m)

theorem staronly_replicate {x: List Alphabet} (h: StarOnly x): x = List.replicate x.length star := by
  induction h with
  | base => simp
  | cons z a ih =>
      simp
      rw [ih, ← List.replicate_succ', ←ih]

theorem model_sum_eq (h: Model (m, n, o)) : o = f m n := by cases h; rfl

theorem staronly_pref_eq (h: xs ++ A :: ys = xs' ++ A :: zs) (so: StarOnly xs) (so': StarOnly xs') (a_neq: A ≠ star):
  xs = xs' ∧ ys = zs := by
    have h1 := staronly_replicate so
    have h2 := staronly_replicate so'
    rcases Nat.lt_trichotomy xs.length xs'.length with h_lt | h_eq | h_gt
    . let d := xs'.length - xs.length
      have h2' : xs' = List.replicate xs.length star ++ List.replicate d star := by
        simp [d, Nat.le_of_lt h_lt]; exact h2
      rw [h1, h2', ← h1] at h
      simp at h
      rw [show d = d - 1 + 1 by omega, List.replicate_succ] at h
      injection h
      contradiction
    . rw [h1, h2]
      have h' : xs = xs' := by rw [h1, h2]; simp; exact h_eq
      simp [h'] at h
      simp
      exact ⟨h_eq, h⟩
    . let d := xs.length - xs'.length
      have h1' : xs = List.replicate xs'.length star ++ List.replicate d star := by
        simp [d, Nat.le_of_lt h_gt]; exact h1
      rw [h2, h1', ← h2] at h
      simp at h
      rw [show d = d - 1 + 1 by omega, List.replicate_succ] at h
      injection h with head_eq tail_eq
      subst head_eq
      contradiction



structure ModelTheorem (m n: Nat) where
  x : List Alphabet
  y : List Alphabet
  s: List Alphabet
  s_eq: s = (x ++ P :: (y ++ Q :: (x ++ y)))
  xl_eq : m = x.length
  yl_eq : n = y.length
  thm : Theorem s
  model : Model (m, n, f m n)
  so_x : StarOnly x
  so_y : StarOnly y
  so_xy : StarOnly (x ++ y)

def bwd' {m n o : Nat} (model : Model (m, n, o)) : ModelTheorem m n :=
  match n with
  | .zero => by
      have o_eq := model_sum_eq model
      subst o_eq
      let x := List.replicate o star
      have h : x.length = o := List.length_replicate
      exact ⟨x, [], x ++ P :: Q :: x, by simp, h.symm, by simp, Theorem.Axiom (replicate_staronly o), model,
        replicate_staronly o, .base, by simp; exact replicate_staronly o⟩
  | .succ n' => by
      have model'': Model (m, n', f m n') := Model.pqpred
      obtain ⟨x, y, s, s_eq, xl_eq, yl_eq, thm, model', sx, sy, sxy⟩ := bwd' model''
      have thm' := Theorem.Production sx sy sxy thm s_eq
      have sxys := StarOnly.cons (x ++ y) sxy
      exact ⟨x, y ++ [star], (x ++ P :: (y ++ [star] ++ Q :: (x ++ (y ++ [star])))), by simp, xl_eq, by simp; exact yl_eq,
        by simp at thm'; simp; exact thm', by simp; exact .pqpred, sx, StarOnly.cons y sy, by simp at sxys; exact sxys⟩


-- theorem replicate_thm (h: Theorem s): s


def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s := by
  obtain ⟨x, y, s, s_eq, xl_eq, yl_eq, thm, model', sx, sy, sxy⟩ := bwd' model
  exact ⟨s, thm⟩


-- def bwd {m n o : Nat} (model : Model (m, n, o)) : Σ s : List Alphabet, Theorem s := by
--   have o_eq := model_sum_eq model
--   subst o_eq
--   cases n with
--   | zero =>
--       let x := List.replicate m star
--       exact ⟨x ++ P :: Q :: x, by exact Theorem.Axiom (replicate_staronly m)⟩
--   | succ n' =>
--       obtain ⟨s, thm⟩ := bwd (@.pqpred m n')
--       cases thm': thm with
--       | @Axiom z so_z =>
--           let thm'' := Theorem.Production (so_z) (.base) (so_z) thm rfl
--           exact ⟨(z ++ P :: ([] ++ star :: Q :: (z ++ [star]))), thm''⟩
--       | @Production x y z s sx sy sz thm'' s_eq =>
--           let thm2 := Theorem.Production sx (.cons y sy) (.cons z sz) thm (by simp)
--           exact ⟨(x ++ P :: (y ++ [star] ++ star :: Q :: (z ++ [star] ++ [star]))), thm2⟩


def isomorphism : (a b c : Nat) → (p : Model (a, b, c)) →
    Σ' s : List Alphabet, Σ' p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) := by
  intro a b c
  intro p
  exists (bwd p).1
  exists (bwd p).2
  have c_eq := model_sum_eq p
  subst c_eq
  simp [bwd]
  obtain ⟨x, y, s, s_eq, xl_eq, yl_eq, thm, model', sx, sy, sxy⟩ := bwd' p
  -- obtain ⟨s, thm⟩ := bwd p
  simp
  fun_cases fwd with
  | case1 x' sx' =>
      simp
      obtain ⟨x_eq, s_eq⟩ := staronly_pref_eq s_eq sx' sx (show P ≠ star by simp)
      subst x_eq
      rw [← List.nil_append (Q :: x')] at s_eq
      obtain ⟨y_eq, s_eq⟩ := staronly_pref_eq s_eq (.base) sy (show Q ≠ star by simp)
      subst y_eq
      simp at yl_eq
      exact ⟨xl_eq.symm, yl_eq.symm, by simp [f, xl_eq, yl_eq]⟩
  | case2 x' y' _ sx' sy' _ _ =>
      simp
      obtain ⟨x_eq, s_eq⟩ := staronly_pref_eq s_eq sx' sx (show P ≠ star by simp)
      subst x_eq
      rw [← List.singleton_append, ← List.append_assoc] at s_eq
      obtain ⟨y_eq, s_eq⟩ := staronly_pref_eq s_eq (.cons y' sy') sy (show Q ≠ star by simp)
      subst y_eq
      simp at yl_eq
      exact ⟨xl_eq.symm, yl_eq.symm, by simp [f, xl_eq, yl_eq]; omega⟩


-- Given: restates `isomorphism`, so that it can be checked
theorem isomorphism_holds (a b c : Nat) (p : Model (a, b, c)) :
    ∃ s, ∃ p2 : Theorem s, (bwd p).1 = s ∧ (fwd p2).1 = (a, b, c) :=
  let ⟨s, p2, h⟩ := isomorphism a b c p
  ⟨s, p2, h⟩
