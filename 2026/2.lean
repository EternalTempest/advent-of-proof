  /--
Show that alternating sums of sublists over all sublists
only depend on L[0] for a list L
-/

-- Constructing all sublists
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

-- Alternating sums over lists
def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

-- Lemma from mathlib
theorem add_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  simp only [Int.add_left_comm, Int.add_assoc]

-- len(subsets) = 2^|xs|
theorem subs_length {α : Type} (xs : List α) :
    (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subs]
    rw [List.length_append, List.length_map]
    rw [ih]
    rw [List.length_cons]
    rw [Nat.pow_succ, Nat.mul_two]


-- Challenges

-- Turns out these weren't needed
-- theorem subs_eq_foldr (xs: List α): subs xs = xs.foldr (fun y ys => ys ++ ys.map (y :: ·)) [[]] :=
--   match xs with
--   | [] => rfl
--   | (y :: ys) => by simp [subs, subs_eq_foldr]

-- theorem cons_altSum (x: Int) (xs: List Int): (altSum ∘ (List.cons x)) xs = altSum (x :: xs) := by
--   rfl


-- theorem sum_map_altSum_concat (yss xss: List (List Int)): (List.map altSum (yss ++ xss)).sum - (List.map altSum (yss)).sum = (List.map altSum (xss)).sum := by
--   simp
--   omega



theorem sum_map_altSum_cons (x: Int) (xss: List (List Int)): (List.map (altSum ∘ (x :: ·)) xss).sum = x * xss.length - (List.map altSum xss).sum :=
  match xss with
  | [] => by simp
  | (ys :: yss) => by
    simp [sum_map_altSum_cons, altSum, Int.mul_add]
    omega


-- The sum of alternating sums of x ∷ xs only depends on x
theorem altSum_subs (x : Int) (xs : List Int) :
    ((subs (x :: xs)).map altSum).sum = x * 2 ^ xs.length := by
    rw [subs, List.map_append, List.sum_append]
    simp [sum_map_altSum_cons, subs_length]
    omega
    -- induction xs generalizing x
    -- case nil => simp [subs, altSum]
    -- case cons y ys ih =>
    --   rw [subs, List.map_append, List.sum_append, ih, subs]
    --   simp
    --   conv =>
    --     congr
    --     . congr
    --       . skip
    --       . congr
    --         . rw [sum_map_altSum_cons]
    --         . change (List.map ((altSum ∘ (fun x_1 => x :: x_1)) ∘ fun x => y :: x) (subs ys)).sum
    --           rw [← List.map_map, sum_map_altSum_cons]
    --           simp [sum_map_altSum_cons]
    --   simp [subs_length, Int.pow_succ, Int.mul_comm, Int.two_mul, Int.mul_add]
    --   omega
