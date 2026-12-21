-- Semiring definitions

class Operations (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  mul  : R → R → R

notation "𝟘" => Operations.zero
notation "𝟙" => Operations.one
infixl:65 " ⊞ " => Operations.add
infixl:70 " ⊠ " => Operations.mul

class Semiring (R : Type) extends Operations R where
  add_assoc : ∀ a b c : R, (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c)
  add_comm  : ∀ a b : R, a ⊞ b = b ⊞ a
  zero_add  : ∀ a : R, 𝟘 ⊞ a = a
  mul_assoc : ∀ a b c : R, (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c)
  one_mul   : ∀ a : R, 𝟙 ⊠ a = a
  mul_one   : ∀ a : R, a ⊠ 𝟙 = a
  zero_mul  : ∀ a : R, 𝟘 ⊠ a = 𝟘
  mul_zero  : ∀ a : R, a ⊠ 𝟘 = 𝟘
  mul_add   : ∀ a b c : R, a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c)
  add_mul   : ∀ a b c : R, (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c)

open Semiring

-- Natural numbers
instance : Semiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul

variable {R : Type} [Semiring R]

-- Sum of list of weights
def lsum : List R → R
  | []      => 𝟘
  | x :: xs => x ⊞ lsum xs

-- On a turn, you can take one step or two
inductive Move : Type where
  | one_step  : Move
  | two_step : Move

-- Weights for each of the jumps
structure Weights (R : Type) where
  one_step  : Nat → R
  two_step : Nat → R


def weight (W : Weights R) : Nat → List Move → R
  | _, [] => 𝟙
  | i, .one_step :: ms => W.one_step i ⊠ weight W (i + 1) ms
  | i, .two_step :: ms => W.two_step i ⊠ weight W (i + 2) ms


-- Brute forcing ways to climb n steps
def climbs : Nat → List (List Move)
  | 0 => [[]]
  | 1 => [[.one_step]]
  | n + 2 => ((climbs (n + 1)).map (.one_step :: ·))
                  ++ ((climbs n).map (.two_step :: ·))

-- `dp W n i` is the total weight of all the ways to climb n steps, starting from step i.
def dp (W : Weights R) : Nat → Nat → R
  | 0, _ => 𝟙
  | 1, i => W.one_step i
  | n + 2, i => (W.one_step i ⊠ dp W (n + 1) (i + 1)) ⊞ (W.two_step i ⊠ dp W n (i + 2))


def ones : Weights Nat := ⟨fun _ => 1, fun _ => 1⟩


-- Challenge

theorem lsum_append (xs ys: List R): lsum (xs ++ ys) = lsum xs ⊞ lsum ys := by
  induction xs with
  | nil => simp [lsum, Semiring.zero_add]
  | cons z zs ih => simp [lsum, ih, Semiring.add_assoc]


theorem lsum_weight_cons_one_step (W: Weights R) (i: Nat) (xs: List (List Move)):
  lsum (List.map (weight W i ∘ fun x => Move.one_step :: x) xs) = W.one_step i ⊠ lsum (List.map (weight W (i+1)) xs) := by
  induction xs with
  | nil => simp [lsum, Semiring.mul_zero]
  | cons y ys ih => simp [lsum, weight, ih, Semiring.mul_add]

theorem lsum_weight_cons_two_step (W: Weights R) (i: Nat) (xs: List (List Move)):
  lsum (List.map (weight W i ∘ fun x => Move.two_step :: x) xs) = W.two_step i ⊠ lsum (List.map (weight W (i+2)) xs) := by
  induction xs with
  | nil => simp [lsum, Semiring.mul_zero]
  | cons y ys ih => simp [lsum, weight, ih, Semiring.mul_add]

-- The DP computes the total weight of all the ways to climb, in every semiring
theorem dp_correct (W : Weights R) : ∀ (n i : Nat),
    dp W n i = lsum ((climbs n).map (weight W i)) := by
    intro n i
    fun_induction dp with
    | case1 i => simp [climbs, lsum, weight]; rw [Semiring.add_comm, Semiring.zero_add]
    | case2 i => simp [climbs, lsum, weight, Semiring.mul_one, Semiring.add_comm, Semiring.zero_add]
    | case3 k i ih1 ih2 =>
        simp [climbs, lsum_append, lsum_weight_cons_one_step, lsum_weight_cons_two_step, ih1, ih2]

theorem weight_ones_eq_const_one (i: Nat): weight ones i = fun _ => 𝟙 := by
  funext xs
  fun_induction weight with
  | case1 => rfl
  | case2 i xs ih | case3 i xs ih => simp [ih]; simp [ones, Semiring.mul_one]; simp [Operations.one]

theorem lsum_weight_ones_eq_one (i: Nat) (xss: List (List Move)): lsum (List.map (weight ones i) (xss)) = xss.length := by
  induction xss with
  | nil => simp [lsum, Operations.zero]
  | cons ys yss ih =>
    simp [lsum, ih]
    simp [weight_ones_eq_const_one, Operations.add, Operations.one]
    omega


--  DP count over possible ways to climb the stairs
-- theorem dp_counts (n i : Nat) : dp ones n i = (climbs n).length := by
--   fun_cases dp with
--   | case1 i => simp [climbs, Operations.one]
--   | case2 i => simp [ones, climbs]
--   | case3 k i =>
--       simp [dp_correct, climbs, lsum_weight_ones_eq_one]
--       simp [ones, Operations.mul, Operations.add]

-- missed the direct application oops
theorem dp_counts (n i : Nat) : dp ones n i = (climbs n).length := by
  simp [dp_correct, lsum_weight_ones_eq_one]
