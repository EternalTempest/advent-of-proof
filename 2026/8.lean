-- Show various intuitionistic logic judgements hold in Heyting algebras

-- The operations come first, so that the axioms can be stated with notation
class Operations (A : Type) where
  below   : A → A → Prop
  meet : A → A → A
  join : A → A → A
  bot  : A
  top  : A
  imp  : A → A → A

infix:50  " ⊑ "   => Operations.below
infixr:60 " ⇒ "   => Operations.imp
infixl:65 " ⊔ "   => Operations.join
infixl:70 " ⊓ "   => Operations.meet
notation "⊥"      => Operations.bot
notation "⊤"      => Operations.top

class HeytingAlgebra (A : Type) extends Operations A where
  -- Poset
  below_refl    : ∀ {x : A}, x ⊑ x
  below_antisymm : ∀ {x y : A}, x ⊑ y → y ⊑ x → x = y
  below_trans   : ∀ {x y z : A}, x ⊑ y → y ⊑ z → x ⊑ z

  -- Lattice operations
  meet_lb₁ : ∀ {x y : A}, (x ⊓ y) ⊑ x
  meet_lb₂ : ∀ {x y : A}, (x ⊓ y) ⊑ y
  meet_glb : ∀ {x y z : A}, z ⊑ x → z ⊑ y → z ⊑ (x ⊓ y)

  join_ub₁ : ∀ {x y : A}, x ⊑ (x ⊔ y)
  join_ub₂ : ∀ {x y : A}, y ⊑ (x ⊔ y)
  join_lub : ∀ {x y z : A}, x ⊑ z → y ⊑ z → (x ⊔ y) ⊑ z

  -- Boundedness
  bot_least    : ∀ {x : A}, ⊥ ⊑ x
  top_greatest : ∀ {x : A}, x ⊑ ⊤

  -- Exponentials
  imp_app   : ∀ {x y : A}, ((x ⇒ y) ⊓ x) ⊑ y
  imp_curry : ∀ {z x y : A}, (z ⊓ x) ⊑ y → z ⊑ (x ⇒ y)



-- Challenges

namespace Challenge
open HeytingAlgebra

variable {A : Type} [HeytingAlgebra A]

-- Helper lemma to turn equalities into inequalities
theorem eq_to_below {x y : A} (h : x = y) : x ⊑ y := by
  subst h
  exact below_refl

-- ⊓ is commutative

theorem meet_comm {p q : A} : p ⊓ q = q ⊓ p := below_antisymm (meet_glb meet_lb₂ meet_lb₁) (meet_glb meet_lb₂ meet_lb₁)

-- theorem meet_comm {p q : A} : p ⊓ q = q ⊓ p := by
--   have h : (p ⊓ q) ⊑ (q ⊓ p) := meet_glb meet_lb₂ meet_lb₁
--   have h' : (q ⊓ p) ⊑ (p ⊓ q) := meet_glb meet_lb₂ meet_lb₁
--   exact below_antisymm h h'

theorem meet_assoc {p q r: A} : (p ⊓ q) ⊓ r = p ⊓ (q ⊓ r) := by
  have h1: (p ⊓ q) ⊓ r ⊑ p ⊓ (q ⊓ r) := by
    have h1: (p ⊓ q) ⊓ r ⊑ p := below_trans (meet_lb₁) (meet_lb₁)
    have h2: (p ⊓ q) ⊓ r ⊑ q := below_trans (meet_lb₁) (meet_lb₂)
    have h3: (p ⊓ q) ⊓ r ⊑ r := meet_lb₂
    exact meet_glb h1 (meet_glb h2 h3)
  have h2: p ⊓ (q ⊓ r) ⊑ (p ⊓ q) ⊓ r := by
    have h1: p ⊓ (q ⊓ r) ⊑ p := meet_lb₁
    have h2: p ⊓ (q ⊓ r) ⊑ q := below_trans (meet_lb₂) (meet_lb₁)
    have h3: p ⊓ (q ⊓ r) ⊑ r := below_trans (meet_lb₂) (meet_lb₂)
    exact meet_glb (meet_glb h1 h2) h3
  exact below_antisymm h1 h2


-- unused
-- theorem meet_bot_eq_bot {p: A} : p ⊓ ⊥ = ⊥ := below_antisymm (meet_lb₂) (bot_least)
-- theorem below_bot_eq_bot {p: A} (h: p ⊑ ⊥) : p = ⊥ := below_antisymm h bot_least
-- theorem top_below_imp {p q: A} (h: p ⊑ q) : ⊤ ⊑ p ⇒ q := imp_curry (below_trans meet_lb₂ h)
-- theorem top_below_imp_inv {p q: A} (h: ⊤ ⊑ p ⇒ q) : p ⊑ q := by
--   have h1: p ⊑ ⊤ := top_greatest
--   have h2: p ⊑ p ⇒ q := below_trans h1 h
--   have h3 := meet_glb below_refl h2
--   rw [meet_comm] at h3
--   exact below_trans h3 imp_app

theorem p_below_p_bot_bot {p: A} :  p ⊑ (p ⇒ ⊥) ⇒ ⊥  := by
  apply imp_curry
  rw [meet_comm]
  exact imp_app

theorem below_contra {p q: A} (h: p ⊑ q) : q ⇒ ⊥ ⊑ p ⇒ ⊥ := by
  have h1: p ⊓ (q ⇒ ⊥) ⊑ q := below_trans meet_lb₁ h
  have h2: p ⊓ (q ⇒ ⊥) ⊑ (q ⇒ ⊥) := meet_lb₂
  have h3 := below_trans (meet_glb h2 h1) (imp_app)
  apply imp_curry
  rw [meet_comm]
  exact h3


-- Triple negation elimination - ¬¬¬p ⊢ ¬p
theorem tne {p : A} : ((p ⇒ ⊥) ⇒ ⊥) ⇒ ⊥ ⊑ p ⇒ ⊥ := below_contra (p_below_p_bot_bot)

-- theorem imp_join {p q r: A} (h1: ⊤ ⊑ p ⇒ r) (h2: ⊤ ⊑ q ⇒ r): ⊤ ⊑ (p ⊔ q) ⇒ r :=
--   top_below_imp (join_lub (top_below_imp_inv h1) (top_below_imp_inv h2))

theorem meet_comm_swap {p q r: A} (h: p ⊓ q ⊑ r) : q ⊓ p ⊑ r := by simp [meet_comm, h]

-- ⊓ distributes over ⊔
theorem meet_distrib_join {p q r : A} : p ⊓ (q ⊔ r) = p ⊓ q ⊔ p ⊓ r := by
  apply below_antisymm
  . have h1: p ⊓ (q ⊔ r) ⊑ p := meet_lb₁
    have h2: p ⊓ (q ⊔ r) ⊑ q ⊔ r := meet_lb₂
    have h3: q ⊑ p ⇒ (p ⊓ q ⊔ p ⊓ r) := imp_curry (meet_comm_swap join_ub₁)
    have h4: r ⊑ p ⇒ (p ⊓ q ⊔ p ⊓ r) := imp_curry (meet_comm_swap join_ub₂)
    have h5 := join_lub h3 h4
    exact below_trans (meet_glb (below_trans h2 h5) h1) imp_app
  . have h1: p ⊓ q ⊔ p ⊓ r ⊑ p := join_lub meet_lb₁ meet_lb₁
    have h2: p ⊓ q ⊔ p ⊓ r ⊑ q ⊔ r := join_lub (below_trans meet_lb₂ join_ub₁) (below_trans meet_lb₂ join_ub₂)
    exact meet_glb h1 h2


end Challenge
