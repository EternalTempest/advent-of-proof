inductive Actions (M : Type) where
| inp (m : M)
| out (m : M)

variable {M : Type}

def stop (t : List (Actions M)) : Prop := t = []

def inp (P : M → List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ m t', P m t' ∧ t = Actions.inp m :: t'

def out (m : M) (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := t = [] ∨ ∃ t', P t' ∧ t = Actions.out m :: t'

inductive interleaves : (List (Actions M)) → (List (Actions M)) → List (Actions M) → Prop where
| nil : interleaves [] [] []
| cons_left (l m n) (h : interleaves l m n) (a : Actions M) : interleaves (a :: l) m (a :: n)
| cons_right (l m n) (h : interleaves l m n) (a : Actions M) : interleaves l (a :: m) (a :: n)

def par (P Q : List (Actions M) → Prop) (t : List (Actions M)) : Prop := ∃ t₁ t₂, P t₁ ∧ Q t₂ ∧ interleaves t₁ t₂ t

inductive isClosed : List (Actions M) → Prop where
| nil : isClosed []
| comm (t m) (h : isClosed t) : isClosed (.out m :: .inp m :: t)

def close (P : List (Actions M) → Prop) (t : List (Actions M)) : Prop := P t ∧ isClosed t

def interleavings (t t': List (Actions M)): List (List (Actions M)) :=
  match t, t' with
  | [], [] => [[]]
  | a :: t, [] => List.map (a :: ·) (interleavings t [])
  | [], a :: t' => List.map (a :: ·) (interleavings [] t')
  | a :: t, a' :: t' => List.map (a :: ·) (interleavings t (a' :: t')) ++ List.map (a' :: ·) (interleavings (a :: t) t')


theorem interleave_interleaving {t t' l: List (Actions M)} (h: interleaves t t' l): l ∈ interleavings t t':= by
  induction h with
  | nil => simp [interleavings]
  | cons_left l m n h a ih =>
      cases m with
      | nil => simp [interleavings]; exact ih
      | cons x xs => simp [interleavings]; simp [ih]
  | cons_right l m n h a ih =>
      cases l with
      | nil => simp [interleavings]; exact ih
      | cons x xs => simp [interleavings]; simp [ih]

theorem challenge (msg : M) (t : List (Actions M)) :
  close (par (inp (fun _ ↦ stop)) (out msg stop)) t ↔ t = [] ∨ t = [.out msg, .inp msg] := by
    simp [close]
    constructor
    . simp [par]
      intro t1 h1 t2 h2 h3 h4
      simp [inp, stop] at h1
      simp [out, stop] at h2
      rcases h1 with rfl | ⟨m, rfl⟩ <;> rcases h2 with rfl | rfl
      . cases h3
        simp
      . have ils := interleave_interleaving h3
        simp [interleavings] at ils
        simp [ils] at h4
        contradiction
      . have ils := interleave_interleaving h3
        simp [interleavings] at ils
        simp [ils] at h4
        contradiction
      . have ils := interleave_interleaving h3
        simp [interleavings] at ils
        rcases ils with rfl | rfl
        . cases h4
        . cases h4 <;> simp
    . intro h
      rcases h with rfl | rfl
      . simp [par, stop, inp, out, isClosed.nil, interleaves.nil]
      . simp [par, stop, inp, out, isClosed.comm [] msg (isClosed.nil)]
        right
        exists [Actions.inp msg]
        simp
        right
        -- should let _ do the work more often
        -- exact interleaves.cons_right [Actions.inp msg] [] [Actions.inp msg] (interleaves.cons_left [] [] [] (interleaves.nil) (Actions.inp msg)) (Actions.out msg)
        exact .cons_right _ _ _ (.cons_left _ _ _ .nil _) _
