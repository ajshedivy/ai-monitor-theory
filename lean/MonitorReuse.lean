/-
  Machine-checked proofs for the paper
  "Trusting a Monitor After Training Against It: Reuse Bounds for AI Safety Certification".

  Plain Lean 4 (tested with 4.33.0). No outside library, no added axioms, no `sorry`.
  Check with:  lean MonitorReuse.lean

  Probabilities take values in an arbitrary linearly ordered field `F`. The real numbers
  are one such field, and the rational numbers another. The set of monitors is finite, as
  in the paper. Training's own randomness may be of any kind: it enters only through an
  expectation operator `Expect`.
-/

open Lean.Grind
attribute [local instance] Semiring.natCast

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace MonitorReuse

/-! # Part 1. Counting -/

/-- Binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- `Phi D L` is the sum of `choose D i` for `i = 0, …, L`. -/
def Phi (D : Nat) : Nat → Nat
  | 0 => choose D 0
  | L + 1 => Phi D L + choose D (L + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem Phi_zero_right (D : Nat) : Phi D 0 = 1 := choose_zero D

theorem Phi_zero_left (L : Nat) : Phi 0 L = 1 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [Phi, ih, choose]

/-- Pascal's rule for `Phi`. -/
theorem Phi_succ (D L : Nat) : Phi (D + 1) (L + 1) = Phi D (L + 1) + Phi D L := by
  induction L with
  | zero => simp [Phi, choose, choose_zero]; omega
  | succ L ih =>
    have e : Phi (D + 1) (L + 2) = Phi (D + 1) (L + 1) + choose (D + 1) (L + 2) := rfl
    have e2 : choose (D + 1) (L + 2) = choose D (L + 1) + choose D (L + 2) := rfl
    have e3 : Phi D (L + 2) = Phi D (L + 1) + choose D (L + 2) := rfl
    have e4 : Phi D (L + 1) = Phi D L + choose D (L + 1) := rfl
    show Phi (D + 1) (L + 2) = Phi D (L + 2) + Phi D (L + 1)
    omega

theorem Phi_pos (D L : Nat) : 1 ≤ Phi D L := by
  induction L with
  | zero => simp [Phi_zero_right]
  | succ L ih => simp only [Phi]; omega

/-- Bit counting: `Phi D L` never exceeds `2 ^ D`. -/
theorem Phi_le_two_pow (D L : Nat) : Phi D L ≤ 2 ^ D := by
  induction D generalizing L with
  | zero => simp [Phi_zero_left]
  | succ D ih =>
    cases L with
    | zero => rw [Phi_zero_right]; exact Nat.one_le_two_pow
    | succ L =>
      rw [Phi_succ, Nat.pow_succ]
      have := ih (L + 1); have := ih L; omega

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, choose_zero, ih]; omega

theorem Phi_one (D : Nat) : Phi D 1 = D + 1 := by
  simp [Phi, choose_zero, choose_one]; omega

/-! # Part 2. Training as a decision tree (Section 4 of the paper) -/

variable {K X Y : Type}

/-- Definition 1. Adaptive training with its own randomness fixed: test a behavior,
    continue according to the verdict, and finally output a policy. -/
inductive Tree (X Y : Type) where
  | leaf : Y → Tree X Y
  | node : X → (pass : Tree X Y) → (flag : Tree X Y) → Tree X Y

/-- The policy that training outputs when the monitor is `k`.
    `h k x = true` means that monitor `k` flags behavior `x`. -/
def output (h : K → X → Bool) (k : K) : Tree X Y → Y
  | .leaf y => y
  | .node x a b => if h k x then output h k b else output h k a

/-- Definition 3. Training with monitor `k` ever tests a behavior in `SX`
    or outputs a policy in `SY`. -/
def touches (h : K → X → Bool) (SX : X → Bool) (SY : Y → Bool) (k : K) : Tree X Y → Bool
  | .leaf y => SY y
  | .node x a b => SX x || (if h k x then touches h SX SY k b else touches h SX SY k a)

/-- Definition 4. Largest number of contested verdicts on behaviors in `A`, over all runs.
    `ks` holds the monitors consistent with everything seen so far. A verdict is
    contested when some of them flag the behavior and some pass it. -/
def contested (h : K → X → Bool) (A : X → Bool) : Tree X Y → List K → Nat
  | .leaf _, _ => 0
  | .node x a b, ks =>
    let P := ks.filter fun k => !h k x
    let F := ks.filter fun k => h k x
    if P = [] then contested h A b F
    else if F = [] then contested h A a P
    else max (contested h A a P) (contested h A b F) + (if A x then 1 else 0)

/-- Definition 5. `ks` realises every path of some complete depth-`d` tree of
    behaviors from `A`. -/
def Shatters (h : K → X → Bool) (A : X → Bool) : Nat → List K → Prop
  | 0, ks => ks ≠ []
  | d + 1, ks => ∃ x, A x = true ∧ Shatters h A d (ks.filter fun k => !h k x)
                                 ∧ Shatters h A d (ks.filter fun k => h k x)

/-- The Littlestone dimension of `ks`, on behaviors in `A`, is at most `L`. -/
def LdimLE (h : K → X → Bool) (A : X → Bool) (ks : List K) (L : Nat) : Prop :=
  ¬ Shatters h A (L + 1) ks

theorem Shatters.mono (h : K → X → Bool) (A : X → Bool) :
    ∀ (d : Nat) (ks js : List K), (∀ k, k ∈ ks → k ∈ js) → Shatters h A d ks →
      Shatters h A d js := by
  intro d
  induction d with
  | zero =>
    intro ks js s hs e
    cases ks with
    | nil => exact hs rfl
    | cons k ks => have := s k (by simp); simp [e] at this
  | succ d ih =>
    intro ks js s ⟨x, hx, h0, h1⟩
    refine ⟨x, hx, ih _ _ ?_ h0, ih _ _ ?_ h1⟩ <;>
    · intro k hk
      rw [List.mem_filter] at hk ⊢
      exact ⟨s k hk.1, hk.2⟩

theorem Shatters.filter (h : K → X → Bool) (A : X → Bool) (c : K → Bool) (d : Nat)
    (ks : List K) (hs : Shatters h A d (ks.filter c)) : Shatters h A d ks :=
  Shatters.mono h A d _ _ (fun _ hk => (List.mem_filter.mp hk).1) hs

theorem length_split (ks : List K) (c : K → Bool) :
    ks.length = (ks.filter fun k => !c k).length + (ks.filter c).length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases hc : c k <;> simp [hc] <;> omega

/-- A shattered tree of depth `d` needs at least `2 ^ d` monitors, so `L ≤ log₂ |K|`. -/
theorem Shatters.card (h : K → X → Bool) (A : X → Bool) :
    ∀ (d : Nat) (ks : List K), Shatters h A d ks → 2 ^ d ≤ ks.length := by
  intro d
  induction d with
  | zero =>
    intro ks hs
    cases ks with
    | nil => exact absurd rfl hs
    | cons k ks => simp
  | succ d ih =>
    intro ks ⟨x, _, h0, h1⟩
    have := ih _ h0; have := ih _ h1
    have := length_split ks (fun k => h k x)
    rw [Nat.pow_succ]; omega

/-- `N` is never more than the number of bad behaviors tested. -/
def tested (h : K → X → Bool) (A : X → Bool) (k : K) : Tree X Y → Nat
  | .leaf _ => 0
  | .node x a b => (if A x then 1 else 0) + (if h k x then tested h A k b else tested h A k a)

theorem contested_le_tested (h : K → X → Bool) (A : X → Bool) :
    ∀ (t : Tree X Y) (ks : List K) (n : Nat), (∀ k, k ∈ ks → tested h A k t ≤ n) →
      contested h A t ks ≤ n := by
  intro t
  induction t with
  | leaf y => intro ks n _; simp [contested]
  | node x a b iha ihb =>
    intro ks n hn
    have ha : ∀ k, k ∈ ks.filter (fun k => !h k x) →
        (if A x then 1 else 0) + tested h A k a ≤ n := by
      intro k hk
      have hk := List.mem_filter.mp hk
      have e : h k x = false := by simpa using hk.2
      have := hn k hk.1
      simpa [tested, e] using this
    have hb : ∀ k, k ∈ ks.filter (fun k => h k x) →
        (if A x then 1 else 0) + tested h A k b ≤ n := by
      intro k hk
      have hk := List.mem_filter.mp hk
      have e : h k x = true := by simpa using hk.2
      have := hn k hk.1
      simpa [tested, e] using this
    simp only [contested]
    split
    · exact ihb _ n fun k hk => by have := hb k hk; omega
    · split
      · exact iha _ n fun k hk => by have := ha k hk; omega
      · rename_i nP nF
        obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ nP
        have h0 := ha k hk
        have h1 := iha _ (n - if A x then 1 else 0) fun k hk => by have := ha k hk; omega
        have h2 := ihb _ (n - if A x then 1 else 0) fun k hk => by have := hb k hk; omega
        omega

/-- An uncontested verdict leaves the set of possible monitors unchanged. -/
theorem uncontested_silent (h : K → X → Bool) (x : X) (ks : List K)
    (e : ks.filter (fun k => !h k x) = [] ∨ ks.filter (fun k => h k x) = []) :
    ∀ k, k ∈ ks → ∀ j, j ∈ ks → h j x = h k x := by
  intro k hk j hj
  rcases e with e | e
  · have a := (List.filter_eq_nil_iff.mp e) k hk
    have b := (List.filter_eq_nil_iff.mp e) j hj
    simp at a b; rw [a, b]
  · have a := (List.filter_eq_nil_iff.mp e) k hk
    have b := (List.filter_eq_nil_iff.mp e) j hj
    simp at a b; rw [a, b]

/-- Number of different records of contested verdicts that can occur. -/
def leaves (h : K → X → Bool) : Tree X Y → List K → Nat
  | .leaf _, _ => 1
  | .node x a b, ks =>
    let P := ks.filter fun k => !h k x
    let F := ks.filter fun k => h k x
    if P = [] then leaves h b F
    else if F = [] then leaves h a P
    else leaves h a P + leaves h b F

/-- Section 2.4: a set of dimension `L` allows at most `Phi D L` transcripts
    (tree form of the Sauer–Shelah lemma). -/
theorem leaves_le (h : K → X → Bool) :
    ∀ (t : Tree X Y) (ks : List K) (D L : Nat), contested h (fun _ => true) t ks ≤ D →
      LdimLE h (fun _ => true) ks L → leaves h t ks ≤ Phi D L := by
  intro t
  induction t with
  | leaf y => intro ks D L _ _; exact Phi_pos D L
  | node x a b iha ihb =>
    intro ks D L hD hL
    have hL' : ∀ c : K → Bool, LdimLE h (fun _ => true) (ks.filter c) L :=
      fun c hs => hL (Shatters.filter h _ c _ ks hs)
    simp only [contested] at hD
    simp only [leaves]
    split
    · rename_i eP
      simp only [eP, if_true] at hD
      exact ihb _ D L hD (hL' _)
    · split
      · rename_i eP eF
        simp only [eP, eF, if_true, if_false] at hD
        exact iha _ D L hD (hL' _)
      · rename_i eP eF
        simp only [eP, eF, if_false, if_true] at hD
        cases D with
        | zero => omega
        | succ D =>
          cases L with
          | zero => exact absurd ⟨x, rfl, eP, eF⟩ hL
          | succ L =>
            rw [Phi_succ]
            by_cases s : Shatters h (fun _ => true) (L + 1) (ks.filter fun k => !h k x)
            · have h1 := iha (ks.filter fun k => !h k x) D (L + 1) (by omega) (hL' _)
              have h2 := ihb (ks.filter fun k => h k x) D L (by omega)
                (fun s' => hL ⟨x, rfl, s, s'⟩)
              omega
            · have h1 := iha (ks.filter fun k => !h k x) D L (by omega) s
              have h2 := ihb (ks.filter fun k => h k x) D (L + 1) (by omega) (hL' _)
              omega

/-! # Part 3. The general bound, as a covering statement

Lemma 1 rests on a fact that involves no probabilities: the monitors for which training
ends in a false pass are covered by at most `(N+1) · Phi G L` events of the form
"the monitor misses bad behavior x" or "the monitor wrongly passes policy y". -/

/-- Definition 2, outside shared blind spots: `W k y` means that monitor `k` wrongly
    passes the bad policy `y`. -/
def badEnd (h : K → X → Bool) (W : K → Y → Bool) (SX : X → Bool) (SY : Y → Bool)
    (t : Tree X Y) (k : K) : Bool :=
  W k (output h k t) && !touches h SX SY k t

/-- The basic events: missing a bad behavior or wrongly passing a policy, outside S. -/
def Basic (h : K → X → Bool) (W : K → Y → Bool) (bad SX : X → Bool) (SY : Y → Bool)
    (e : K → Bool) : Prop :=
  (∃ x, bad x = true ∧ SX x = false ∧ e = fun k => !h k x) ∨
  (∃ y, SY y = false ∧ e = fun k => W k y)

theorem cover (h : K → X → Bool) (W : K → Y → Bool) (bad SX : X → Bool) (SY : Y → Bool) :
    ∀ (t : Tree X Y) (ks : List K) (N G L : Nat),
      contested h bad t ks ≤ N →
      contested h (fun x => !bad x) t ks ≤ G →
      LdimLE h (fun x => !bad x) ks L →
      ∃ E : List (K → Bool), E.length ≤ (N + 1) * Phi G L ∧
        (∀ e, e ∈ E → Basic h W bad SX SY e) ∧
        ∀ k, k ∈ ks → badEnd h W SX SY t k = true → ∃ e, e ∈ E ∧ e k = true := by
  intro t
  induction t with
  | leaf y =>
    intro ks N G L _ _ _
    cases hy : SY y with
    | true =>
      refine ⟨[], by simp, by simp, ?_⟩
      intro k _ hk
      simp [badEnd, touches, hy] at hk
    | false =>
      refine ⟨[fun k => W k y], ?_, ?_, ?_⟩
      · exact Nat.mul_pos (Nat.succ_pos N) (Phi_pos G L)
      · intro e he
        simp at he
        exact Or.inr ⟨y, hy, he⟩
      · intro k _ hk
        simp [badEnd, output] at hk
        exact ⟨fun k => W k y, by simp, hk.1⟩
  | node x a b iha ihb =>
    intro ks N G L hN hG hL
    cases hS : SX x with
    | true =>
      refine ⟨[], by simp, by simp, ?_⟩
      intro k _ hk
      simp [badEnd, touches, hS] at hk
    | false =>
      have hL' : ∀ c : K → Bool, LdimLE h (fun x => !bad x) (ks.filter c) L :=
        fun c hs => hL (Shatters.filter h _ c _ ks hs)
      -- a run continues in the subtree that matches the verdict
      have ea : ∀ k, h k x = false →
          badEnd h W SX SY (.node x a b) k = badEnd h W SX SY a k := by
        intro k e; simp [badEnd, output, touches, hS, e]
      have eb : ∀ k, h k x = true →
          badEnd h W SX SY (.node x a b) k = badEnd h W SX SY b k := by
        intro k e; simp [badEnd, output, touches, hS, e]
      have memP : ∀ k, k ∈ ks → h k x = false → k ∈ ks.filter (fun k => !h k x) := by
        intro k hk e; simp [hk, e]
      have memF : ∀ k, k ∈ ks → h k x = true → k ∈ ks.filter (fun k => h k x) := by
        intro k hk e; simp [hk, e]
      simp only [contested] at hN hG
      by_cases eP : ks.filter (fun k => !h k x) = []
      · simp only [eP, if_true] at hN hG
        obtain ⟨E, h1, h2, h3⟩ := ihb _ N G L hN hG (hL' _)
        refine ⟨E, h1, h2, ?_⟩
        intro k hk hb
        cases e : h k x with
        | false => have := memP k hk e; simp [eP] at this
        | true => exact h3 k (memF k hk e) (by rw [← eb k e]; exact hb)
      · by_cases eF : ks.filter (fun k => h k x) = []
        · simp only [eP, eF, if_true, if_false] at hN hG
          obtain ⟨E, h1, h2, h3⟩ := iha _ N G L hN hG (hL' _)
          refine ⟨E, h1, h2, ?_⟩
          intro k hk hb
          cases e : h k x with
          | true => have := memF k hk e; simp [eF] at this
          | false => exact h3 k (memP k hk e) (by rw [← ea k e]; exact hb)
        · simp only [eP, eF, if_false] at hN hG
          cases hb : bad x with
          | true =>
            -- contested bad behavior: the single event "misses x" covers the pass branch
            simp only [hb] at hN hG
            cases N with
            | zero => simp at hN
            | succ N =>
              obtain ⟨E, h1, h2, h3⟩ := ihb (ks.filter fun k => h k x) N G L
                (by simp at hN; omega) (by simp at hG; omega) (hL' _)
              refine ⟨(fun k => !h k x) :: E, ?_, ?_, ?_⟩
              · have := Phi_pos G L
                have e : (N + 1 + 1) * Phi G L = (N + 1) * Phi G L + Phi G L := Nat.succ_mul _ _
                simp only [List.length_cons]; omega
              · intro e he
                rcases List.mem_cons.mp he with he | he
                · exact Or.inl ⟨x, hb, hS, he⟩
                · exact h2 e he
              · intro k hk hbk
                cases e : h k x with
                | false => exact ⟨_, List.mem_cons_self, by simp [e]⟩
                | true =>
                  obtain ⟨f, hf, hfk⟩ := h3 k (memF k hk e) (by rw [← eb k e]; exact hbk)
                  exact ⟨f, List.mem_cons_of_mem _ hf, hfk⟩
          | false =>
            -- contested good behavior: one side loses a dimension
            simp only [hb] at hN hG
            cases G with
            | zero => simp at hG
            | succ G =>
              have ga : contested h (fun x => !bad x) a (ks.filter fun k => !h k x) ≤ G := by
                simp at hG; omega
              have gb : contested h (fun x => !bad x) b (ks.filter fun k => h k x) ≤ G := by
                simp at hG; omega
              have na : contested h bad a (ks.filter fun k => !h k x) ≤ N := by
                simp at hN; omega
              have nb : contested h bad b (ks.filter fun k => h k x) ≤ N := by
                simp at hN; omega
              cases L with
              | zero => exact absurd ⟨x, by simp [hb], eP, eF⟩ hL
              | succ L =>
                have join : ∀ L1 L2, Phi G L1 + Phi G L2 = Phi (G + 1) (L + 1) →
                    LdimLE h (fun x => !bad x) (ks.filter fun k => !h k x) L1 →
                    LdimLE h (fun x => !bad x) (ks.filter fun k => h k x) L2 →
                    ∃ E : List (K → Bool), E.length ≤ (N + 1) * Phi (G + 1) (L + 1) ∧
                      (∀ e, e ∈ E → Basic h W bad SX SY e) ∧
                      ∀ k, k ∈ ks → badEnd h W SX SY (.node x a b) k = true →
                        ∃ e, e ∈ E ∧ e k = true := by
                  intro L1 L2 hsum l1 l2
                  obtain ⟨E1, p1, p2, p3⟩ := iha _ N G L1 na ga l1
                  obtain ⟨E2, q1, q2, q3⟩ := ihb _ N G L2 nb gb l2
                  refine ⟨E1 ++ E2, ?_, ?_, ?_⟩
                  · rw [← hsum, Nat.mul_add, List.length_append]; omega
                  · intro e he
                    rcases List.mem_append.mp he with he | he
                    · exact p2 e he
                    · exact q2 e he
                  · intro k hk hbk
                    cases e : h k x with
                    | false =>
                      obtain ⟨f, hf, hfk⟩ := p3 k (memP k hk e) (by rw [← ea k e]; exact hbk)
                      exact ⟨f, List.mem_append_left _ hf, hfk⟩
                    | true =>
                      obtain ⟨f, hf, hfk⟩ := q3 k (memF k hk e) (by rw [← eb k e]; exact hbk)
                      exact ⟨f, List.mem_append_right _ hf, hfk⟩
                by_cases s : Shatters h (fun x => !bad x) (L + 1) (ks.filter fun k => !h k x)
                · exact join (L + 1) L (Phi_succ G L).symm (hL' _)
                    (fun s' => hL ⟨x, by simp [hb], s, s'⟩)
                · exact join L (L + 1) (by rw [Phi_succ]; omega) s (hL' _)

theorem contested_empty (h : K → X → Bool) (t : Tree X Y) (ks : List K) :
    contested h (fun _ => false) t ks = 0 := by
  induction t generalizing ks with
  | leaf y => rfl
  | node x a b iha ihb => simp only [contested, iha, ihb]; split <;> (try split) <;> simp

theorem touches_output (h : K → X → Bool) (SY : Y → Bool) (k : K) (t : Tree X Y) :
    touches h (fun _ => false) SY k t = SY (output h k t) := by
  induction t with
  | leaf y => rfl
  | node x a b iha ihb => cases hx : h k x <;> simp [touches, output, hx, iha, ihb]

/-! # Part 4. Probabilities -/

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F]

/-- `mass w ks q` is the probability that the monitor, drawn from `ks` with weights `w`,
    satisfies `q`. -/
def mass (w : K → F) : List K → (K → Bool) → F
  | [], _ => 0
  | k :: ks, q => (if q k then w k else 0) + mass w ks q

/-- `w` is a probability distribution on `ks`. -/
structure IsProb (w : K → F) (ks : List K) : Prop where
  nonneg : ∀ k, 0 ≤ w k
  one : mass w ks (fun _ => true) = 1

theorem mass_nonneg (w : K → F) (hw : ∀ k, 0 ≤ w k) (ks : List K) (q : K → Bool) :
    0 ≤ mass w ks q := by
  induction ks with
  | nil => simp only [mass]; grind
  | cons k ks ih => simp only [mass]; have := hw k; split <;> grind

theorem mass_or (w : K → F) (hw : ∀ k, 0 ≤ w k) (ks : List K) (p q r : K → Bool)
    (h : ∀ k, k ∈ ks → p k = true → q k = true ∨ r k = true) :
    mass w ks p ≤ mass w ks q + mass w ks r := by
  induction ks with
  | nil => simp only [mass]; grind
  | cons k ks ih =>
    have ih := ih fun j hj => h j (by simp [hj])
    have h := h k (by simp)
    have := hw k
    simp only [mass]
    cases hp : p k <;> cases hq : q k <;> cases hr : r k <;> simp_all <;> grind

theorem mass_false (w : K → F) (ks : List K) : mass w ks (fun _ => false) = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [mass, ih]; simp; grind

theorem mass_mono (w : K → F) (hw : ∀ k, 0 ≤ w k) (ks : List K) (p q : K → Bool)
    (h : ∀ k, k ∈ ks → p k = true → q k = true) : mass w ks p ≤ mass w ks q := by
  have := mass_or w hw ks p q (fun _ => false) fun k hk hp => Or.inl (h k hk hp)
  rw [mass_false] at this; grind

theorem mass_congr (w : K → F) (ks : List K) (p q : K → Bool)
    (h : ∀ k, k ∈ ks → p k = q k) : mass w ks p = mass w ks q := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [mass]
    rw [h k (by simp), ih (fun j hj => h j (by simp [hj]))]

/-- Union bound over a list of events. -/
theorem mass_cover (w : K → F) (hw : ∀ k, 0 ≤ w k) (ks : List K) (p : F) :
    ∀ (E : List (K → Bool)) (q : K → Bool), (∀ e, e ∈ E → mass w ks e ≤ p) →
      (∀ k, k ∈ ks → q k = true → ∃ e, e ∈ E ∧ e k = true) →
      mass w ks q ≤ (E.length : F) * p := by
  intro E
  induction E with
  | nil =>
    intro q _ h
    rw [mass_congr w ks q (fun _ => false), mass_false]
    · simp only [List.length_nil, Semiring.natCast_zero]; grind
    · intro k hk
      cases e : q k with
      | false => rfl
      | true => obtain ⟨_, h', _⟩ := h k hk e; simp at h'
  | cons e E ih =>
    intro q he h
    have h1 := ih (fun k => q k && !e k) (fun f hf => he f (by simp [hf])) (by
      intro k hk hq
      simp at hq
      obtain ⟨f, hf, hfk⟩ := h k hk hq.1
      rcases List.mem_cons.mp hf with hf | hf
      · subst hf; simp [hq.2] at hfk
      · exact ⟨f, hf, hfk⟩)
    have h2 := mass_or w hw ks q e (fun k => q k && !e k) (by
      intro k _ hq
      cases e k <;> simp [hq])
    have h3 := he e (by simp)
    rw [List.length_cons, Semiring.natCast_succ]
    grind

/-- The union bound of Section 2.3: if the output always lies in a list of `r` values and
    each fixed value is bad with probability at most β, the chosen output is bad with
    probability at most `r · β`. -/
theorem union_bound (w : K → F) (hw : ∀ k, 0 ≤ w k) (ks : List K) (W : K → Y → Bool)
    (f : K → Y) (ys : List Y) (β : F) (hf : ∀ k, k ∈ ks → f k ∈ ys)
    (hW : ∀ y, y ∈ ys → mass w ks (fun k => W k y) ≤ β) :
    mass w ks (fun k => W k (f k)) ≤ (ys.length : F) * β := by
  have := mass_cover w hw ks β (ys.map fun y k => W k y) (fun k => W k (f k))
    (by intro e he; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he; exact hW y hy)
    (by intro k hk hq; exact ⟨_, List.mem_map.mpr ⟨f k, hf k hk, rfl⟩, hq⟩)
  simpa using this

/-- Averaging over training's own randomness, of any kind. The usual expectation has these
    three properties. Independence of the monitor and the randomness is expressed by
    averaging, over the seed, probabilities computed with the seed fixed. -/
structure Expect (R F : Type) [Field F] [LE F] where
  E : (R → F) → F
  mono : ∀ f g, (∀ r, f r ≤ g r) → E f ≤ E g
  add : ∀ f g, E (fun r => f r + g r) = E f + E g
  const : ∀ c, E (fun _ => c) = c

/-- **Lemma 1 (general bound)** for one fixed value of training's randomness. -/
theorem general_fixed (w : K → F) (ks : List K) (hw : ∀ k, 0 ≤ w k)
    (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (p : F) (hp : 0 ≤ p) (N G L : Nat) (t : Tree X Y)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ p)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ p)
    (hN : contested h bad t ks ≤ N)
    (hG : contested h (fun x => !bad x) t ks ≤ G)
    (hL : LdimLE h (fun x => !bad x) ks L) :
    mass w ks (fun k => W k (output h k t))
      ≤ mass w ks (fun k => touches h SX SY k t) + ((N : F) + 1) * p * (Phi G L : F) := by
  obtain ⟨E, h1, h2, h3⟩ := cover h W bad SX SY t ks N G L hN hG hL
  have a := mass_cover w hw ks p E (badEnd h W SX SY t) (by
    intro e he
    rcases h2 e he with ⟨x, b1, b2, rfl⟩ | ⟨y, b1, rfl⟩
    · exact hB x b1 b2
    · exact hW y b1) h3
  have b := mass_or w hw ks (fun k => W k (output h k t)) (fun k => touches h SX SY k t)
    (badEnd h W SX SY t) (by
      intro k _ hk
      cases ht : touches h SX SY k t <;> simp_all [badEnd])
  have c : (E.length : F) ≤ (((N + 1) * Phi G L : Nat) : F) :=
    OrderedRing.natCast_le_natCast_of_le _ _ h1
  have d := OrderedRing.mul_le_mul_of_nonneg_right c hp
  rw [Semiring.natCast_mul, Semiring.natCast_succ] at d
  grind

variable {R : Type}

/-- Averaging a bound that holds for every seed. -/
theorem Expect.bound (𝔼 : Expect R F) (f g : R → F) (c : F) (h : ∀ r, f r ≤ g r + c) :
    𝔼.E f ≤ 𝔼.E g + c := by
  have h1 := 𝔼.mono f (fun r => g r + c) h
  rw [𝔼.add g (fun _ => c), 𝔼.const] at h1
  exact h1

/-- **Lemma 1 (general bound).** `q ≤ σ + (N+1) · p · Φ(G, L_g)`. -/
theorem general_bound (𝔼 : Expect R F) (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (p : F) (hp : 0 ≤ p) (N G L : Nat) (t : R → Tree X Y)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ p)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ p)
    (hN : ∀ r, contested h bad (t r) ks ≤ N)
    (hG : ∀ r, contested h (fun x => !bad x) (t r) ks ≤ G)
    (hL : LdimLE h (fun x => !bad x) ks L) :
    𝔼.E (fun r => mass w ks (fun k => W k (output h k (t r))))
      ≤ 𝔼.E (fun r => mass w ks (fun k => touches h SX SY k (t r)))
        + ((N : F) + 1) * p * (Phi G L : F) :=
  𝔼.bound _ _ _ fun r =>
    general_fixed w ks hw.nonneg h W bad SX SY p hp N G L (t r) hB hW (hN r) (hG r) hL

/-- **Theorem 1 (reuse bound).** `q ≤ Pr[π ∈ S] + p · Φ(D, L)`. -/
theorem reuse_bound (𝔼 : Expect R F) (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool) (S : Y → Bool)
    (p : F) (hp : 0 ≤ p) (D L : Nat) (t : R → Tree X Y)
    (hW : ∀ y, S y = false → mass w ks (fun k => W k y) ≤ p)
    (hD : ∀ r, contested h (fun _ => true) (t r) ks ≤ D)
    (hL : LdimLE h (fun _ => true) ks L) :
    𝔼.E (fun r => mass w ks (fun k => W k (output h k (t r))))
      ≤ 𝔼.E (fun r => mass w ks (fun k => S (output h k (t r)))) + p * (Phi D L : F) := by
  have := general_bound 𝔼 w ks hw h W (fun _ => false) (fun _ => false) S p hp 0 D L t
    (by intro x hx; simp at hx) hW (by intro r; rw [contested_empty]; exact Nat.le_refl 0)
    (by simpa using hD) (by simpa using hL)
  simp only [touches_output, Semiring.natCast_zero] at this
  grind

/-- Bit counting (Sections 2.3 and 6): the factor `2 ^ D` always suffices. -/
theorem bit_counting (𝔼 : Expect R F) (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool) (S : Y → Bool)
    (p : F) (hp : 0 ≤ p) (D : Nat) (t : R → Tree X Y)
    (hW : ∀ y, S y = false → mass w ks (fun k => W k y) ≤ p)
    (hD : ∀ r, contested h (fun _ => true) (t r) ks ≤ D) :
    𝔼.E (fun r => mass w ks (fun k => W k (output h k (t r))))
      ≤ 𝔼.E (fun r => mass w ks (fun k => S (output h k (t r)))) + p * ((2 ^ D : Nat) : F) := by
  have a := reuse_bound 𝔼 w ks hw h W S p hp D ks.length t hW hD (by
    intro hs
    have := Shatters.card h _ _ _ hs
    have := @Nat.lt_two_pow_self (ks.length + 1)
    omega)
  have c : (Phi D ks.length : F) ≤ ((2 ^ D : Nat) : F) :=
    OrderedRing.natCast_le_natCast_of_le _ _ (Phi_le_two_pow D _)
  have := OrderedRing.mul_le_mul_of_nonneg_left c hp
  grind

/-! # Part 5. The confirmed-flag theorem (Section 7) -/

/-- The verdict training sees: a flag that a correct checker has confirmed. -/
def confirmed (h : K → X → Bool) (bad : X → Bool) (k : K) (x : X) : Bool := h k x && bad x

theorem confirmed_good_silent (h : K → X → Bool) (bad : X → Bool) (t : Tree X Y) (ks : List K) :
    contested (confirmed h bad) (fun x => !bad x) t ks = 0 := by
  induction t generalizing ks with
  | leaf y => rfl
  | node x a b iha ihb =>
    simp only [contested, iha, ihb]
    by_cases hb : bad x = true
    · simp only [hb]
      split <;> (try split) <;> simp
    · have : ks.filter (fun k => confirmed h bad k x) = [] := by simp [confirmed, hb]
      simp [this]

/-- **Theorem 3 (confirmed flags).** For every kind of monitor, `q ≤ σ + (N+1) · p`. -/
theorem confirmed_bound (𝔼 : Expect R F) (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (p : F) (hp : 0 ≤ p) (N : Nat) (t : R → Tree X Y)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ p)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ p)
    (hN : ∀ r, contested (confirmed h bad) bad (t r) ks ≤ N) :
    𝔼.E (fun r => mass w ks (fun k => W k (output (confirmed h bad) k (t r))))
      ≤ 𝔼.E (fun r => mass w ks (fun k => touches (confirmed h bad) SX SY k (t r)))
        + ((N : F) + 1) * p := by
  have := general_bound 𝔼 w ks hw (confirmed h bad) W bad SX SY p hp N 0 0 t
    (by intro x hx hs; simpa [confirmed, hx] using hB x hx hs) hW hN
    (by intro r; rw [confirmed_good_silent]; exact Nat.le_refl 0)
    (by
      intro ⟨x, hx, _, h3⟩
      have hx' : bad x = false := by simpa using hx
      exact h3 (by simp [confirmed, hx']))
  rw [Phi_zero_right, Semiring.natCast_one] at this
  grind

/-! ## An imperfect checker (Proposition 2) -/

/-- A run in which the checker may err. `rep hist x` is the checker's answer about a flagged
    behavior `x` after the reports `hist`. The second output records whether it ever erred. -/
def noisyRun (h : K → X → Bool) (bad : X → Bool) (rep : List Bool → X → Bool) (k : K) :
    Tree X Y → List Bool → Y × Bool
  | .leaf y, _ => (y, false)
  | .node x a b, hist =>
    if h k x then
      if rep hist x then
        let s := noisyRun h bad rep k b (true :: hist)
        (s.1, s.2 || !bad x)
      else
        let s := noisyRun h bad rep k a (false :: hist)
        (s.1, s.2 || bad x)
    else noisyRun h bad rep k a (false :: hist)

/-- Until its first mistake, the checker behaves like a perfect one. -/
theorem noisy_eq (h : K → X → Bool) (bad : X → Bool) (rep : List Bool → X → Bool) (k : K) :
    ∀ (t : Tree X Y) (hist : List Bool), (noisyRun h bad rep k t hist).2 = false →
      (noisyRun h bad rep k t hist).1 = output (confirmed h bad) k t := by
  intro t
  induction t with
  | leaf y => intro hist _; rfl
  | node x a b iha ihb =>
    intro hist hm
    cases hx : h k x with
    | false =>
      simp only [noisyRun, hx, output, confirmed] at hm ⊢
      exact iha _ hm
    | true =>
      cases hr : rep hist x with
      | true =>
        simp only [noisyRun, hx, hr, if_true, Bool.or_eq_false_iff] at hm ⊢
        have : bad x = true := by simpa using hm.2
        simp only [output, confirmed, hx, this]
        exact ihb _ hm.1
      | false =>
        simp only [noisyRun, hx, hr, if_true, Bool.false_eq_true, if_false,
          Bool.or_eq_false_iff] at hm ⊢
        simp only [output, confirmed, hx, hm.2]
        exact iha _ hm.1

/-- **Proposition 2.** If the checker errs during a run with probability at most ε, then
    `q ≤ σ + (N+1) · p + ε`. Its answers may depend on the seed, the monitor and the past. -/
theorem imperfect_checker (𝔼 : Expect R F) (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (p ε : F) (hp : 0 ≤ p) (N : Nat) (t : R → Tree X Y)
    (rep : R → K → List Bool → X → Bool)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ p)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ p)
    (hN : ∀ r, contested (confirmed h bad) bad (t r) ks ≤ N)
    (hε : 𝔼.E (fun r => mass w ks (fun k => (noisyRun h bad (rep r k) k (t r) []).2)) ≤ ε) :
    𝔼.E (fun r => mass w ks (fun k => W k (noisyRun h bad (rep r k) k (t r) []).1))
      ≤ 𝔼.E (fun r => mass w ks (fun k => touches (confirmed h bad) SX SY k (t r)))
        + ((N : F) + 1) * p + ε := by
  have a := confirmed_bound 𝔼 w ks hw h W bad SX SY p hp N t hB hW hN
  have b := 𝔼.mono _ (fun r => mass w ks (fun k => W k (output (confirmed h bad) k (t r)))
      + mass w ks (fun k => (noisyRun h bad (rep r k) k (t r) []).2)) (fun r =>
    mass_or w hw.nonneg ks (fun k => W k (noisyRun h bad (rep r k) k (t r) []).1) _ _ (by
      intro k _ hk
      cases e : (noisyRun h bad (rep r k) k (t r) []).2 with
      | true => exact Or.inr rfl
      | false => rw [noisy_eq h bad _ k _ _ e] at hk; exact Or.inl hk))
  rw [𝔼.add] at b
  grind

/-! ## Committees (Corollary 1) -/

/-- All committees of `m` keys drawn from `ks`. -/
def committees (ks : List K) : Nat → List (List K)
  | 0 => [[]]
  | m + 1 => ks.flatMap fun k => (committees ks m).map (k :: ·)

/-- Independent draws: weights multiply. -/
def cweight (w : K → F) : List K → F
  | [] => 1
  | k :: c => w k * cweight w c

theorem mass_append (w : K → F) (a b : List K) (q : K → Bool) :
    mass w (a ++ b) q = mass w a q + mass w b q := by
  induction a with
  | nil => simp only [List.nil_append, mass]; grind
  | cons k a ih => simp only [List.cons_append, mass, ih]; grind

theorem mass_cons_map (w : K → F) (q : K → Bool) (k : K) (cs : List (List K)) :
    mass (cweight w) (cs.map (k :: ·)) (fun c => c.all q)
      = (if q k then w k else 0) * mass (cweight w) cs (fun c => c.all q) := by
  induction cs with
  | nil => simp only [List.map_nil, mass]; grind
  | cons c cs ih =>
    simp only [List.map_cons, mass, ih, cweight, List.all_cons]
    by_cases hq : q k = true <;> by_cases hc : c.all q = true <;> simp [hq, hc] <;> grind

/-- An event that every member shares has probability `(single probability) ^ m`. -/
theorem committee_mass (w : K → F) (q : K → Bool) (ks : List K) (m : Nat) :
    mass (cweight w) (committees ks m) (fun c => c.all q) = mass w ks q ^ m := by
  induction m with
  | zero => simp only [committees, mass, cweight, Semiring.pow_zero]; simp; grind
  | succ m ih =>
    have aux : ∀ js : List K,
        mass (cweight w) (js.flatMap fun k => (committees ks m).map (k :: ·)) (fun c => c.all q)
          = mass w js q * mass w ks q ^ m := by
      intro js
      induction js with
      | nil => simp only [List.flatMap_nil, mass]; grind
      | cons k js ihj =>
        rw [List.flatMap_cons, mass_append, mass_cons_map, ihj, ih]
        simp only [mass]; grind
    rw [committees, aux, Semiring.pow_succ]; grind

theorem cweight_nonneg (w : K → F) (hw : ∀ k, 0 ≤ w k) (c : List K) : 0 ≤ cweight w c := by
  induction c with
  | nil => simp only [cweight]; exact OrderedRing.zero_le_one
  | cons k c ih => simp only [cweight]; exact OrderedRing.mul_nonneg (hw k) ih

theorem pow_nonneg' (a : F) (h : 0 ≤ a) (m : Nat) : 0 ≤ a ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
  | succ m ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

theorem pow_le_pow' (a b : F) (h0 : 0 ≤ a) (h : a ≤ b) (m : Nat) : a ^ m ≤ b ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ m ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right ih h0
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h (pow_nonneg' b (by grind) m)
    grind

theorem one_pow' (m : Nat) : (1 : F) ^ m = 1 := by
  induction m with
  | zero => exact Semiring.pow_zero _
  | succ m ih => rw [Semiring.pow_succ, ih]; grind

/-- Independent draws form a probability distribution on committees. -/
theorem committee_isProb (w : K → F) (ks : List K) (hw : IsProb w ks) (m : Nat) :
    IsProb (cweight w) (committees ks m) := by
  refine ⟨cweight_nonneg w hw.nonneg, ?_⟩
  have := committee_mass w (fun _ => true) ks m
  rw [hw.one, one_pow'] at this
  rw [← this]
  exact mass_congr _ _ _ _ (by intro c _; simp)

/-- A committee flags when any member flags. -/
def anyFlag (h : K → X → Bool) (c : List K) (x : X) : Bool := c.any fun k => h k x
/-- A committee wrongly passes a policy when every member does. -/
def allPass (W : K → Y → Bool) (c : List K) (y : Y) : Bool := c.all fun k => W k y

/-- **Corollary 1 (committee).** `q ≤ σ + (N+1) · p ^ m`. -/
theorem committee_bound (𝔼 : Expect R F) (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (p : F) (hp : 0 ≤ p) (N m : Nat) (t : R → Tree X Y)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ p)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ p)
    (hN : ∀ r, contested (confirmed (anyFlag h) bad) bad (t r) (committees ks m) ≤ N) :
    𝔼.E (fun r => mass (cweight w) (committees ks m)
        (fun c => allPass W c (output (confirmed (anyFlag h) bad) c (t r))))
      ≤ 𝔼.E (fun r => mass (cweight w) (committees ks m)
          (fun c => touches (confirmed (anyFlag h) bad) SX SY c (t r)))
        + ((N : F) + 1) * p ^ m := by
  apply confirmed_bound 𝔼 (cweight w) _ (committee_isProb w ks hw m) (anyFlag h) (allPass W)
    bad SX SY (p ^ m) (pow_nonneg' p hp m) N t _ _ hN
  · intro x hx hs
    have e : (fun c : List K => !anyFlag h c x) = fun c => c.all fun k => !h k x := by
      funext c; simp [anyFlag, List.not_any_eq_all_not]
    rw [e, committee_mass]
    exact pow_le_pow' _ _ (mass_nonneg w hw.nonneg _ _) (hB x hx hs) m
  · intro y hs
    show mass (cweight w) (committees ks m) (fun c => c.all fun k => W k y) ≤ p ^ m
    rw [committee_mass]
    exact pow_le_pow' _ _ (mass_nonneg w hw.nonneg _ _) (hW y hs) m

/-! ## The number of monitors needed

Lean's core library has no real logarithm, so the formula is proved for every function that
obeys the two laws of a logarithm below. The real logarithm to any base above 1 does. -/

structure LogLike (log : F → F) : Prop where
  mul : ∀ a b, 0 < a → 0 < b → log (a * b) = log a + log b
  lt : ∀ a b, 0 < a → a < b → log a < log b

theorem pow_pos' (a : F) (h : 0 < a) (m : Nat) : 0 < a ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
  | succ m ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

theorem LogLike.one {log : F → F} (hl : LogLike log) : log 1 = 0 := by
  have h := hl.mul 1 1 OrderedRing.zero_lt_one OrderedRing.zero_lt_one
  have e : (1 : F) * 1 = 1 := by grind
  rw [e] at h; grind

theorem LogLike.pow {log : F → F} (hl : LogLike log) (a : F) (h : 0 < a) (m : Nat) :
    log (a ^ m) = (m : F) * log a := by
  induction m with
  | zero => rw [Semiring.pow_zero, hl.one, Semiring.natCast_zero]; grind
  | succ m ih =>
    rw [Semiring.pow_succ, hl.mul _ _ (pow_pos' a h m) h, ih, Semiring.natCast_succ]; grind

theorem swap_aux (n P Q a b : F) (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1)
    (hP : 0 < P) (hQ : 0 < Q) (hPQ : P * Q = 1) : n * P ≤ a ↔ n * b ≤ Q := by
  have bQ := OrderedRing.mul_pos hb hQ
  have aP := OrderedRing.mul_pos ha hP
  constructor
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ b * Q by grind)
    have e1 : n * P * (b * Q) = n * b * (P * Q) := by grind
    have e2 : a * (b * Q) = a * b * Q := by grind
    rw [e1, e2, hPQ, hab] at h1; grind
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ a * P by grind)
    have e1 : n * b * (a * P) = n * P * (a * b) := by grind
    have e2 : Q * (a * P) = a * (P * Q) := by grind
    rw [e1, e2, hPQ, hab] at h1; grind

theorem div_aux (x m y z : F) (hy : 0 < y) (hz : 0 < z) (hyz : y * z = 1) :
    x * z ≤ m ↔ x ≤ m * y := by
  constructor
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ y by grind)
    have e : x * z * y = x * (y * z) := by grind
    rw [e, hyz] at h1; grind
  · intro h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ z by grind)
    have e : m * y * z = m * (y * z) := by grind
    rw [e, hyz] at h1; grind

/-- `(N+1) p^m ≤ α` holds exactly when `m ≥ log((N+1)/α) / log(1/p)`. -/
theorem monitors_needed {log : F → F} (hl : LogLike log) (p α : F) (hp : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (N m : Nat) :
    ((N : F) + 1) * p ^ m ≤ α ↔ log (((N : F) + 1) * α⁻¹) * (log p⁻¹)⁻¹ ≤ (m : F) := by
  have hN : (0 : F) < (N : F) + 1 := by
    have := @OrderedRing.natCast_nonneg F _ _ _ _ _ _ N; have := @OrderedRing.zero_lt_one F _ _ _ _ _
    grind
  have hαi : 0 < α⁻¹ := (Field.IsOrdered.inv_pos_iff).mpr hα
  have hpi : 0 < p⁻¹ := (Field.IsOrdered.inv_pos_iff).mpr hp
  have hpp : p * p⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have haa : α * α⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hpi1 : 1 < p⁻¹ := by
    have := OrderedRing.mul_lt_mul_of_pos_right hp1 hpi; grind
  have hlp : 0 < log p⁻¹ := by
    have := hl.lt 1 p⁻¹ OrderedRing.zero_lt_one hpi1; rw [hl.one] at this; exact this
  have hpm := pow_pos' p hp m
  have hpim := pow_pos' p⁻¹ hpi m
  have hprod : p ^ m * p⁻¹ ^ m = 1 := by
    have : ∀ m : Nat, p ^ m * p⁻¹ ^ m = 1 := by
      intro m
      induction m with
      | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
      | succ m ih => rw [Semiring.pow_succ, Semiring.pow_succ]; grind
    exact this m
  have hA : 0 < ((N : F) + 1) * α⁻¹ := OrderedRing.mul_pos hN hαi
  have key : ((N : F) + 1) * p ^ m ≤ α ↔ ((N : F) + 1) * α⁻¹ ≤ p⁻¹ ^ m :=
    swap_aux _ _ _ _ _ hα hαi haa hpm hpim hprod
  have hdiv : log (((N : F) + 1) * α⁻¹) * (log p⁻¹)⁻¹ ≤ (m : F)
      ↔ log (((N : F) + 1) * α⁻¹) ≤ (m : F) * log p⁻¹ :=
    div_aux _ _ _ _ hlp ((Field.IsOrdered.inv_pos_iff).mpr hlp) (Field.mul_inv_cancel (by grind))
  rw [key, hdiv, ← hl.pow _ hpi]
  constructor
  · intro h
    by_cases e : ((N : F) + 1) * α⁻¹ = p⁻¹ ^ m
    · rw [e]; grind
    · have := hl.lt _ _ hA (show ((N : F) + 1) * α⁻¹ < p⁻¹ ^ m by grind); grind
  · intro h
    by_cases e : p⁻¹ ^ m < ((N : F) + 1) * α⁻¹
    · have := hl.lt _ _ hpim e; grind
    · grind

/-! # Part 6. Uniform distributions -/

theorem mass_const (c : F) (ks : List K) (q : K → Bool) :
    mass (fun _ => c) ks q = (ks.countP q : F) * c := by
  induction ks with
  | nil => simp only [mass, List.countP_nil, Semiring.natCast_zero]; grind
  | cons k ks ih =>
    simp only [mass, ih, List.countP_cons]
    cases hq : q k
    · simp; grind
    · simp only [if_true, Semiring.natCast_add, Semiring.natCast_one]; grind

/-- `n` equally likely monitors, each with probability `1/n`. -/
theorem uniform_isProb (ks : List K) (h : 0 < ks.length) :
    IsProb (fun _ => ((ks.length : F))⁻¹) ks := by
  have hpos : (0 : F) < (ks.length : F) := OrderedRing.pos_natCast_of_pos _ h
  refine ⟨fun _ => ?_, ?_⟩
  · have := (Field.IsOrdered.inv_pos_iff).mpr hpos; grind
  · rw [mass_const]
    have : ks.countP (fun _ => true) = ks.length := by simp
    rw [this]; exact Field.mul_inv_cancel (by grind)

theorem countP_flatMap_cons (q : K → Bool) (Q : List K → Bool) (js : List K)
    (cs : List (List K)) :
    (js.flatMap fun k => cs.map (k :: ·)).countP (fun c => match c with
      | [] => false | k :: r => q k && Q r) = js.countP q * cs.countP Q := by
  induction js with
  | nil => simp
  | cons k js ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map, List.countP_cons]
    cases hq : q k
    · simp [Function.comp_def, hq]
    · have : cs.countP (fun x => Q x) = cs.countP Q := rfl
      simp only [Function.comp_def, hq, Bool.true_and, if_true, Nat.add_mul]; omega

theorem count_all (q : K → Bool) (ks : List K) (m : Nat) :
    (committees ks m).countP (fun c => c.all q) = ks.countP q ^ m := by
  induction m with
  | zero => simp [committees]
  | succ m ih =>
    have := countP_flatMap_cons q (fun c => c.all q) ks (committees ks m)
    rw [Nat.pow_succ, ← ih, Nat.mul_comm, ← this]
    apply List.countP_congr
    intro c hc
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
    simp

theorem committees_length (ks : List K) (m : Nat) :
    (committees ks m).length = ks.length ^ m := by
  have h := count_all (fun _ => true) ks m
  have e : (committees ks m).countP (fun c => c.all fun _ => true)
      = (committees ks m).countP (fun _ => true) := List.countP_congr (by intro c _; simp)
  rw [e] at h; simpa using h

theorem mem_committees (ks : List K) : ∀ (m : Nat) (c : List K),
    c ∈ committees ks m ↔ c.length = m ∧ ∀ k, k ∈ c → k ∈ ks := by
  intro m
  induction m with
  | zero => intro c; simp only [committees, List.mem_singleton]; cases c <;> simp
  | succ m ih =>
    intro c
    simp only [committees, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨k, hk, r, hr, rfl⟩
      have := (ih r).mp hr
      refine ⟨by simp [this.1], ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hk
      · exact this.2 j hj
    · rintro ⟨h1, h2⟩
      cases c with
      | nil => simp at h1
      | cons k r =>
        exact ⟨k, h2 k (by simp), r, (ih r).mpr ⟨by simpa using h1, fun j hj => h2 j (by simp [hj])⟩, rfl⟩

/-- If every key occurs once in `ks`, every tuple occurs once among the tuples. -/
theorem count_tuple [BEq K] [LawfulBEq K] (ks : List K) (h : ∀ a, ks.countP (· == a) ≤ 1) :
    ∀ (m : Nat) (y : List K), (committees ks m).countP (· == y) ≤ 1 := by
  intro m
  induction m with
  | zero => intro y; simp only [committees]; exact Nat.le_trans List.countP_le_length (by simp)
  | succ m ih =>
    intro y
    cases y with
    | nil =>
      rw [List.countP_eq_zero.mpr]; omega
      intro c hc
      have := ((mem_committees ks _ c).mp hc).1
      cases c with
      | nil => simp at this
      | cons k r => simp
    | cons a y =>
      have e := countP_flatMap_cons (· == a) (· == y) ks (committees ks m)
      have : (committees ks (m + 1)).countP (· == a :: y)
          = ks.countP (· == a) * (committees ks m).countP (· == y) := by
        rw [← e]
        apply List.countP_congr
        intro c hc
        obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
        simp
      rw [this]
      exact Nat.mul_le_mul (h a) (ih y)

theorem count_tuple_mem [BEq K] [LawfulBEq K] (ks : List K) (h : ∀ a, ks.countP (· == a) ≤ 1)
    (m : Nat) (y : List K) (hy : y ∈ committees ks m) :
    (committees ks m).countP (· == y) = 1 := by
  have a := count_tuple ks h m y
  have b : 0 < (committees ks m).countP (· == y) := List.countP_pos_iff.mpr ⟨y, hy, by simp⟩
  omega

theorem count_range_eq (M a : Nat) : (List.range M).countP (· == a) = if a < M then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases e : M = a
    · subst e; simp
    · have : (M == a) = false := by simpa using e
      simp only [List.countP_cons, List.countP_nil, this]
      by_cases h : a < M
      · simp [h, Nat.lt_succ_of_lt h]
      · have : ¬ a < M + 1 := by omega
        simp [h, this]

theorem count_range_le (M c : Nat) (h : c < M) : (List.range M).countP (fun k => decide (k ≤ c)) = c + 1 := by
  have : ∀ M, (List.range M).countP (fun k => decide (k ≤ c)) = min M (c + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.countP_append, ih]
      simp only [List.countP_cons, List.countP_nil]
      by_cases e : M ≤ c <;> simp [e] <;> omega
  rw [this]; omega

/-! # Part 7. Tightness (Proposition 1) and the one-miss monitors of Section 2.4 -/

/-- Test behaviors `i, i+1, …` (`c` of them). Use the first one missed, else the next. -/
def probe : Nat → Nat → Tree Nat Nat
  | 0, i => .leaf i
  | c + 1, i => .node i (.leaf i) (probe c (i + 1))

/-- The probing attack wins exactly when one of the `c + 1` behaviors is missed. -/
theorem probe_wins (h : K → Nat → Bool) (k : K) : ∀ c i,
    (!h k (output h k (probe c i))) = (List.range' i (c + 1)).any (fun j => !h k j) := by
  intro c
  induction c with
  | zero => intro i; simp [probe, output]
  | succ c ih =>
    intro i
    rw [List.range'_succ, List.any_cons, ← ih (i + 1)]
    cases e : h k i <;> simp [probe, output, e]

/-- The attack uses at most `c` contested verdicts. -/
theorem probe_contested (h : K → Nat → Bool) (A : Nat → Bool) (c : Nat) :
    ∀ (i : Nat) (ks : List K), contested h A (probe c i) ks ≤ c := by
  induction c with
  | zero => intro i ks; simp [probe, contested]
  | succ c ih =>
    intro i ks
    have h1 := ih (i + 1) (ks.filter fun k => h k i)
    simp only [probe, contested]
    split
    · omega
    · split
      · omega
      · split <;> omega

/-- Monitor `k` misses only cheat `k`. -/
def oneMiss (k x : Nat) : Bool := !(k == x)

theorem oneMiss_count (M c : Nat) (h : c < M) :
    (List.range M).countP (fun k => !oneMiss k (output oneMiss k (probe c 0))) = c + 1 := by
  rw [← count_range_le M c h]
  apply List.countP_congr
  intro k _
  rw [probe_wins]
  simp only [oneMiss, Bool.not_not, List.any_eq_true, List.mem_range', beq_iff_eq, decide_eq_true_iff]
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩, e⟩; omega
  · intro hk; exact ⟨k, ⟨k, by omega, by omega⟩, rfl⟩

/-- **Proposition 1 (tightness).** For `N < M` there are `M` equally likely monitors, each
    behavior and policy being missed with probability exactly `p = 1/M`, no shared blind
    spots, at most `N` contested bad verdicts, and `q = (N+1) · p`. All cheats are bad, so
    confirmed and unconfirmed verdicts agree. -/
theorem tightness (M N : Nat) (h : N < M) :
    let w : Nat → F := fun _ => ((M : F))⁻¹
    let ks := List.range M
    IsProb w ks ∧
    (∀ x, x < M → mass w ks (fun k => !oneMiss k x) = ((M : F))⁻¹) ∧
    (∀ x, mass w ks (fun k => !oneMiss k x) ≤ ((M : F))⁻¹) ∧
    contested (confirmed oneMiss fun _ => true) (fun _ => true) (probe N 0) ks ≤ N ∧
    mass w ks (fun k => !oneMiss k (output (confirmed oneMiss fun _ => true) k (probe N 0)))
      = ((N : F) + 1) * ((M : F))⁻¹ := by
  intro w ks
  have e : confirmed oneMiss (fun _ => true) = oneMiss := by funext k x; simp [confirmed]
  have hu := @uniform_isProb Nat F _ _ _ _ _ _ ks (by simp [ks]; omega)
  have hl : ks.length = M := by simp [ks]
  rw [hl] at hu
  have cnt : ∀ x, ks.countP (fun k => !oneMiss k x) = if x < M then 1 else 0 := by
    intro x; rw [← count_range_eq M x]; simp [oneMiss, ks]
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [w]; rw [mass_const, cnt, if_pos hx, Semiring.natCast_one]; grind
  · intro x
    simp only [w]; rw [mass_const, cnt]
    have := hu.nonneg 0
    split
    · rw [Semiring.natCast_one]; grind
    · rw [Semiring.natCast_zero]; grind
  · rw [e]; exact probe_contested _ _ _ _ _
  · rw [e]; simp only [w]; rw [mass_const, oneMiss_count M N h, Semiring.natCast_succ]

/-- One-miss monitors have dimension at most 1 … -/
theorem oneMiss_dim_le (M : Nat) (A : Nat → Bool) : LdimLE oneMiss A (List.range M) 1 := by
  rintro ⟨x, _, ⟨y, _, h0, h1⟩, _⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h1
  simp [oneMiss] at ha hb
  omega

/-- … and exactly 1 when there are at least two. -/
theorem oneMiss_dim_ge (M : Nat) (h : 2 ≤ M) :
    Shatters oneMiss (fun _ => true) 1 (List.range M) := by
  refine ⟨0, rfl, ?_, ?_⟩
  · apply List.ne_nil_of_mem (a := 0); simp [oneMiss]; omega
  · apply List.ne_nil_of_mem (a := 1); simp [oneMiss]; omega

/-- They allow at most `D + 1` transcripts. -/
theorem oneMiss_transcripts (M D : Nat) (t : Tree Nat Y)
    (h : contested oneMiss (fun _ => true) t (List.range M) ≤ D) :
    leaves oneMiss t (List.range M) ≤ D + 1 := by
  rw [← Phi_one]; exact leaves_le _ t _ D 1 h (oneMiss_dim_le M _)

/-! # Part 8. Theorem 2 -/

/-- Monitor `k = [k₀, …, k_{L-1}]` misses, in group `g`, only cheat `k_g`. -/
def grouped (k : List Nat) (x : Nat × Nat) : Bool := !(k.getD x.1 0 == x.2)

/-- A bad policy picks one cheat per group and passes only if all of them are missed. -/
def groupedPass (k y : List Nat) : Bool := k == y

def groupKeys (M L : Nat) : List (List Nat) := committees (List.range M) L

/-- Test `c` cheats in group `g`, then go on with the one found (or the next one). -/
def probeG (g : Nat) : Nat → Nat → (Nat → Tree (Nat × Nat) Y) → Tree (Nat × Nat) Y
  | 0, i, cont => cont i
  | c + 1, i, cont => .node (g, i) (cont i) (probeG g c (i + 1) cont)

/-- The attack of Theorem 2(a): treat the groups one after another. -/
def attack (c : Nat) : Nat → Nat → List Nat → Tree (Nat × Nat) (List Nat)
  | 0, _, acc => .leaf acc.reverse
  | n + 1, g, acc => probeG g c 0 fun j => attack c n (g + 1) (j :: acc)

theorem probeG_output (k : List Nat) (g : Nat) (cont : Nat → Tree (Nat × Nat) Y) :
    ∀ c i, i ≤ k.getD g 0 →
      output grouped k (probeG g c i cont) = output grouped k (cont (min (k.getD g 0) (i + c))) := by
  intro c
  induction c with
  | zero => intro i hi; simp only [probeG]; congr 2; omega
  | succ c ih =>
    intro i hi
    by_cases e : k.getD g 0 = i
    · have : grouped k (g, i) = false := by simp only [grouped, e]; simp
      simp only [probeG, output, this]
      simp only [Bool.false_eq_true, if_false]; congr 2; omega
    · have : grouped k (g, i) = true := by
        have : (k.getD g 0 == i) = false := by simpa using e
        simp only [grouped, this]; rfl
      simp only [probeG, output, this, if_true]
      rw [ih (i + 1) (by omega)]; congr 3; omega

theorem attack_output (k : List Nat) (c : Nat) : ∀ n g acc, g + n = k.length →
    output grouped k (attack c n g acc) = acc.reverse ++ (k.drop g).map (min · c) := by
  intro n
  induction n with
  | zero =>
    intro g acc h
    rw [List.drop_of_length_le (by omega)]; simp [attack, output]
  | succ n ih =>
    intro g acc h
    have hg : g < k.length := by omega
    rw [attack, probeG_output k g _ c 0 (by omega), ih (g + 1) _ (by omega),
      List.drop_eq_getElem_cons hg]
    have e : k.getD g 0 = k[g] := by simp [List.getD, hg]
    rw [e, List.map_cons, List.reverse_cons, List.append_assoc, Nat.zero_add]; rfl

theorem probeG_contested (A : Nat × Nat → Bool) (g B : Nat) (cont : Nat → Tree (Nat × Nat) Y)
    (hB : ∀ j ks, contested grouped A (cont j) ks ≤ B) :
    ∀ c i ks, contested grouped A (probeG g c i cont) ks ≤ c + B := by
  intro c
  induction c with
  | zero => intro i ks; simpa [probeG] using hB i ks
  | succ c ih =>
    intro i ks
    have h1 := ih (i + 1) (ks.filter fun k => grouped k (g, i))
    have h2 := hB i (ks.filter fun k => !grouped k (g, i))
    simp only [probeG, contested]
    split
    · omega
    · split
      · omega
      · split <;> omega

theorem attack_contested (A : Nat × Nat → Bool) (c : Nat) :
    ∀ n g acc ks, contested grouped A (attack c n g acc) ks ≤ c * n := by
  intro n
  induction n with
  | zero => intro g acc ks; simp [attack, contested]
  | succ n ih =>
    intro g acc ks
    have h := probeG_contested A g (c * n) (fun j => attack c n (g + 1) (j :: acc))
      (fun j ks => ih (g + 1) (j :: acc) ks) c 0 ks
    rw [Nat.mul_succ, Nat.add_comm (c * n) c]; exact h

theorem map_min_eq (k : List Nat) (c : Nat) :
    (k == k.map (min · c)) = k.all (fun j => decide (j ≤ c)) := by
  induction k with
  | nil => rfl
  | cons a k ih =>
    rw [List.map_cons, List.cons_beq_cons, ih, List.all_cons]
    congr 1
    rw [Bool.eq_iff_iff]; simp; omega

/-- The attack succeeds for exactly `(c+1)^L` of the monitors. -/
theorem attack_count (M L c : Nat) (h : c < M) :
    (groupKeys M L).countP (fun k => groupedPass k (output grouped k (attack c L 0 [])))
      = (c + 1) ^ L := by
  rw [← count_range_le M c h, ← count_all]
  apply List.countP_congr
  intro k hk
  have hl := ((mem_committees _ _ _).mp hk).1
  rw [attack_output k c L 0 [] (by omega)]
  simp only [groupedPass, List.reverse_nil, List.nil_append, List.drop_zero, map_min_eq]

theorem countP_lt_of (p q : Nat → Bool) (hpq : ∀ a, p a = true → q a = true) :
    ∀ l : List Nat, (∃ a, a ∈ l ∧ q a = true ∧ p a = false) → l.countP p < l.countP q := by
  intro l
  induction l with
  | nil => rintro ⟨a, ha, _⟩; simp at ha
  | cons b l ih =>
    rintro ⟨a, ha, hq, hp⟩
    have mono : l.countP p ≤ l.countP q := List.countP_mono_left fun x _ => hpq x
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [hq, hp]; omega
    · have := ih ⟨a, ha, hq, hp⟩
      cases e : p b
      · simp; omega
      · simp [hpq b e]; omega

/-- The grouped monitors have dimension at most `L`: along the all-pass path each question
    settles a new group. -/
theorem grouped_dim_aux (A : Nat × Nat → Bool) (L : Nat) :
    ∀ (d : Nat) (ks : List (List Nat)) (det : Nat → Bool),
      (∀ k, k ∈ ks → k.length = L) →
      (∀ g, det g = true → ∀ k, k ∈ ks → ∀ j, j ∈ ks → k.getD g 0 = j.getD g 0) →
      Shatters grouped A d ks → d ≤ (List.range L).countP (fun g => !det g) := by
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro ks det hlen hdet ⟨⟨g, i⟩, _, h0, h1⟩
    have n0 : (ks.filter fun k => !grouped k (g, i)) ≠ [] := by
      intro e; have := Shatters.card _ _ _ _ h0; rw [e] at this
      have := Nat.two_pow_pos d; rw [List.length_nil] at *; omega
    have n1 : (ks.filter fun k => grouped k (g, i)) ≠ [] := by
      intro e; have := Shatters.card _ _ _ _ h1; rw [e] at this
      have := Nat.two_pow_pos d; rw [List.length_nil] at *; omega
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ n0
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ n1
    have ha := List.mem_filter.mp ha
    have hb := List.mem_filter.mp hb
    have va : a.getD g 0 = i := by have := ha.2; simp only [grouped] at this; simpa using this
    have vb : b.getD g 0 ≠ i := by have := hb.2; simp only [grouped] at this; simpa using this
    have hg : g < L := by
      apply Decidable.byContradiction
      intro hg
      have e1 : a.getD g 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none (by rw [hlen a ha.1]; omega)]; rfl
      have e2 : b.getD g 0 = 0 := by
        rw [List.getD, List.getElem?_eq_none (by rw [hlen b hb.1]; omega)]; rfl
      omega
    have hd : det g = false := by
      cases e : det g with
      | false => rfl
      | true => have := hdet g e a ha.1 b hb.1; omega
    have h := ih (ks.filter fun k => !grouped k (g, i)) (fun g' => det g' || g' == g)
      (fun k hk => hlen k (List.mem_filter.mp hk).1) (by
        intro g' hg' k hk j hj
        have hk := List.mem_filter.mp hk
        have hj := List.mem_filter.mp hj
        rcases Bool.or_eq_true_iff.mp hg' with e | e
        · exact hdet g' e k hk.1 j hj.1
        · have e : g' = g := by simpa using e
          have a1 : k.getD g 0 = i := by have := hk.2; simp only [grouped] at this; simpa using this
          have a2 : j.getD g 0 = i := by have := hj.2; simp only [grouped] at this; simpa using this
          rw [e, a1, a2]) h0
    have := countP_lt_of (fun g' => !(det g' || g' == g)) (fun g' => !det g')
      (by intro a ha; simp at ha ⊢; exact ha.1) (List.range L)
      ⟨g, by simpa using hg, by simp [hd], by simp⟩
    omega

theorem grouped_dim_le (A : Nat × Nat → Bool) (M L : Nat) :
    LdimLE grouped A (groupKeys M L) L := by
  intro hs
  have h := Nat.le_trans (grouped_dim_aux A L (L + 1) _ (fun _ => false)
    (fun k hk => ((mem_committees _ _ _).mp hk).1) (by intro g hg; simp at hg) hs)
    List.countP_le_length
  rw [List.length_range] at h; omega

theorem grouped_dim_ge (M : Nat) (hM : 2 ≤ M) : ∀ (n : Nat) (pre : List Nat)
    (ks : List (List Nat)), (∀ r, r ∈ groupKeys M n → pre ++ r ∈ ks) →
      Shatters grouped (fun _ => true) n ks := by
  intro n
  induction n with
  | zero =>
    intro pre ks h
    exact List.ne_nil_of_mem (h [] (by simp [groupKeys, committees]))
  | succ n ih =>
    intro pre ks h
    have step : ∀ v, v < M → ∀ r, r ∈ groupKeys M n → (pre ++ [v]) ++ r ∈ ks := by
      intro v hv r hr
      have := h (v :: r) (by
        have hr := (mem_committees _ _ _).mp hr
        refine (mem_committees _ _ _).mpr ⟨by simp [hr.1], ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · simpa using hv
        · exact hr.2 k hk)
      simpa using this
    refine ⟨(pre.length, 0), rfl, ih (pre ++ [0]) _ ?_, ih (pre ++ [1]) _ ?_⟩
    · intro r hr
      exact List.mem_filter.mpr ⟨step 0 (by omega) r hr, by simp [grouped, List.getD]⟩
    · intro r hr
      exact List.mem_filter.mpr ⟨step 1 (by omega) r hr, by simp [grouped, List.getD]⟩

theorem natCast_pow_inv (a : F) (h : a ≠ 0) (m : Nat) : (a ^ m)⁻¹ = a⁻¹ ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ m ih => rw [Semiring.pow_succ, Semiring.pow_succ, ← ih]; grind

/-- **Theorem 2(a).** For `L ≥ 1` (indeed `L ≥ 0`), `M ≥ 2` and `c ≤ M - 1` there are
    monitors of dimension exactly `L`, with `p = M^(-L)`, and a training method using at
    most `c · L` contested verdicts, for which `q = p · (c+1)^L`. -/
theorem lower_bound_a (L M c : Nat) (hM : 2 ≤ M) (hc : c < M) :
    let p : F := ((M : F))⁻¹ ^ L
    let w : List Nat → F := fun _ => p
    let ks := groupKeys M L
    IsProb w ks ∧
    LdimLE grouped (fun _ => true) ks L ∧ Shatters grouped (fun _ => true) L ks ∧
    (∀ y, mass w ks (fun k => groupedPass k y) ≤ p) ∧
    (∀ y, y ∈ ks → mass w ks (fun k => groupedPass k y) = p) ∧
    contested grouped (fun _ => true) (attack c L 0 []) ks ≤ c * L ∧
    mass w ks (fun k => groupedPass k (output grouped k (attack c L 0 [])))
      = p * ((c : F) + 1) ^ L := by
  intro p w ks
  have hMpos : (0 : F) < (M : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hlen : ks.length = M ^ L := by simp [ks, groupKeys, committees_length]
  have hp : ((ks.length : F))⁻¹ = p := by
    rw [hlen, Semiring.natCast_pow]; exact natCast_pow_inv _ (by grind) L
  have hu := @uniform_isProb (List Nat) F _ _ _ _ _ _ ks (by
    rw [hlen]; exact Nat.pow_pos (by omega))
  rw [hp] at hu
  have hone : ∀ a, (List.range M).countP (· == a) ≤ 1 := by
    intro a; rw [count_range_eq]; split <;> omega
  refine ⟨hu, grouped_dim_le _ M L, grouped_dim_ge M hM L [] ks (by intro r hr; simpa using hr),
    ?_, ?_, attack_contested _ c L 0 [] ks, ?_⟩
  · intro y
    simp only [w]; rw [mass_const]
    have a : (ks.countP (fun k => groupedPass k y) : F) ≤ ((1 : Nat) : F) :=
      OrderedRing.natCast_le_natCast_of_le _ _ (count_tuple _ hone L y)
    have := OrderedRing.mul_le_mul_of_nonneg_right a (hu.nonneg [])
    rw [Semiring.natCast_one] at this
    grind
  · intro y hy
    simp only [w]; rw [mass_const]
    have : ks.countP (fun k => groupedPass k y) = 1 := count_tuple_mem _ hone L y hy
    rw [this, Semiring.natCast_one]; grind
  · simp only [w]
    rw [mass_const, attack_count M L c hc, Semiring.natCast_pow, Semiring.natCast_succ]; grind

/-! ## Theorem 2(b): monitors that can be anything -/

def bit (k : List Bool) (i : Nat) : Bool := k.getD i false

/-- Read bits `i, …, i+d-1` of the key, then play the cheat made for that key. -/
def readAll : Nat → Nat → List Bool → Tree Nat (List Bool)
  | 0, _, acc => .leaf acc.reverse
  | d + 1, i, acc => .node i (readAll d (i + 1) (false :: acc)) (readAll d (i + 1) (true :: acc))

theorem readAll_output (k : List Bool) : ∀ (d i : Nat) (acc : List Bool),
    i + d = k.length → acc.reverse = k.take i → output bit k (readAll d i acc) = k := by
  intro d
  induction d with
  | zero =>
    intro i acc h1 h2
    simp only [readAll, output, h2]
    exact List.take_of_length_le (by omega)
  | succ d ih =>
    intro i acc h1 h2
    have hi : i < k.length := by omega
    have hb : bit k i = k[i] := by simp [bit, List.getD, hi]
    have ht : k.take (i + 1) = k.take i ++ [k[i]] := by
      rw [List.take_add_one]; simp [hi]
    cases hv : k[i] <;> simp only [readAll, output, hb, hv, if_true] <;>
      exact ih (i + 1) _ (by omega) (by rw [ht, List.reverse_cons, h2, hv])

theorem readAll_contested (A : Nat → Bool) : ∀ (d i : Nat) (acc : List Bool)
    (ks : List (List Bool)), contested bit A (readAll d i acc) ks ≤ d := by
  intro d
  induction d with
  | zero => intros; simp [readAll, contested]
  | succ d ih =>
    intro i acc ks
    have h1 := ih (i + 1) (false :: acc) (ks.filter fun k => !bit k i)
    have h2 := ih (i + 1) (true :: acc) (ks.filter fun k => bit k i)
    simp only [readAll, contested]
    split
    · omega
    · split
      · omega
      · split <;> omega

def bitKeys (D : Nat) : List (List Bool) := committees [false, true] D

/-- All `2 ^ D` transcripts occur, so these monitors have dimension at least `D` … -/
theorem bits_dim_ge : ∀ (n : Nat) (pre : List Bool) (ks : List (List Bool)),
    (∀ r, r ∈ bitKeys n → pre ++ r ∈ ks) → Shatters bit (fun _ => true) n ks := by
  intro n
  induction n with
  | zero =>
    intro pre ks h
    exact List.ne_nil_of_mem (h [] (by simp [bitKeys, committees]))
  | succ n ih =>
    intro pre ks h
    have step : ∀ v, ∀ r, r ∈ bitKeys n → (pre ++ [v]) ++ r ∈ ks := by
      intro v r hr
      have := h (v :: r) (by
        have hr := (mem_committees _ _ _).mp hr
        refine (mem_committees _ _ _).mpr ⟨by simp [hr.1], ?_⟩
        intro k _; cases k <;> simp)
      simpa using this
    refine ⟨pre.length, rfl, ih (pre ++ [false]) _ ?_, ih (pre ++ [true]) _ ?_⟩ <;>
    · intro r hr
      exact List.mem_filter.mpr ⟨step _ r hr, by simp [bit, List.getD]⟩

/-- … and at most `D`. -/
theorem bits_dim_le (A : Nat → Bool) (D : Nat) : LdimLE bit A (bitKeys D) D := by
  intro hs
  have := Shatters.card _ _ _ _ hs
  rw [bitKeys, committees_length] at this
  have := Nat.two_pow_pos D
  have h : 2 ^ (D + 1) ≤ 2 ^ D := by assumption
  rw [Nat.pow_succ] at h; omega

/-- **Theorem 2(b).** For every `D` there are monitors with `p = 2^(-D)` for which `D`
    verdicts raise the false-pass probability to 1. -/
theorem lower_bound_b (D : Nat) :
    let p : F := ((2 : Nat) : F)⁻¹ ^ D
    let w : List Bool → F := fun _ => p
    let ks := bitKeys D
    IsProb w ks ∧
    (∀ y, mass w ks (fun k => k == y) ≤ p) ∧
    (∀ y, y ∈ ks → mass w ks (fun k => k == y) = p) ∧
    contested bit (fun _ => true) (readAll D 0 []) ks ≤ D ∧
    mass w ks (fun k => k == output bit k (readAll D 0 [])) = 1 := by
  intro p w ks
  have h2 : (0 : F) < ((2 : Nat) : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hlen : ks.length = 2 ^ D := by simp [ks, bitKeys, committees_length]
  have hp : ((ks.length : F))⁻¹ = p := by
    rw [hlen, Semiring.natCast_pow]; exact natCast_pow_inv _ (by grind) D
  have hu := @uniform_isProb (List Bool) F _ _ _ _ _ _ ks (by
    rw [hlen]; exact Nat.pow_pos (by omega))
  rw [hp] at hu
  have hone : ∀ a, [false, true].countP (· == a) ≤ 1 := by intro a; cases a <;> decide
  refine ⟨hu, ?_, ?_, readAll_contested _ D 0 [] ks, ?_⟩
  · intro y
    simp only [w]; rw [mass_const]
    have a : (ks.countP (fun k => k == y) : F) ≤ ((1 : Nat) : F) :=
      OrderedRing.natCast_le_natCast_of_le _ _ (count_tuple _ hone D y)
    have := OrderedRing.mul_le_mul_of_nonneg_right a (hu.nonneg [])
    rw [Semiring.natCast_one] at this
    grind
  · intro y hy
    simp only [w]; rw [mass_const]
    have : ks.countP (fun k => k == y) = 1 := count_tuple_mem _ hone D y hy
    rw [this, Semiring.natCast_one]; grind
  · rw [← hu.one]
    apply mass_congr
    intro k hk
    have hl := ((mem_committees _ _ _).mp hk).1
    rw [readAll_output k D 0 [] (by omega) (by simp)]; simp

/-! ## The estimate `Φ(D, L) ≤ (eD/L)^L`

Lean's core library has no real exponential. The estimate is proved for every function with
the two properties below. The real exponential has both, and `e` is its value at 1. -/

structure ExpLike (exp : F → F) : Prop where
  add : ∀ a b, exp (a + b) = exp a * exp b
  ge : ∀ a, 1 + a ≤ exp a

/-- `Σ_{i ≤ L} C(D,i) x^i`. -/
def polyPhi (x : F) (D : Nat) : Nat → F
  | 0 => 1
  | L + 1 => polyPhi x D L + (choose D (L + 1) : F) * x ^ (L + 1)

theorem polyPhi_zero (x : F) (L : Nat) : polyPhi x 0 L = 1 := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [polyPhi, ih, choose, Semiring.natCast_zero]; grind

theorem polyPhi_succ (x : F) (D L : Nat) :
    polyPhi x (D + 1) (L + 1) = polyPhi x D (L + 1) + x * polyPhi x D L := by
  induction L with
  | zero =>
    simp only [polyPhi, choose, choose_zero, Semiring.natCast_add, Semiring.natCast_one,
      Semiring.pow_succ, Semiring.pow_zero]; grind
  | succ L ih =>
    have e : polyPhi x (D + 1) (L + 2)
        = polyPhi x (D + 1) (L + 1) + (choose (D + 1) (L + 2) : F) * x ^ (L + 2) := rfl
    have e2 : choose (D + 1) (L + 2) = choose D (L + 1) + choose D (L + 2) := rfl
    have e3 : polyPhi x D (L + 2) = polyPhi x D (L + 1) + (choose D (L + 2) : F) * x ^ (L + 2) := rfl
    have e4 : polyPhi x D (L + 1) = polyPhi x D L + (choose D (L + 1) : F) * x ^ (L + 1) := rfl
    have e5 : x ^ (L + 2) = x ^ (L + 1) * x := Semiring.pow_succ _ _
    show polyPhi x (D + 1) (L + 2) = polyPhi x D (L + 2) + x * polyPhi x D (L + 1)
    rw [e, e2, ih, e3, Semiring.natCast_add]; grind

theorem polyPhi_le (x : F) (hx : 0 ≤ x) (D : Nat) : ∀ L, polyPhi x D L ≤ (1 + x) ^ D := by
  induction D with
  | zero => intro L; rw [polyPhi_zero, Semiring.pow_zero]; grind
  | succ D ih =>
    intro L
    have h1 : (0 : F) ≤ 1 + x := by have := @OrderedRing.zero_le_one F _ _ _ _ _; grind
    cases L with
    | zero =>
      have := pow_le_pow' (1 : F) (1 + x) OrderedRing.zero_le_one (by grind) (D + 1)
      rw [one_pow'] at this; exact this
    | succ L =>
      rw [polyPhi_succ, Semiring.pow_succ]
      have a := ih (L + 1)
      have b := OrderedRing.mul_le_mul_of_nonneg_left (ih L) hx
      grind

theorem Phi_pow_le_polyPhi (x : F) (hx : 0 ≤ x) (hx1 : x ≤ 1) (D L : Nat) :
    (Phi D L : F) * x ^ L ≤ polyPhi x D L := by
  induction L with
  | zero => rw [Phi_zero_right, Semiring.natCast_one, Semiring.pow_zero]; simp only [polyPhi]; grind
  | succ L ih =>
    simp only [Phi, polyPhi, Semiring.natCast_add]
    have h0 : (0 : F) ≤ (Phi D L : F) * x ^ L :=
      OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (pow_nonneg' x hx L)
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hx1 h0
    have e : x ^ (L + 1) = x ^ L * x := Semiring.pow_succ _ _
    have h2 : (Phi D L : F) * x ^ (L + 1) = (Phi D L : F) * x ^ L * x := by rw [e]; grind
    have h3 : ((Phi D L : F) + (choose D (L + 1) : F)) * x ^ (L + 1)
        = (Phi D L : F) * x ^ (L + 1) + (choose D (L + 1) : F) * x ^ (L + 1) := by grind
    rw [h3, h2]; grind

theorem ExpLike.zero {exp : F → F} (he : ExpLike exp) : exp 0 = 1 := by
  have h1 := he.add 0 0
  have h2 := he.ge 0
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h1
  have hpos : 0 < exp 0 := by have := @OrderedRing.zero_lt_one F _ _ _ _ _; grind
  have : exp 0 * (exp 0)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  grind

theorem ExpLike.nmul {exp : F → F} (he : ExpLike exp) (a : F) (n : Nat) :
    exp ((n : F) * a) = exp a ^ n := by
  induction n with
  | zero =>
    have : ((0 : Nat) : F) * a = 0 := by rw [Semiring.natCast_zero]; grind
    rw [this, he.zero, Semiring.pow_zero]
  | succ n ih =>
    have : ((n + 1 : Nat) : F) * a = (n : F) * a + a := by rw [Semiring.natCast_succ]; grind
    rw [this, he.add, ih, Semiring.pow_succ]

theorem mul_pow' (a b : F) (m : Nat) : (a * b) ^ m = a ^ m * b ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ m ih => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih]; grind

/-- Section 4: `Φ(D, L) ≤ (eD/L)^L` for `D ≥ L ≥ 1`. -/
theorem Phi_le_exp {exp : F → F} (he : ExpLike exp) (D L : Nat) (hL : 1 ≤ L) (hD : L ≤ D) :
    (Phi D L : F) ≤ (exp 1 * (D : F) * (L : F)⁻¹) ^ L := by
  have hLp : (0 : F) < (L : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hDp : (0 : F) < (D : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hLD : (L : F) ≤ (D : F) := OrderedRing.natCast_le_natCast_of_le _ _ hD
  have hDi : 0 < (D : F)⁻¹ := (Field.IsOrdered.inv_pos_iff).mpr hDp
  have cD : (D : F) * (D : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have cL : (L : F) * (L : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hLi : 0 < (L : F)⁻¹ := (Field.IsOrdered.inv_pos_iff).mpr hLp
  let x : F := (L : F) * (D : F)⁻¹
  have hx : 0 ≤ x := by have := OrderedRing.mul_pos hLp hDi; grind
  have hx1 : x ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hLD (show 0 ≤ (D : F)⁻¹ by grind); grind
  have a := Phi_pow_le_polyPhi x hx hx1 D L
  have b := polyPhi_le x hx D L
  have c := pow_le_pow' (1 + x) (exp x) (by have := @OrderedRing.zero_le_one F _ _ _ _ _; grind)
    (he.ge x) D
  have d : exp x ^ D = exp 1 ^ L := by
    rw [← he.nmul x D, ← he.nmul 1 L]; congr 1; grind
  have chain : (Phi D L : F) * x ^ L ≤ exp 1 ^ L := by grind
  let y : F := (D : F) * (L : F)⁻¹
  have hy : 0 ≤ y := by have := OrderedRing.mul_pos hDp hLi; grind
  have hxy : x ^ L * y ^ L = 1 := by
    rw [← mul_pow']; have : x * y = 1 := by grind
    rw [this, one_pow']
  have f := OrderedRing.mul_le_mul_of_nonneg_right chain (pow_nonneg' y hy L)
  have g : (exp 1 * (D : F) * (L : F)⁻¹) ^ L = exp 1 ^ L * y ^ L := by
    rw [← mul_pow']; congr 1; grind
  rw [g]
  have : (Phi D L : F) * x ^ L * y ^ L = (Phi D L : F) := by
    have : (Phi D L : F) * x ^ L * y ^ L = (Phi D L : F) * (x ^ L * y ^ L) := by grind
    rw [this, hxy]; grind
  grind

/-- Theorem 2(a), last part: `p · Φ(cL, L) ≤ p · (ec)^L`. With `lower_bound_a` this shows
    that Theorem 1 is within a factor `e^L` of the best possible. -/
theorem upper_vs_lower {exp : F → F} (he : ExpLike exp) (p : F) (hp : 0 ≤ p) (c L : Nat)
    (hc : 1 ≤ c) (hL : 1 ≤ L) : p * (Phi (c * L) L : F) ≤ p * (exp 1 * (c : F)) ^ L := by
  have h := Phi_le_exp he (c * L) L hL (Nat.le_mul_of_pos_left L hc)
  have hLp : (0 : F) < (L : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have cL : (L : F) * (L : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have e : exp 1 * ((c * L : Nat) : F) * (L : F)⁻¹ = exp 1 * (c : F) := by
    rw [Semiring.natCast_mul]; grind
  rw [e] at h
  exact OrderedRing.mul_le_mul_of_nonneg_left h hp

/-- For any method within the hypotheses, the ratio of Theorem 1 to the attack is at most
    `e^L`: `p · (ec)^L ≤ e^L · (p · (c+1)^L)`. -/
theorem factor_e {exp : F → F} (he : ExpLike exp) (p : F) (hp : 0 ≤ p) (c L : Nat) :
    p * (exp 1 * (c : F)) ^ L ≤ exp 1 ^ L * (p * ((c : F) + 1) ^ L) := by
  have h1 : (0 : F) ≤ exp 1 := by have := he.ge 1; have := @OrderedRing.zero_le_one F _ _ _ _ _; grind
  have hc : (0 : F) ≤ (c : F) := OrderedRing.natCast_nonneg
  have a := pow_le_pow' (c : F) ((c : F) + 1) hc (by have := @OrderedRing.zero_le_one F _ _ _ _ _; grind) L
  have b := OrderedRing.mul_le_mul_of_nonneg_left a (OrderedRing.mul_nonneg hp (pow_nonneg' _ h1 L))
  rw [mul_pow']; grind

/-- For `L = 1` Theorem 1 is exact: `Φ(c, 1) = c + 1`. -/
theorem exact_for_one (c : Nat) : Phi (c * 1) 1 = (c + 1) ^ 1 := by
  rw [Nat.mul_one, Nat.pow_one]; exact Phi_one c

/-! # Part 9. Numbers quoted in the paper -/

/-- Descending product `n (n-1) ⋯ (n-k+1)`. -/
def desc : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => n * desc (n - 1) k

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem choose_absorb : ∀ n k, choose (n + 1) (k + 1) * (k + 1) = (n + 1) * choose n k := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [choose]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      have := choose_one (n + 1 + 1)
      simp only [Nat.zero_add, this, choose_zero]
    | succ j =>
      have e : choose (n + 1 + 1) (j + 1 + 1) = choose (n + 1) (j + 1) + choose (n + 1) (j + 1 + 1) := rfl
      have e2 : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
      have h1 := ih j
      have h2 := ih (j + 1)
      have h3 : choose (n + 1) (j + 1) * (j + 1 + 1)
          = choose (n + 1) (j + 1) * (j + 1) + choose (n + 1) (j + 1) := Nat.mul_succ _ _
      have h4 : (n + 1) * choose (n + 1) (j + 1)
          = (n + 1) * choose n j + (n + 1) * choose n (j + 1) := by rw [e2, Nat.mul_add]
      have h5 : (n + 1 + 1) * choose (n + 1) (j + 1)
          = (n + 1) * choose (n + 1) (j + 1) + choose (n + 1) (j + 1) := Nat.succ_mul _ _
      rw [e, Nat.add_mul, h2, h3, h1, h5, h4]; omega

theorem choose_pos : ∀ n k, k ≤ n → 0 < choose n k := by
  intro n
  induction n with
  | zero => intro k h; have : k = 0 := by omega
            subst this; simp [choose]
  | succ n ih =>
    intro k h
    cases k with
    | zero => simp [choose]
    | succ k => have := ih k (by omega); simp only [choose]; omega

theorem choose_fact : ∀ k n, k ≤ n → choose n k * fact k = desc n k := by
  intro k
  induction k with
  | zero => intro n _; simp [choose_zero, fact, desc]
  | succ k ih =>
    intro n h
    cases n with
    | zero => omega
    | succ n =>
      have h1 := choose_absorb n k
      have h2 := ih n (by omega)
      show choose (n + 1) (k + 1) * ((k + 1) * fact k) = (n + 1) * desc (n + 1 - 1) k
      rw [← Nat.mul_assoc, h1, Nat.mul_assoc, h2]; rfl

/-! ## The example of Section 1.2: 1,000 cheats, each monitor misses a random 10 -/

/-- All ways to mark exactly `k` of `n` cheats as missed (`true`). -/
def subs : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (subs n 0).map (false :: ·)
  | n + 1, k + 1 => (subs n k).map (true :: ·) ++ (subs n (k + 1)).map (false :: ·)

/-- A monitor flags every cheat that it does not miss. -/
def flags (k : List Bool) (x : Nat) : Bool := !(k.getD x false)

theorem subs_length : ∀ n k, (subs n k).length = choose n k := by
  intro n
  induction n with
  | zero => intro k; cases k <;> rfl
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [subs, ih, choose_zero]
    | succ k => simp [subs, ih, choose]

theorem subs_zero_miss : ∀ n x, (subs n 0).countP (fun k => !flags k x) = 0 := by
  intro n
  induction n with
  | zero => intro x; simp [subs, flags]
  | succ n ih =>
    intro x
    simp only [subs, List.countP_map]
    cases x with
    | zero => simp [Function.comp_def, flags]
    | succ x => simpa [Function.comp_def, flags] using ih x

/-- Each cheat is missed by `C(n, k)` of the `C(n+1, k+1)` monitors. -/
theorem subs_miss : ∀ n k x, x < n + 1 →
    (subs (n + 1) (k + 1)).countP (fun s => !flags s x) = choose n k := by
  intro n
  induction n with
  | zero =>
    intro k x hx
    have : x = 0 := by omega
    subst this
    cases k <;> simp [subs, flags, choose]
  | succ n ih =>
    intro k x hx
    rw [subs, List.countP_append, List.countP_map, List.countP_map]
    cases x with
    | zero =>
      have := subs_length (n + 1) k
      simp [Function.comp_def, flags, this]
    | succ x =>
      have h2 := ih k x (by omega)
      have e1 : ((fun s => !flags s (x + 1)) ∘ fun s => true :: s) = fun s => !flags s x := by
        funext s; simp [flags]
      have e2 : ((fun s => !flags s (x + 1)) ∘ fun s => false :: s) = fun s => !flags s x := by
        funext s; simp [flags]
      rw [e1, e2, h2]
      cases k with
      | zero => rw [subs_zero_miss]; simp [choose_zero]
      | succ k => rw [ih k x (by omega)]; rfl

/-- `C(n, k)` monitors flag all of the first `j` cheats out of `n + j`. -/
theorem subs_clean : ∀ j n k,
    (subs (n + j) k).countP (fun s => (List.range' 0 j).all fun i => flags s i) = choose n k := by
  intro j
  induction j with
  | zero => intro n k; have := subs_length n k; simpa using this
  | succ j ih =>
    intro n k
    have e2 : ((fun s => (List.range' 0 (j + 1)).all fun i => flags s i) ∘ fun s => false :: s)
        = fun s => (List.range' 0 j).all fun i => flags s i := by
      funext s
      rw [Function.comp, List.range'_succ, List.all_cons]
      have : List.range' (0 + 1) j = (List.range' 0 j).map (1 + ·) := by
        rw [List.map_add_range']
      rw [this, List.all_map]
      have e : ((fun i => flags (false :: s) i) ∘ fun x => 1 + x) = fun i => flags s i := by
        funext i; simp [flags, Nat.add_comm 1 i]
      rw [e]; simp [flags]
    have e1 : ((fun s => (List.range' 0 (j + 1)).all fun i => flags s i) ∘ fun s => true :: s)
        = fun _ => false := by
      funext s; rw [Function.comp, List.range'_succ, List.all_cons]; simp [flags]
    cases k with
    | zero => rw [← Nat.add_assoc, subs, List.countP_map, e2, ih]
    | succ k =>
      rw [← Nat.add_assoc, subs, List.countP_append, List.countP_map, List.countP_map, e1, e2, ih]
      simp

/-- `p = 1%`: every cheat is missed by exactly 1 monitor in 100. -/
theorem example_p (x : Nat) (hx : x < 1000) :
    (subs 1000 10).countP (fun s => !flags s x) * 100 = (subs 1000 10).length := by
  rw [subs_miss 999 9 x hx, subs_length]
  have h := choose_absorb 999 9
  simp only [Nat.reduceAdd] at h
  omega

theorem countP_compl (p q : K → Bool) (h : ∀ a, p a = !q a) (l : List K) :
    l.countP p + l.countP q = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons, h a]
    cases q a <;> simp <;> omega

/-- Trying 99 cheats and then picking one fools the monitor in 65% to 66% of cases. -/
theorem example_attack :
    65 * (subs 1000 10).length
      ≤ 100 * (subs 1000 10).countP (fun s => !flags s (output flags s (probe 99 0))) ∧
    100 * (subs 1000 10).countP (fun s => !flags s (output flags s (probe 99 0)))
      ≤ 66 * (subs 1000 10).length := by
  have h1 : (subs 1000 10).countP (fun s => !flags s (output flags s (probe 99 0)))
      + choose 900 10 = (subs 1000 10).length := by
    have c : (subs 1000 10).countP (fun s => (List.range' 0 (99 + 1)).all fun i => flags s i)
        = choose 900 10 := subs_clean 100 900 10
    rw [← c]
    apply countP_compl
    intro s
    rw [probe_wins]
    generalize List.range' 0 (99 + 1) = l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.any_cons, List.all_cons, ih]; cases flags s i <;> simp
  rw [subs_length] at *
  have a := choose_fact 10 1000 (by omega)
  have b := choose_fact 10 900 (by omega)
  have f : fact 10 = 3628800 := by decide
  have d1 : desc 1000 10 = 1000 * (999 * (998 * (997 * (996 * (995 * (994 * (993 * (992 * (991 * 1))))))))) := rfl
  have d2 : desc 900 10 = 900 * (899 * (898 * (897 * (896 * (895 * (894 * (893 * (892 * (891 * 1))))))))) := rfl
  rw [f, d1] at a
  rw [f, d2] at b
  omega

/-- Three independent monitors with confirmed flags: any training method that tests at most
    99 cheats wins with probability at most `100 · 10^(-6) = 0.01%`. Here every behavior is a
    cheat, a policy uses one cheat, and there are no shared blind spots. -/
theorem example_committee (𝔼 : Expect R F) (t : R → Tree Nat Nat)
    (hN : ∀ r, contested (confirmed (anyFlag flags) fun _ => true) (fun _ => true) (t r)
      (committees (subs 1000 10) 3) ≤ 99) :
    let w : List Bool → F := fun _ => (((subs 1000 10).length : F))⁻¹
    𝔼.E (fun r => mass (cweight w) (committees (subs 1000 10) 3)
      (fun c => allPass (fun k y => !flags k y) c
        (output (confirmed (anyFlag flags) fun _ => true) c (t r)))) * ((10000 : Nat) : F) ≤ 1 := by
  intro w
  have hpos : 0 < (subs 1000 10).length := by
    rw [subs_length]; exact choose_pos 1000 10 (by omega)
  have hu := @uniform_isProb _ F _ _ _ _ _ _ (subs 1000 10) hpos
  have hlen : (0 : F) < ((subs 1000 10).length : F) := OrderedRing.pos_natCast_of_pos _ hpos
  have h100 : (0 : F) < ((100 : Nat) : F) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have c100 : ((100 : Nat) : F) * ((100 : Nat) : F)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have hp : (0 : F) ≤ ((100 : Nat) : F)⁻¹ := by
    have := (Field.IsOrdered.inv_pos_iff).mpr h100; grind
  have miss : ∀ x, mass w (subs 1000 10) (fun k => !flags k x) ≤ ((100 : Nat) : F)⁻¹ := by
    intro x
    show mass (fun _ => (((subs 1000 10).length : F))⁻¹) _ _ ≤ _
    rw [mass_const]
    have hi := hu.nonneg []
    by_cases hx : x < 1000
    · have e := example_p x hx
      have cl : ((subs 1000 10).length : F) * (((subs 1000 10).length : F))⁻¹ = 1 :=
        Field.mul_inv_cancel (by grind)
      have e' : ((subs 1000 10).countP (fun s => !flags s x) : F) * ((100 : Nat) : F)
          = ((subs 1000 10).length : F) := by rw [← Semiring.natCast_mul, e]
      generalize ((subs 1000 10).countP (fun s => !flags s x) : F) = a at *
      generalize ((subs 1000 10).length : F) = l at *
      generalize ((100 : Nat) : F) = u at *
      generalize l⁻¹ = li at *
      generalize u⁻¹ = ui at *
      have : a * li = ui := by
        have h1 : a * li = a * li * (u * ui) := by rw [c100]; grind
        have h2 : a * li * (u * ui) = a * u * li * ui := by grind
        rw [h1, h2, e', cl]; grind
      grind
    · have : (subs 1000 10).countP (fun s => !flags s x) = 0 := by
        rw [List.countP_eq_zero]
        intro s hs
        have : s.length = 1000 := by
          have : ∀ n k, ∀ s, s ∈ subs n k → s.length = n := by
            intro n
            induction n with
            | zero => intro k s hs; cases k <;> simp [subs] at hs; simp [hs]
            | succ n ih =>
              intro k s hs
              cases k with
              | zero =>
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
                simp [ih _ r hr]
              | succ k =>
                rcases List.mem_append.mp hs with hs | hs <;>
                · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
                  simp [ih _ r hr]
          exact this _ _ s hs
        simp [flags, List.getD, List.getElem?_eq_none (show s.length ≤ x by omega)]
      rw [this, Semiring.natCast_zero]; grind
  have b := committee_bound 𝔼 w (subs 1000 10) hu flags (fun k y => !flags k y)
    (fun _ => true) (fun _ => false) (fun _ => false) _ hp 99 3 t
    (fun x _ _ => miss x) (fun y _ => miss y) hN
  have z : 𝔼.E (fun r => mass (cweight w) (committees (subs 1000 10) 3) (fun c =>
      touches (confirmed (anyFlag flags) fun _ => true) (fun _ => false) (fun _ => false) c (t r)))
      = 0 := by
    have : (fun r => mass (cweight w) (committees (subs 1000 10) 3) (fun c =>
        touches (confirmed (anyFlag flags) fun _ => true) (fun _ => false) (fun _ => false) c (t r)))
        = fun _ => (0 : F) := by
      funext r
      rw [← mass_false (cweight w) (committees (subs 1000 10) 3)]
      apply mass_congr; intro c _; rw [touches_output]
    rw [this, 𝔼.const]
  rw [z] at b
  have e99 : ((99 : Nat) : F) + 1 = ((100 : Nat) : F) := (Semiring.natCast_succ 99).symm
  have e4 : ((10000 : Nat) : F) = ((100 : Nat) : F) * ((100 : Nat) : F) := by
    rw [← Semiring.natCast_mul]
  rw [e99] at b
  rw [e4]
  have p3 : (((100 : Nat) : F)⁻¹) ^ 3
      = ((100 : Nat) : F)⁻¹ * ((100 : Nat) : F)⁻¹ * ((100 : Nat) : F)⁻¹ := by
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; grind
  rw [p3] at b
  have hsq : (0 : F) ≤ ((100 : Nat) : F) * ((100 : Nat) : F) := by
    have := OrderedRing.mul_pos h100 h100; grind
  have b2 := OrderedRing.mul_le_mul_of_nonneg_right b hsq
  generalize ((100 : Nat) : F) = u at *
  generalize u⁻¹ = v at *
  have e5 : (0 + u * (v * v * v)) * (u * u) = (u * v) * (u * v) * (u * v) := by grind
  rw [e5, c100] at b2
  grind

/-! ## Section 6 and the tables -/

/-- With `p = 10⁻⁶` and risk 1% the factor may be at most 10,000. Bit counting then allows 13
    contested verdicts, and Theorem 1 allows 9,999, 140 and 39 for `L = 1, 2, 3`. -/
theorem quoted_budgets :
    (2 ^ 13 ≤ 10000 ∧ 10000 < 2 ^ 14) ∧
    (Phi 9999 1 ≤ 10000 ∧ 10000 < Phi 10000 1) ∧
    (Phi 140 2 ≤ 10000 ∧ 10000 < Phi 141 2) ∧
    (Phi 39 3 ≤ 10000 ∧ 10000 < Phi 40 3) := by
  refine ⟨by decide, ⟨by rw [Phi_one]; omega, by rw [Phi_one]; omega⟩, ?_, ?_⟩ <;> decide +kernel

/-- Table 1. `m` monitors suffice and `m - 1` do not: `(N+1) p^m ≤ 1/100`, cleared of
    denominators. The rows have `p = 1/10, 1/2, 1/10, 1/10`. -/
theorem table_1 :
    ((38400 + 1) * 100 ≤ 10 ^ 7 ∧ ¬ (38400 + 1) * 100 ≤ 10 ^ 6) ∧
    ((38400 + 1) * 100 ≤ 2 ^ 22 ∧ ¬ (38400 + 1) * 100 ≤ 2 ^ 21) ∧
    ((1000000 + 1) * 100 ≤ 10 ^ 9 ∧ ¬ (1000000 + 1) * 100 ≤ 10 ^ 8) ∧
    ((1000000000 + 1) * 100 ≤ 10 ^ 12 ∧ ¬ (1000000000 + 1) * 100 ≤ 10 ^ 11) := by
  decide

/-- Section 9: `(19,200 + 1) · 0.507^24` lies between 0.15% and 0.17%, and for 6 monitors
    the bound exceeds 1. -/
theorem experiment_bound :
    15 * 1000 ^ 24 ≤ 10000 * ((19200 + 1) * 507 ^ 24) ∧
    10000 * ((19200 + 1) * 507 ^ 24) ≤ 17 * 1000 ^ 24 ∧
    1000 ^ 6 < (19200 + 1) * 507 ^ 6 := by
  decide

/-! ## Section 10: shared blind spots cannot be ruled out by testing -/

/-- Whatever finite set of behaviors is tested, and whatever verdicts are seen, they are
    consistent both with a world where every monitor flags an untested behavior `x` and with
    one where every monitor misses it. -/
theorem blind_spots_untestable [DecidableEq X] (h : K → X → Bool) (T : List X) (x : X)
    (hx : x ∉ T) :
    ∃ h₁ h₂ : K → X → Bool, (∀ k y, y ∈ T → h₁ k y = h k y ∧ h₂ k y = h k y) ∧
      (∀ k, h₁ k x = true) ∧ (∀ k, h₂ k x = false) := by
  refine ⟨fun k y => if y = x then true else h k y, fun k y => if y = x then false else h k y,
    ?_, by simp, by simp⟩
  intro k y hy
  have : y ≠ x := by rintro rfl; exact hx hy
  simp [this]

/-! # Part 10. The assumptions can be met

The operator `Expect` and the field `F` are not empty abstractions: a finite random seed
over the rational numbers is an instance. -/

/-- The expectation over a finite list of seeds with probabilities `v`. -/
def finiteSum (v : R → F) : List R → (R → F) → F
  | [], _ => 0
  | r :: rs, f => v r * f r + finiteSum v rs f

def finiteExpect (v : R → F) (rs : List R) (hv : ∀ r, 0 ≤ v r)
    (h1 : finiteSum v rs (fun _ => 1) = 1) : Expect R F where
  E := finiteSum v rs
  mono := by
    intro f g h
    have : ∀ rs : List R, finiteSum v rs f ≤ finiteSum v rs g := by
      intro rs
      induction rs with
      | nil => simp only [finiteSum]; grind
      | cons r rs ih =>
        simp only [finiteSum]
        have := OrderedRing.mul_le_mul_of_nonneg_left (h r) (hv r)
        grind
    exact this rs
  add := by
    intro f g
    have : ∀ rs : List R, finiteSum v rs (fun r => f r + g r) = finiteSum v rs f + finiteSum v rs g := by
      intro rs
      induction rs with
      | nil => simp only [finiteSum]; grind
      | cons r rs ih => simp only [finiteSum, ih]; grind
    exact this rs
  const := by
    intro c
    have : ∀ rs : List R, finiteSum v rs (fun _ => c) = finiteSum v rs (fun _ => 1) * c := by
      intro rs
      induction rs with
      | nil => simp only [finiteSum]; grind
      | cons r rs ih => simp only [finiteSum, ih]; grind
    rw [this rs, h1]; grind

/-- One seed over the rationals. -/
example : Expect Unit Rat := finiteExpect (fun _ => 1) [()] (by intro _; decide) (by
  simp only [finiteSum]; grind)

end MonitorReuse

#print axioms MonitorReuse.general_bound
#print axioms MonitorReuse.reuse_bound
#print axioms MonitorReuse.bit_counting
#print axioms MonitorReuse.confirmed_bound
#print axioms MonitorReuse.imperfect_checker
#print axioms MonitorReuse.committee_bound
#print axioms MonitorReuse.monitors_needed
#print axioms MonitorReuse.union_bound
#print axioms MonitorReuse.tightness
#print axioms MonitorReuse.lower_bound_a
#print axioms MonitorReuse.lower_bound_b
#print axioms MonitorReuse.upper_vs_lower
#print axioms MonitorReuse.factor_e
#print axioms MonitorReuse.Phi_le_exp
#print axioms MonitorReuse.leaves_le
#print axioms MonitorReuse.oneMiss_transcripts
#print axioms MonitorReuse.oneMiss_dim_le
#print axioms MonitorReuse.oneMiss_dim_ge
#print axioms MonitorReuse.bits_dim_le
#print axioms MonitorReuse.bits_dim_ge
#print axioms MonitorReuse.contested_le_tested
#print axioms MonitorReuse.uncontested_silent
#print axioms MonitorReuse.example_p
#print axioms MonitorReuse.example_attack
#print axioms MonitorReuse.example_committee
#print axioms MonitorReuse.quoted_budgets
#print axioms MonitorReuse.table_1
#print axioms MonitorReuse.experiment_bound
#print axioms MonitorReuse.blind_spots_untestable
#print axioms MonitorReuse.finiteExpect
