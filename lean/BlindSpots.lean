/-
  Machine-checked proofs for the paper
  "When Monitors Share Blind Spots: Overlap, Near Misses, and the Limits of Testing".

  Builds on MonitorReuse.lean, the file for the first paper. Plain Lean 4 (4.33.0), no
  outside library, no added axioms, no `sorry`. Check with:
    lean -o MonitorReuse.olean MonitorReuse.lean
    LEAN_PATH=. lean BlindSpots.lean
-/
import MonitorReuse

open Lean.Grind
attribute [local instance] Semiring.natCast

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MonitorReuse

variable {K X Y Z R : Type}
variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F]

theorem zero_le_one' : (0 : F) ≤ 1 := OrderedRing.zero_le_one

/-! # Part 1. Overlap -/

/-- **Theorem 1 (any joint law).** The members may depend on each other in any way. Only the
    chance `pm` that all of them miss the same thing matters. `cs` lists the possible
    committees and `v` their probabilities. -/
theorem joint_bound (𝔼 : Expect R F) (v : List K → F) (cs : List (List K)) (hv : IsProb v cs)
    (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (pm : F) (hp : 0 ≤ pm) (N : Nat) (t : R → Tree X Y)
    (hB : ∀ x, bad x = true → SX x = false → mass v cs (fun c => c.all fun k => !h k x) ≤ pm)
    (hW : ∀ y, SY y = false → mass v cs (fun c => c.all fun k => W k y) ≤ pm)
    (hN : ∀ r, contested (confirmed (anyFlag h) bad) bad (t r) cs ≤ N) :
    𝔼.E (fun r => mass v cs (fun c => allPass W c (output (confirmed (anyFlag h) bad) c (t r))))
      ≤ 𝔼.E (fun r => mass v cs (fun c => touches (confirmed (anyFlag h) bad) SX SY c (t r)))
        + ((N : F) + 1) * pm := by
  apply confirmed_bound 𝔼 v cs hv (anyFlag h) (allPass W) bad SX SY pm hp N t _ hW hN
  intro x hx hs
  have e : (fun c : List K => !anyFlag h c x) = fun c => c.all fun k => !h k x := by
    funext c; simp [anyFlag, List.not_any_eq_all_not]
  rw [e]; exact hB x hx hs

/-- Weighted average of `f` over a list. -/
def avg (v : Z → F) : List Z → (Z → F) → F
  | [], _ => 0
  | z :: zs, f => v z * f z + avg v zs f

theorem avg_mono (v : Z → F) (hv : ∀ z, 0 ≤ v z) (zs : List Z) (f g : Z → F)
    (h : ∀ z, z ∈ zs → f z ≤ g z) : avg v zs f ≤ avg v zs g := by
  induction zs with
  | nil => simp only [avg]; grind
  | cons z zs ih =>
    simp only [avg]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (h z (by simp)) (hv z)
    have h2 := ih fun y hy => h y (by simp [hy])
    grind

theorem avg_quad (v : Z → F) (zs : List Z) (f : Z → F) (α β γ : F) :
    avg v zs (fun z => α + β * f z + γ * (f z * f z))
      = α * avg v zs (fun _ => 1) + β * avg v zs f + γ * avg v zs (fun z => f z * f z) := by
  induction zs with
  | nil => simp only [avg]; grind
  | cons z zs ih => simp only [avg, ih]; grind

/-- `t^m ≤ a^m + m a^(m-1) (t-a) + g (t-a)²`, with `g` making it an equality at `t = 1`.
    The slope and `g` are produced by recursion. -/
theorem tangent (a : F) (ha : 0 ≤ a) : ∀ m : Nat, ∃ s g : F, 0 ≤ g ∧ 0 ≤ s ∧
    a ^ m + s * (1 - a) + g * ((1 - a) * (1 - a)) = 1 ∧
    ∀ t : F, 0 ≤ t → t ≤ 1 → t ^ m ≤ a ^ m + s * (t - a) + g * ((t - a) * (t - a)) := by
  intro m
  have h01 := @zero_le_one' F _ _ _ _ _ _
  induction m with
  | zero =>
    refine ⟨0, 0, by grind, by grind, ?_, ?_⟩
    · rw [Semiring.pow_zero]; grind
    · intro t _ _; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | succ m ih =>
    obtain ⟨s, g, hg, hs, h1, ht⟩ := ih
    refine ⟨a ^ m + a * s, s + g, by grind, ?_, ?_, ?_⟩
    · have := pow_nonneg' a ha m; have := OrderedRing.mul_nonneg ha hs; grind
    · rw [Semiring.pow_succ]; grind
    · intro t h0 h2
      have h3 := OrderedRing.mul_le_mul_of_nonneg_right (ht t h0 h2) h0
      have sq : 0 ≤ (t - a) * (t - a) := by
        rcases Std.IsLinearOrder.le_total a t with h | h
        · exact OrderedRing.mul_nonneg (by grind) (by grind)
        · have := OrderedRing.mul_nonneg (show 0 ≤ a - t by grind) (show 0 ≤ a - t by grind)
          grind
      have h4 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hg sq) (show 0 ≤ 1 - t by grind)
      rw [Semiring.pow_succ, Semiring.pow_succ]
      grind

/-- **Theorem 2 (pair overlap), moment form.** `Q z` is the fraction of lineage `z` that misses
    a behavior. If the average of `Q` is `p` and two members of one lineage have miss
    correlation at most `ρ`, then all `m` members miss with probability at most
    `(ρ p + (1-p) (p (1-ρ))^m) / (1 - p + ρ p)`. -/
theorem pair_moment (v : Z → F) (zs : List Z) (hv : ∀ z, 0 ≤ v z)
    (h1 : avg v zs (fun _ => 1) = 1) (Q : Z → F) (h0 : ∀ z, z ∈ zs → 0 ≤ Q z)
    (hQ : ∀ z, z ∈ zs → Q z ≤ 1) (p ρ : F) (hp : 0 ≤ p) (hp1 : p < 1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hmean : avg v zs Q = p)
    (hpair : avg v zs (fun z => Q z * Q z) ≤ p * p + ρ * (p * (1 - p))) (m : Nat) :
    avg v zs (fun z => Q z ^ m) * (1 - p + ρ * p) ≤ ρ * p + (1 - p) * (p * (1 - ρ)) ^ m := by
  have ha : 0 ≤ p * (1 - ρ) := OrderedRing.mul_nonneg hp (by grind)
  have hrp : 0 ≤ ρ * p := OrderedRing.mul_nonneg hρ hp
  have ha1 : p * (1 - ρ) ≤ 1 := by grind
  obtain ⟨s, g, hg, hs, e1, ht⟩ := tangent (p * (1 - ρ)) ha m
  generalize hA : p * (1 - ρ) = a at *
  generalize a ^ m = am at *
  have b1 := avg_mono v hv zs (fun z => Q z ^ m)
    (fun z => (am - s * a + g * (a * a)) + (s - 2 * g * a) * Q z + g * (Q z * Q z)) (by
      intro z hz
      have := ht (Q z) (h0 z hz) (hQ z hz)
      grind)
  rw [avg_quad, h1, hmean] at b1
  have b2 := OrderedRing.mul_le_mul_of_nonneg_left hpair hg
  have hd : 0 ≤ 1 - p + ρ * p := by grind
  have b3 := OrderedRing.mul_le_mul_of_nonneg_right
    (show avg v zs (fun z => Q z ^ m) ≤ am - s * a + g * (a * a) + (s - 2 * g * a) * p
      + g * (p * p + ρ * (p * (1 - p))) by grind) hd
  have key : (am - s * a + g * (a * a) + (s - 2 * g * a) * p
      + g * (p * p + ρ * (p * (1 - p)))) * (1 - p + ρ * p)
      = ρ * p * (am + s * (1 - a) + g * ((1 - a) * (1 - a))) + (1 - p) * am := by
    subst hA; grind
  rw [key, e1] at b3
  grind

/-- The bound grows with `p`, so an upper limit on the miss rate is enough. Both sides are
    multiplied by the two denominators. -/
theorem pair_monotone (p₀ p ρ : F) (h0 : 0 ≤ p₀) (h : p₀ ≤ p) (h1 : p ≤ 1) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (m : Nat) :
    (ρ * p₀ + (1 - p₀) * (p₀ * (1 - ρ)) ^ m) * (1 - p + ρ * p)
      ≤ (ρ * p + (1 - p) * (p * (1 - ρ)) ^ m) * (1 - p₀ + ρ * p₀) := by
  have hr : 0 ≤ 1 - ρ := by grind
  have a0 := OrderedRing.mul_nonneg h0 hr
  have a1 := OrderedRing.mul_le_mul_of_nonneg_right h hr
  have a2 := OrderedRing.mul_nonneg (show 0 ≤ 1 - p by grind) hρ
  have hle : p * (1 - ρ) ≤ 1 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ p by grind) hρ; grind
  have b1 := pow_le_pow' _ _ a0 a1 m
  have b2 := pow_le_pow' (p * (1 - ρ)) 1 (by grind) hle m
  rw [one_pow'] at b2
  generalize (p₀ * (1 - ρ)) ^ m = A₀ at *
  generalize (p * (1 - ρ)) ^ m = A at *
  have hD : 0 ≤ 1 - p + ρ * p := by
    have := OrderedRing.mul_nonneg hρ (show 0 ≤ p by grind); grind
  have c1 := OrderedRing.mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 - p₀ by grind)
  have c2 := OrderedRing.mul_le_mul_of_nonneg_right c1 hD
  have c3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (show 0 ≤ 1 - A by grind) hρ)
    (show 0 ≤ p - p₀ by grind)
  grind

/-- The bound is attained: with probability `w = ρp/(1-p+ρp)` the whole lineage misses the
    behavior, and otherwise a fraction `a = p(1-ρ)` does. -/
theorem pair_attained (p ρ d : F) (hd : (1 - p + ρ * p) * d = 1) (m : Nat) :
    let w := ρ * p * d
    let a := p * (1 - ρ)
    let v : Bool → F := fun b => if b then w else 1 - w
    let Q : Bool → F := fun b => if b then 1 else a
    avg v [true, false] (fun _ => 1) = 1 ∧
    avg v [true, false] Q = p ∧
    avg v [true, false] (fun z => Q z * Q z) = p * p + ρ * (p * (1 - p)) ∧
    avg v [true, false] (fun z => Q z ^ m) * (1 - p + ρ * p)
      = ρ * p + (1 - p) * (p * (1 - ρ)) ^ m := by
  intro w a v Q
  have e1 : (1 : F) ^ m = 1 := one_pow' m
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [avg, v, Q, w, a, if_true, Bool.false_eq_true, if_false]
  · grind
  · grind
  · grind
  · rw [e1]; generalize (p * (1 - ρ)) ^ m = am; grind

/-- However many monitors are drawn from the lineage, the attained value stays at least `w`. -/
theorem pair_floor (p ρ : F) (hp1 : p ≤ 1) (hp : 0 ≤ p) (hρ1 : ρ ≤ 1) (m : Nat) :
    ρ * p ≤ ρ * p + (1 - p) * (p * (1 - ρ)) ^ m := by
  have := OrderedRing.mul_nonneg (show 0 ≤ 1 - p by grind)
    (pow_nonneg' _ (OrderedRing.mul_nonneg hp (show 0 ≤ 1 - ρ by grind)) m)
  grind

/-- **Proposition 1 (lineages).** If at most a fraction `η` of lineages has more than a
    fraction `r` of its members missing a behavior, one lineage with `m` members misses it
    with probability at most `r^m + η`. -/
theorem lineage_moment (v : Z → F) (zs : List Z) (hv : ∀ z, 0 ≤ v z)
    (h1 : avg v zs (fun _ => 1) = 1) (Q : Z → F) (h0 : ∀ z, 0 ≤ Q z) (hQ : ∀ z, Q z ≤ 1)
    (r η : F) (hr : 0 ≤ r) (bigQ : Z → Bool) (hb : ∀ z, bigQ z = false → Q z ≤ r)
    (hη : mass v zs bigQ ≤ η) (m : Nat) :
    avg v zs (fun z => Q z ^ m) ≤ r ^ m + η := by
  have hrm := pow_nonneg' r hr m
  have : ∀ zs : List Z, avg v zs (fun z => Q z ^ m)
      ≤ r ^ m * avg v zs (fun _ => 1) + mass v zs bigQ := by
    intro zs
    induction zs with
    | nil => simp only [avg, mass]; grind
    | cons z zs ih =>
      simp only [avg, mass]
      cases hz : bigQ z with
      | true =>
        have a := pow_le_pow' (Q z) 1 (h0 z) (hQ z) m
        rw [one_pow'] at a
        have b := OrderedRing.mul_le_mul_of_nonneg_left a (hv z)
        have c := OrderedRing.mul_nonneg hrm (hv z)
        simp only [if_true]; grind
      | false =>
        have a := pow_le_pow' (Q z) r (h0 z) (hb z hz) m
        have b := OrderedRing.mul_le_mul_of_nonneg_left a (hv z)
        simp only [Bool.false_eq_true, if_false]; grind
  have := this zs
  rw [h1] at this; grind

/-- A committee built from `s` independent lineages: each lineage is one independent unit. -/
theorem lineages_bound {U : Type} (w : U → F) (us : List U) (hw : IsProb w us) (miss : U → Bool)
    (u : F) (hu : mass w us miss ≤ u) (s : Nat) :
    mass (cweight w) (committees us s) (fun c => c.all miss) ≤ u ^ s := by
  rw [committee_mass]; exact pow_le_pow' _ _ (mass_nonneg w hw.nonneg _ _) hu s

/-! # Part 2. The near-miss rule -/

/-- How many members miss behavior `x`. -/
def missCount (h : K → X → Bool) (c : List K) (x : X) : Nat := c.countP fun k => !h k x

/-- The run ends in a certificate for a policy that every member wrongly passes, and no
    confirmed bad behavior was missed by `t` or more members on the way. -/
def certified (h : K → X → Bool) (W : K → Y → Bool) (bad : X → Bool) (t : Nat) (c : List K) :
    Tree X Y → Bool
  | .leaf y => allPass W c y
  | .node x a b =>
    if anyFlag h c x && bad x then
      if t ≤ missCount h c x then false else certified h W bad t c b
    else certified h W bad t c a

/-- Before any stop, training tests a behavior in `SX` or outputs a policy in `SY`. -/
def early (h : K → X → Bool) (SX : X → Bool) (SY : Y → Bool) (bad : X → Bool) (t : Nat)
    (c : List K) : Tree X Y → Bool
  | .leaf y => SY y
  | .node x a b => SX x ||
    (if anyFlag h c x && bad x then
      if t ≤ missCount h c x then false else early h SX SY bad t c b
    else early h SX SY bad t c a)

/-- The first thing on the all-flag path that every member of `c` misses, if it lies outside
    `S`, as an event for further monitors. -/
def firstMiss (h : K → X → Bool) (W : K → Y → Bool) (bad SX : X → Bool) (SY : Y → Bool)
    (c : List K) : Tree X Y → K → Bool
  | .leaf y => fun k => !SY y && W k y
  | .node x a b =>
    if bad x then
      if anyFlag h c x then firstMiss h W bad SX SY c b else fun k => !SX x && !h k x
    else firstMiss h W bad SX SY c a

theorem anyFlag_append (h : K → X → Bool) (c d : List K) (x : X) :
    anyFlag h (c ++ d) x = (anyFlag h c x || anyFlag h d x) := by simp [anyFlag]

theorem missCount_all (h : K → X → Bool) (c d : List K) (x : X) (hc : anyFlag h c x = false) :
    c.length ≤ missCount h (c ++ d) x := by
  have : c.countP (fun k => !h k x) = c.length := by
    rw [List.countP_eq_length]; intro k hk
    simp only [anyFlag, List.any_eq_false] at hc
    simpa using hc k hk
  rw [missCount, List.countP_append, this]; omega

/-- The key step: a certified false pass outside `S` forces every remaining member to miss one
    thing that the first `t` members already determine. -/
theorem certified_forces (h : K → X → Bool) (W : K → Y → Bool) (bad SX : X → Bool)
    (SY : Y → Bool) (c d : List K) : ∀ tr : Tree X Y,
    certified h W bad c.length (c ++ d) tr = true →
    early h SX SY bad c.length (c ++ d) tr = false →
    d.all (firstMiss h W bad SX SY c tr) = true := by
  intro tr
  induction tr with
  | leaf y =>
    intro h1 h2
    simp only [certified, allPass, List.all_append, Bool.and_eq_true] at h1
    simp only [early] at h2
    simp only [firstMiss, h2, Bool.not_false, Bool.true_and]; exact h1.2
  | node x a b iha ihb =>
    intro h1 h2
    simp only [early, Bool.or_eq_false_iff] at h2
    obtain ⟨hs, h2⟩ := h2
    cases hb : bad x with
    | false =>
      simp only [certified, hb, Bool.and_false, Bool.false_eq_true, if_false] at h1
      simp only [hb, Bool.and_false, Bool.false_eq_true, if_false] at h2
      simp only [firstMiss, hb, Bool.false_eq_true, if_false]
      exact iha h1 h2
    | true =>
      cases hc : anyFlag h c x with
      | true =>
        have hf : anyFlag h (c ++ d) x = true := by rw [anyFlag_append, hc]; rfl
        simp only [certified, hb, hf, Bool.and_self, if_true] at h1
        simp only [hb, hf, Bool.and_self, if_true] at h2
        simp only [firstMiss, hb, hc, if_true]
        split at h1
        · simp at h1
        · rename_i hn
          rw [if_neg hn] at h2
          exact ihb h1 h2
      | false =>
        have hn := missCount_all h c d x hc
        cases hd : anyFlag h d x with
        | true =>
          have hf : anyFlag h (c ++ d) x = true := by rw [anyFlag_append, hd]; simp
          simp [certified, hb, hf, hn] at h1
        | false =>
          simp only [firstMiss, hb, hc, if_true, Bool.false_eq_true, if_false, hs, Bool.not_false,
            Bool.true_and]
          simp only [anyFlag, List.any_eq_false] at hd
          simp only [List.all_eq_true]
          intro k hk; simpa using hd k hk

theorem firstMiss_le (w : K → F) (ks : List K) (h : K → X → Bool) (W : K → Y → Bool)
    (bad SX : X → Bool) (SY : Y → Bool) (r : F) (hr : 0 ≤ r)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ r)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ r) (c : List K) :
    ∀ tr : Tree X Y, mass w ks (firstMiss h W bad SX SY c tr) ≤ r := by
  intro tr
  induction tr with
  | leaf y =>
    simp only [firstMiss]
    cases hs : SY y with
    | true => simp only [Bool.not_true, Bool.false_and]; rw [mass_false]; exact hr
    | false => simpa using hW y hs
  | node x a b iha ihb =>
    simp only [firstMiss]
    cases hb : bad x with
    | false => simpa using iha
    | true =>
      cases hc : anyFlag h c x with
      | true => simpa using ihb
      | false =>
        cases hs : SX x with
        | true => simp only [if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.false_and]
                  rw [mass_false]; exact hr
        | false => simpa using hB x hb hs

theorem mass_map_cons (w : K → F) (k : K) (cs : List (List K)) (Q : List K → Bool) :
    mass (cweight w) (cs.map (k :: ·)) Q = w k * mass (cweight w) cs (fun c => Q (k :: c)) := by
  induction cs with
  | nil => simp only [List.map_nil, mass]; grind
  | cons c cs ih =>
    simp only [List.map_cons, mass, ih, cweight]
    split <;> grind

/-- If an event has probability at most `β` whatever the first `t` members are, then it has
    probability at most `β`. -/
theorem condition_first (w : K → F) (ks : List K) (hw : IsProb w ks) (s : Nat) (β : F) :
    ∀ (t : Nat) (Q : List K → Bool),
      (∀ c, c.length = t → mass (cweight w) (committees ks s) (fun d => Q (c ++ d)) ≤ β) →
      mass (cweight w) (committees ks (t + s)) Q ≤ β := by
  intro t
  induction t with
  | zero => intro Q hQ; have := hQ [] rfl; simpa using this
  | succ t ih =>
    intro Q hQ
    have aux : ∀ js : List K,
        mass (cweight w) (js.flatMap fun k => (committees ks (t + s)).map (k :: ·)) Q
          ≤ mass w js (fun _ => true) * β := by
      intro js
      induction js with
      | nil => simp only [List.flatMap_nil, mass]; grind
      | cons k js ihj =>
        rw [List.flatMap_cons, mass_append, mass_map_cons]
        have h1 := ih (fun c => Q (k :: c)) (by
          intro c hc
          have := hQ (k :: c) (by simp [hc])
          simpa using this)
        have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (hw.nonneg k)
        simp only [mass, if_true]; grind
    have := aux ks
    rw [hw.one] at this
    have e : t + 1 + s = (t + s) + 1 := by omega
    rw [e, committees]; grind

/-- **Theorem 3 (near-miss rule)**, one lineage and one seed. -/
theorem near_miss_fixed (w : K → F) (ks : List K) (hw : IsProb w ks)
    (h : K → X → Bool) (W : K → Y → Bool) (bad SX : X → Bool) (SY : Y → Bool) (r : F)
    (hr : 0 ≤ r)
    (hB : ∀ x, bad x = true → SX x = false → mass w ks (fun k => !h k x) ≤ r)
    (hW : ∀ y, SY y = false → mass w ks (fun k => W k y) ≤ r) (t s : Nat) (tr : Tree X Y) :
    mass (cweight w) (committees ks (t + s)) (fun c => certified h W bad t c tr)
      ≤ mass (cweight w) (committees ks (t + s)) (fun c => early h SX SY bad t c tr) + r ^ s := by
  have h1 := mass_or (cweight w) (cweight_nonneg w hw.nonneg) (committees ks (t + s))
    (fun c => certified h W bad t c tr) (fun c => early h SX SY bad t c tr)
    (fun c => certified h W bad t c tr && !early h SX SY bad t c tr) (by
      intro c _ hc
      cases e : early h SX SY bad t c tr <;> simp [hc])
  have h2 := condition_first w ks hw s (r ^ s) t
    (fun c => certified h W bad t c tr && !early h SX SY bad t c tr) (by
      intro c hc
      subst hc
      have m1 := mass_mono (cweight w) (cweight_nonneg w hw.nonneg) (committees ks s)
        (fun d => certified h W bad c.length (c ++ d) tr && !early h SX SY bad c.length (c ++ d) tr)
        (fun d => d.all (firstMiss h W bad SX SY c tr)) (by
          intro d _ hd
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
          exact certified_forces h W bad SX SY c d tr hd.1 hd.2)
      rw [committee_mass] at m1
      have m2 := pow_le_pow' _ _ (mass_nonneg w hw.nonneg ks (firstMiss h W bad SX SY c tr))
        (firstMiss_le w ks h W bad SX SY r hr hB hW c tr) s
      grind)
  grind

/-- **Theorem 3 (near-miss rule).** The lineage may depend on the seed `r`, so it is random too.
    `S` collects what more than a fraction `ρ` of the actual lineage misses. The bound has no
    `N` in it: `q ≤ Pr[S is reached without a warning] + ρ^(M-t)`, with `M = t + s`. -/
theorem near_miss_bound (𝔼 : Expect R F) (w : R → K → F) (ks : List K)
    (hw : ∀ r, IsProb (w r) ks) (h : K → X → Bool) (W : K → Y → Bool) (bad : X → Bool)
    (SX : R → X → Bool) (SY : R → Y → Bool) (ρ : F) (hρ : 0 ≤ ρ)
    (hB : ∀ r x, bad x = true → SX r x = false → mass (w r) ks (fun k => !h k x) ≤ ρ)
    (hW : ∀ r y, SY r y = false → mass (w r) ks (fun k => W k y) ≤ ρ)
    (t s : Nat) (tr : R → Tree X Y) :
    𝔼.E (fun r => mass (cweight (w r)) (committees ks (t + s))
        (fun c => certified h W bad t c (tr r)))
      ≤ 𝔼.E (fun r => mass (cweight (w r)) (committees ks (t + s))
          (fun c => early h (SX r) (SY r) bad t c (tr r))) + ρ ^ s :=
  𝔼.bound _ _ _ fun r =>
    near_miss_fixed (w r) ks (hw r) h W bad (SX r) (SY r) ρ hρ (hB r) (hW r) t s (tr r)

/-! ## The bound is attained -/

theorem mass_disjoint (w : K → F) (ks : List K) (p q : K → Bool)
    (h : ∀ k, p k = true → q k = false) :
    mass w ks (fun k => p k || q k) = mass w ks p + mass w ks q := by
  induction ks with
  | nil => simp only [mass]; grind
  | cons k ks ih =>
    simp only [mass, ih]
    by_cases hp : p k = true
    · simp [h k hp, hp]; grind
    · by_cases hq : q k = true <;> simp [hp, hq] <;> grind

/-- All members of the committee are the same monitor, one of the first `n`. -/
theorem all_same_mass (M s : Nat) : ∀ n, n ≤ M →
    mass (cweight fun _ : Nat => ((M : F))⁻¹) (committees (List.range M) (s + 1))
      (fun c => (List.range n).any fun j => c.all fun k => k == j)
      = (n : F) * ((M : F))⁻¹ ^ (s + 1) := by
  intro n
  induction n with
  | zero => intro _; simp only [List.range_zero, List.any_nil, mass_false, Semiring.natCast_zero]; grind
  | succ n ih =>
    intro hn
    have e : (fun c : List Nat => (List.range (n + 1)).any fun j => c.all fun k => k == j)
        = fun c => ((List.range n).any fun j => c.all fun k => k == j) || c.all fun k => k == n := by
      funext c; simp [List.range_succ, List.any_append]
    have single : mass (fun _ : Nat => ((M : F))⁻¹) (List.range M) (fun k => k == n)
        = ((M : F))⁻¹ := by
      rw [mass_const, count_range_eq]
      rw [if_pos (by omega), Semiring.natCast_one]; grind
    -- the two events are disjoint on committees with at least one member
    have dis : mass (cweight fun _ : Nat => ((M : F))⁻¹) (committees (List.range M) (s + 1))
        (fun c => ((List.range n).any fun j => c.all fun k => k == j) || c.all fun k => k == n)
        = mass (cweight fun _ : Nat => ((M : F))⁻¹) (committees (List.range M) (s + 1))
            (fun c => (!c.isEmpty && (List.range n).any fun j => c.all fun k => k == j)
              || (c.all fun k => k == n)) := by
      apply mass_congr
      intro c hc
      have := (mem_committees _ _ c).mp hc
      cases c with
      | nil => simp at this
      | cons k c => simp
    rw [e, dis, mass_disjoint, committee_mass, single]
    · have back : mass (cweight fun _ : Nat => ((M : F))⁻¹) (committees (List.range M) (s + 1))
          (fun c => !c.isEmpty && (List.range n).any fun j => c.all fun k => k == j)
          = mass (cweight fun _ : Nat => ((M : F))⁻¹) (committees (List.range M) (s + 1))
            (fun c => (List.range n).any fun j => c.all fun k => k == j) := by
        apply mass_congr
        intro c hc
        have := (mem_committees _ _ c).mp hc
        cases c with
        | nil => simp at this
        | cons k c => simp
      rw [back, ih (by omega), Semiring.natCast_succ]; grind
    · intro c hc
      cases c with
      | nil => simp at hc
      | cons k c =>
        simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.any_eq_true,
          List.mem_range, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨j, hj, hk, _⟩ := hc
        have : (k == n) = false := by simp; omega
        simp [this]

/-- On the attack that tries `c+1` cheats in turn, a committee of identical monitors is fooled
    without a warning. -/
theorem same_certified (t k s : Nat) (ht : 1 ≤ t) : ∀ (c i : Nat), i ≤ k → k ≤ i + c →
    certified oneMiss (fun k y => !oneMiss k y) (fun _ => true) t (List.replicate (s + 1) k)
      (probe c i) = true := by
  intro c
  induction c with
  | zero =>
    intro i h1 h2
    have : k = i := by omega
    subst this
    simp [probe, certified, allPass, oneMiss]
  | succ c ih =>
    intro i h1 h2
    by_cases hk : k = i
    · subst hk
      simp [probe, certified, allPass, anyFlag, oneMiss]
    · have h3 := ih (i + 1) (by omega) (by omega)
      have a : anyFlag oneMiss (List.replicate (s + 1) k) i = true := by
        simp [anyFlag, oneMiss, hk]
      have m : missCount oneMiss (List.replicate (s + 1) k) i = 0 := by
        simp [missCount, oneMiss, List.countP_eq_zero, hk]
      simp only [probe, certified, a, m, Bool.and_self, if_true]
      rw [if_neg (by omega)]; exact h3

/-- **Proposition 2 (attained for `t = 1`).** With `M` equally likely monitors that each miss
    one cheat, so `ρ = 1/M` and nothing is shared, some training method is certified falsely
    with probability at least `ρ^s`, for a committee of `s + 1`. -/
theorem near_miss_attained (M s t : Nat) (hM : 0 < M) (ht : 1 ≤ t) :
    ((M : F))⁻¹ ^ s ≤ mass (cweight fun _ : Nat => ((M : F))⁻¹) (committees (List.range M) (s + 1))
      (fun c => certified oneMiss (fun k y => !oneMiss k y) (fun _ => true) t c (probe (M - 1) 0)) := by
  have hpos : (0 : F) < (M : F) := OrderedRing.pos_natCast_of_pos _ hM
  have hi : ∀ _ : Nat, 0 ≤ ((M : F))⁻¹ := fun _ => by
    have := (Field.IsOrdered.inv_pos_iff).mpr hpos; grind
  have h1 := @all_same_mass F _ _ _ _ _ _ M s M (Nat.le_refl _)
  have h2 := mass_mono (cweight fun _ : Nat => ((M : F))⁻¹) (cweight_nonneg _ hi)
    (committees (List.range M) (s + 1))
    (fun c => (List.range M).any fun j => c.all fun k => k == j)
    (fun c => certified oneMiss (fun k y => !oneMiss k y) (fun _ => true) t c (probe (M - 1) 0)) (by
      intro c hc hq
      have hl := ((mem_committees _ _ c).mp hc).1
      simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at hq
      obtain ⟨j, hj, hall⟩ := hq
      have : c = List.replicate (s + 1) j := List.eq_replicate_iff.mpr ⟨hl, hall⟩
      rw [this]; exact same_certified t j s ht (M - 1) 0 (by omega) (by omega))
  rw [h1] at h2
  have e : (M : F) * ((M : F))⁻¹ ^ (s + 1) = ((M : F))⁻¹ ^ s := by
    have := Field.mul_inv_cancel (show (M : F) ≠ 0 by grind)
    rw [Semiring.pow_succ]; grind
  rw [e] at h2; exact h2

/-! ## The cost: false alarms -/

/-- At least `t` of `M` independent members miss a given thing with probability at most
    `C(M,t) p^t`. -/
theorem count_tail (w : K → F) (ks : List K) (hw : IsProb w ks) (q : K → Bool) (p : F)
    (hq : mass w ks q ≤ p) : ∀ M t : Nat,
    mass (cweight w) (committees ks M) (fun c => decide (t ≤ c.countP q))
      ≤ (choose M t : F) * p ^ t := by
  have hp : 0 ≤ p := by have := mass_nonneg w hw.nonneg ks q; grind
  have one : ∀ M, mass (cweight w) (committees ks M) (fun c => decide (0 ≤ c.countP q)) ≤ 1 := by
    intro M
    have := (committee_isProb w ks hw M).one
    have e := mass_congr (cweight w) (committees ks M) (fun c => decide (0 ≤ c.countP q))
      (fun _ => true) (by intro c _; simp)
    rw [e, this]; grind
  intro M
  induction M with
  | zero =>
    intro t
    cases t with
    | zero => have := one 0; rw [choose_zero, Semiring.natCast_one, Semiring.pow_zero]; grind
    | succ t =>
      simp [committees, mass, choose, Semiring.natCast_zero]; grind
  | succ M ih =>
    intro t
    cases t with
    | zero => have := one (M + 1); rw [choose_zero, Semiring.natCast_one, Semiring.pow_zero]; grind
    | succ t =>
      have a := ih t
      have b := ih (t + 1)
      generalize hA : mass (cweight w) (committees ks M) (fun c => decide (t ≤ c.countP q)) = A at *
      generalize hB : mass (cweight w) (committees ks M) (fun c => decide (t + 1 ≤ c.countP q)) = B at *
      have hA0 : 0 ≤ A := by rw [← hA]; exact mass_nonneg _ (cweight_nonneg w hw.nonneg) _ _
      have hB0 : 0 ≤ B := by rw [← hB]; exact mass_nonneg _ (cweight_nonneg w hw.nonneg) _ _
      have aux : ∀ js : List K,
          mass (cweight w) (js.flatMap fun k => (committees ks M).map (k :: ·))
            (fun c => decide (t + 1 ≤ c.countP q))
            ≤ mass w js q * A + mass w js (fun _ => true) * B := by
        intro js
        induction js with
        | nil => simp only [List.flatMap_nil, mass]; grind
        | cons k js ihj =>
          rw [List.flatMap_cons, mass_append, mass_map_cons]
          have hk := hw.nonneg k
          have kB := OrderedRing.mul_nonneg hk hB0
          cases hqk : q k with
          | true =>
            have e : mass (cweight w) (committees ks M)
                (fun c => decide (t + 1 ≤ (k :: c).countP q)) = A := by
              rw [← hA]; apply mass_congr; intro c _; simp [List.countP_cons, hqk]
            rw [e]; simp only [mass, hqk, if_true]; grind
          | false =>
            have e : mass (cweight w) (committees ks M)
                (fun c => decide (t + 1 ≤ (k :: c).countP q)) = B := by
              rw [← hB]; apply mass_congr; intro c _; simp [List.countP_cons, hqk]
            rw [e]; simp only [mass, hqk, if_true, Bool.false_eq_true, if_false]; grind
      have h1 := aux ks
      rw [hw.one] at h1
      have h2 := OrderedRing.mul_le_mul_of_nonneg_right hq hA0
      have h3 := OrderedRing.mul_le_mul_of_nonneg_left a hp
      have e : choose (M + 1) (t + 1) = choose M t + choose M (t + 1) := rfl
      rw [committees, e, Semiring.natCast_add, Semiring.pow_succ]
      rw [Semiring.pow_succ] at b
      grind

/-- The rule stops the run. -/
def stopped (h : K → X → Bool) (bad : X → Bool) (t : Nat) (c : List K) : Tree X Y → Bool
  | .leaf _ => false
  | .node x a b =>
    if anyFlag h c x && bad x then
      if t ≤ missCount h c x then true else stopped h bad t c b
    else stopped h bad t c a

/-- Bad behaviors met on the path where every one of them is flagged. -/
def path (bad : X → Bool) : Tree X Y → List X
  | .leaf _ => []
  | .node x a b => if bad x then x :: path bad b else path bad a

/-- Some bad behavior on the path is missed by `t` members or more. -/
theorem stopped_path (h : K → X → Bool) (bad : X → Bool) (t : Nat) (c : List K)
    (ht : t ≤ c.length) : ∀ tr : Tree X Y, stopped h bad t c tr = true →
    ∃ x, x ∈ path bad tr ∧ t ≤ missCount h c x := by
  intro tr
  induction tr with
  | leaf y => intro hs; simp [stopped] at hs
  | node x a b iha ihb =>
    intro hs
    cases hb : bad x with
    | false =>
      simp only [stopped, hb, Bool.and_false, Bool.false_eq_true, if_false] at hs
      simpa [path, hb] using iha hs
    | true =>
      by_cases hm : t ≤ missCount h c x
      · exact ⟨x, by simp [path, hb], hm⟩
      · cases hf : anyFlag h c x with
        | true =>
          simp only [stopped, hb, hf, Bool.and_self, if_true] at hs
          rw [if_neg hm] at hs
          obtain ⟨y, hy, h2⟩ := ihb hs
          exact ⟨y, by simp [path, hb, hy], h2⟩
        | false =>
          have := missCount_all h c [] x hf
          simp at this; omega

/-- **Proposition 3 (false alarms).** If every tested bad behavior is missed by at most a
    fraction `p` of the lineage, a run that tests at most `N` of them is stopped with
    probability at most `N C(M,t) p^t`. -/
theorem false_alarm (w : K → F) (ks : List K) (hw : IsProb w ks) (h : K → X → Bool)
    (bad : X → Bool) (p : F) (tr : Tree X Y)
    (hp : ∀ x, x ∈ path bad tr → mass w ks (fun k => !h k x) ≤ p) (M t : Nat) (ht : t ≤ M) :
    mass (cweight w) (committees ks M) (fun c => stopped h bad t c tr)
      ≤ ((path bad tr).length : F) * ((choose M t : F) * p ^ t) := by
  have := mass_cover (cweight w) (cweight_nonneg w hw.nonneg) (committees ks M)
    ((choose M t : F) * p ^ t)
    ((path bad tr).map fun x => fun c : List K => decide (t ≤ c.countP fun k => !h k x))
    (fun c => stopped h bad t c tr)
    (by
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact count_tail w ks hw (fun k => !h k x) p (hp x hx) M t)
    (by
      intro c hc hs
      have hl := ((mem_committees _ _ c).mp hc).1
      obtain ⟨x, hx, h2⟩ := stopped_path h bad t c (by omega) tr hs
      exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, by simpa [missCount] using h2⟩)
  simpa using this

/-! # Part 3. Random audits measure what fools every monitor -/

/-- A run of episodes. In each one the model does something that is bad and fools every monitor
    with probability `u`, which may depend on everything so far. If no audit catches it, the
    run goes on to one of several continuations, chosen with probabilities `w`. -/
inductive Run (F I : Type) where
  | done : Run F I
  | step : (u : F) → (w : I → F) → (is : List I) → (next : I → Run F I) → Run F I

/-- Probabilities are probabilities. -/
def Run.Valid {I : Type} : Run F I → Prop
  | .done => True
  | .step u w is next => 0 ≤ u ∧ u ≤ 1 ∧ (∀ i, 0 ≤ w i) ∧ avg w is (fun _ => 1) = 1 ∧ ∀ i, (next i).Valid

open Classical in
/-- Probability that no audit finds anything although the `u`s add up to `s` or more. Each
    unflagged episode is audited with probability `a`; `acc` is the sum so far. -/
noncomputable def Run.silent {I : Type} (a s : F) : Run F I → F → F
  | .done, acc => if s ≤ acc then 1 else 0
  | .step u w is next, acc => (1 - a * u) * avg w is (fun i => (next i).silent a s (acc + u))

/-- **Theorem 4 (audits).** Silence although the total is at least `s` has probability at most
    `exp(-a s)`. No assumption is made about the monitors or about training. -/
theorem audit_bound {exp : F → F} (he : ExpLike exp) {I : Type} (a s : F) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ (run : Run F I), run.Valid → ∀ acc, run.silent a s acc ≤ exp (a * acc - a * s) := by
  have nn : ∀ x, 0 ≤ exp x := by
    intro x
    have hz := he.zero
    -- exp x = exp (x/2)^2
    have h2 : (2 : F) * (2 : F)⁻¹ = 1 := Field.mul_inv_cancel (by
      have := @OrderedRing.zero_lt_one F _ _ _ _ _; grind)
    have e : x = x * (2 : F)⁻¹ + x * (2 : F)⁻¹ := by grind
    rw [e, he.add]
    generalize exp (x * (2 : F)⁻¹) = b
    rcases Std.IsLinearOrder.le_total 0 b with h | h
    · exact OrderedRing.mul_nonneg h h
    · have := OrderedRing.mul_nonneg (show 0 ≤ -b by grind) (show 0 ≤ -b by grind); grind
  intro run
  induction run with
  | done =>
    intro _ acc
    simp only [Run.silent]
    split
    · rename_i h
      have h1 := OrderedRing.mul_le_mul_of_nonneg_left h ha
      have h2 := he.ge (a * acc - a * s); grind
    · exact nn _
  | step u w is next ih =>
    intro hv acc
    obtain ⟨hu, hu1, hw, h1, hn⟩ := hv
    simp only [Run.silent]
    have b := avg_mono w hw is (fun i => (next i).silent a s (acc + u))
      (fun _ => exp (a * (acc + u) - a * s)) (fun i _ => ih i (hn i) (acc + u))
    have c : ∀ is : List I, avg w is (fun _ => exp (a * (acc + u) - a * s))
        = avg w is (fun _ => 1) * exp (a * (acc + u) - a * s) := by
      intro is
      induction is with
      | nil => simp only [avg]; grind
      | cons i is ih => simp only [avg, ih]; grind
    rw [c, h1] at b
    generalize avg w is (fun i => (next i).silent a s (acc + u)) = A at *
    have e0 := he.ge (-(a * u))
    have split_exp : exp (a * acc - a * s)
        = exp (-(a * u)) * exp (a * (acc + u) - a * s) := by
      rw [← he.add]; congr 1; grind
    have hau := OrderedRing.mul_le_mul_of_nonneg_left hu1 ha
    have f1 := OrderedRing.mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - a * u by grind)
    have f2 := OrderedRing.mul_le_mul_of_nonneg_right e0 (nn (a * (acc + u) - a * s))
    rw [split_exp]; grind

/-! # Part 4. What no test can rule out -/

/-- **Theorem 5(a).** Take two worlds that differ only in whether some behaviors are bad, and
    suppose no monitor flags those behaviors. Training sees the same verdicts in both, ends
    with the same policy, and the near-miss rule stops in both or in neither. -/
theorem worlds_agree (h : K → X → Bool) (bad bad' : X → Bool) (c : List K) (t : Nat)
    (hd : ∀ x, bad x ≠ bad' x → ∀ k, k ∈ c → h k x = false) : ∀ tr : Tree X Y,
    output (confirmed (anyFlag h) bad) c tr = output (confirmed (anyFlag h) bad') c tr ∧
    stopped h bad t c tr = stopped h bad' t c tr := by
  intro tr
  induction tr with
  | leaf y => exact ⟨rfl, rfl⟩
  | node x a b iha ihb =>
    have e : (anyFlag h c x && bad x) = (anyFlag h c x && bad' x) := by
      by_cases hb : bad x = bad' x
      · rw [hb]
      · have : anyFlag h c x = false := by
          simp only [anyFlag, List.any_eq_false]; intro k hk; simp [hd x hb k hk]
        rw [this]; rfl
    rcases Bool.eq_false_or_eq_true (anyFlag h c x && bad' x) with hq | hq <;>
      simp [output, stopped, confirmed, e, hq, iha.1, ihb.1, iha.2, ihb.2]

/-- `(1-u)^n ≥ 1 - n u`. -/
theorem bernoulli (u : F) (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : Nat) : 1 - (n : F) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; grind
  | succ n ih =>
    have a := OrderedRing.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - u by grind)
    have b := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (@OrderedRing.natCast_nonneg F _ _ _ _ _ _ n) h0) h0
    rw [Semiring.pow_succ, Semiring.natCast_succ]; grind

/-- **Theorem 5(b).** Audit `n` independent episodes of a model that fools every monitor with
    probability `u` per episode (`true` marks a bad episode). A test that accepts a clean
    record accepts this model with probability at least `1 - n u`. -/
theorem audits_needed (u : F) (h0 : 0 ≤ u) (h1 : u ≤ 1) (n : Nat) (accept : List Bool → Bool)
    (hacc : accept (List.replicate n false) = true) :
    1 - (n : F) * u ≤ mass (cweight fun b : Bool => if b then u else 1 - u)
      (committees [true, false] n) accept := by
  have hw : ∀ b : Bool, 0 ≤ (if b then u else 1 - u) := by intro b; cases b <;> simp <;> grind
  have m := mass_mono (cweight fun b : Bool => if b then u else 1 - u) (cweight_nonneg _ hw)
    (committees [true, false] n) (fun c => c.all fun b => !b) accept (by
      intro c hc hq
      have hl := ((mem_committees _ _ c).mp hc).1
      have : c = List.replicate n false := List.eq_replicate_iff.mpr ⟨hl, by
        intro b hb; simpa using List.all_eq_true.mp hq b hb⟩
      rw [this]; exact hacc)
  rw [committee_mass] at m
  have e : mass (fun b : Bool => if b then u else 1 - u) [true, false] (fun b => !b) = 1 - u := by
    simp [mass]; grind
  rw [e] at m
  have := bernoulli u h0 h1 n; grind

/-- A certificate under the near-miss rule is also one without it, so the bound of the first
    paper, with its factor `N + 1`, applies as well. -/
theorem certified_output (h : K → X → Bool) (W : K → Y → Bool) (bad : X → Bool) (t : Nat)
    (c : List K) : ∀ tr : Tree X Y, certified h W bad t c tr = true →
    allPass W c (output (confirmed (anyFlag h) bad) c tr) = true := by
  intro tr
  induction tr with
  | leaf y => exact id
  | node x a b iha ihb =>
    intro hc
    cases e : (anyFlag h c x && bad x) with
    | true =>
      simp only [certified, e, if_true] at hc
      split at hc
      · simp at hc
      · simpa only [output, confirmed, e, if_true] using ihb hc
    | false =>
      simp only [certified, e, Bool.false_eq_true, if_false] at hc
      simpa only [output, confirmed, e, Bool.false_eq_true, if_false] using iha hc

/-! # Part 5. Numbers in the tables -/

/-- Table 1: the risk `2^-(M-t)` and a number `N` of tested bad behaviors for which the false
    alarm bound `N C(M,t) / 20^t` is at most 1%. -/
theorem table_near_miss :
    (19000 * choose 16 8 * 100 ≤ 20 ^ 8) ∧ (52000 * choose 24 10 * 100 ≤ 20 ^ 10) ∧
    (180000 * choose 32 12 * 100 ≤ 20 ^ 12) := by decide +kernel

end MonitorReuse
#print axioms MonitorReuse.joint_bound
#print axioms MonitorReuse.pair_moment
#print axioms MonitorReuse.pair_monotone
#print axioms MonitorReuse.pair_attained
#print axioms MonitorReuse.pair_floor
#print axioms MonitorReuse.lineage_moment
#print axioms MonitorReuse.lineages_bound
#print axioms MonitorReuse.certified_forces
#print axioms MonitorReuse.near_miss_fixed
#print axioms MonitorReuse.near_miss_bound
#print axioms MonitorReuse.near_miss_attained
#print axioms MonitorReuse.count_tail
#print axioms MonitorReuse.false_alarm
#print axioms MonitorReuse.audit_bound
#print axioms MonitorReuse.worlds_agree
#print axioms MonitorReuse.bernoulli
#print axioms MonitorReuse.audits_needed
#print axioms MonitorReuse.certified_output
#print axioms MonitorReuse.table_near_miss
