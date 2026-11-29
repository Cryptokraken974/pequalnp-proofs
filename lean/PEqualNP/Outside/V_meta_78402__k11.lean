import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78402__k11.Comparison

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 116

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 58 := ((x >>> 58) ^^^ x).setWidth 58
def cuts (ws : List W) : BitVec 58 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 58) ++ (0 : BitVec 58)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 58) (w : W) : Prop :=
  w.getLsbD (58+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 58) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 58+i.val < 116 := by omega
  have hi' : i.val < 116 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 58) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 58)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M120 : ℕ := 0xfffffffffffffffffffffffffffff
def M60 : ℕ := 0x3ffffffffffffff
def P60 : ℕ := 0x400000000000000
def gN : ℕ := 0xffffffffffffffc00000000000000

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 58) x) P60

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Bool.rec (Nat.beq w M60) true (Nat.beq w gN)) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
  (orB (one0 next base pre mid post (Nat.lor a b))
  (orB (one0 next base pre mid post (Nat.land a (Nat.sub M120 b)))
    (one0 next base pre mid post (Nat.land b (Nat.sub M120 a)))))

def reb (pre mid post : List ℕ) (k : List ℕ → Bool) : Bool :=
  revK mid post (fun m => revK pre m k)

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 =>
    orB (Bool.rec false (reb pre mid post (fun r => insK w2 r (fun c => call next c)))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (reb pre mid post (fun r =>
          insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
        (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.lor a b))
  (orB (oneG next extra a b sa sb base pre mid post (Nat.land a (Nat.sub M120 b)))
    (oneG next extra a b sa sb base pre mid post (Nat.land b (Nat.sub M120 a)))))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b, Nat.land a (Nat.sub M120 b), Nat.land b (Nat.sub M120 a)]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf reb
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 58).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or,
    BitVec.toNat_not]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = goal ∨ g = ~~~goal) : nisGoal [g.toNat] = true := by
  rcases hg with rfl | rfl <;> decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = goal ∨ g = ~~~goal) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = goal ∨ t = ~~~goal → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

end Bridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 116 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 116)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 116) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 116) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 116) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#116)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩
def inputs : List W := [0xff8fc79fe33f18b6c36146b08c840, 0xfc7e3e7f1cc4e76d1a8c954621318, 0xe3f1f9e303c3e0d8b45a28c0f0e83, 0x1ff007e0ffc01fc36c01f82d50077, 0xfffe0003fffc001b7f8000b5ff, 0x1fffffffc0000003dbf7faf]

def complementInputs : List W := inputs.map (fun w => ~~~w)

def targetFun (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276676840 * 2 ^ 32 + 4001933448) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_rows : ∀ j : Fin 116,
    targetFun (fun i => (complementInputs.getD i.val 0)[j.val]) = (~~~goal)[j.val] := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ complementInputs, holds inputs.toFinset u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inr rfl⟩)
  have evaluate (k : Fin 116) :
      (gs.foldl step (complementInputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (complementInputs.getD i.val 0)
    have width : complementInputs.length = 6 := rfl
    have same : List.ofFn x = complementInputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < complementInputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (complementInputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample_rows k
  obtain ⟨t,ht,run⟩ := compile gs o hg complementInputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (8 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 0).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 1).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 2).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 3).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 4).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 5).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 6).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 7).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 8).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 9).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 10).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 11).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 12).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 13).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 14).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_15 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 15).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_16 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 16).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_17 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 17).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_18 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 18).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_19 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 19).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_20 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 20).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_21 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 21).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_22 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 22).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_23 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 23).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_24 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 24).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_25 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 25).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_26 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 26).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_27 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 27).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_28 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 28).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_29 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 29).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_30 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 30).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_31 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 31).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_32 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 32).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_33 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 33).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_34 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 34).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_35 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 35).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_36 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 36).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_37 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 37).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_38 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 38).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_39 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 39).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_40 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 40).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_41 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 41).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_42 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 42).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_43 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 43).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_44 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 44).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_45 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 45).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_46 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 46).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_47 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 47).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_48 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 48).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_49 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 49).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_50 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 50).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_51 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 51).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_52 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 52).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_53 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 53).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_54 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 54).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_55 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 55).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_56 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 56).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_57 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 57).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_58 :
    (((allKids 8 (inputs.map BitVec.toNat)).drop 58).take 1).all (dead 8) = true := by
  decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_59 :
    ((allKids 8 (inputs.map BitVec.toNat)).drop 59).all (dead 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kids_ok : (allKids 8 (inputs.map BitVec.toNat)).all (dead 8) = true :=
  all_chunk _ _ 0 1 part_0 (all_chunk _ _ 1 1 part_1 (all_chunk _ _ 2 1 part_2 (all_chunk _ _ 3 1 part_3 (all_chunk _ _ 4 1 part_4 (all_chunk _ _ 5 1 part_5 (all_chunk _ _ 6 1 part_6 (all_chunk _ _ 7 1 part_7 (all_chunk _ _ 8 1 part_8 (all_chunk _ _ 9 1 part_9 (all_chunk _ _ 10 1 part_10 (all_chunk _ _ 11 1 part_11 (all_chunk _ _ 12 1 part_12 (all_chunk _ _ 13 1 part_13 (all_chunk _ _ 14 1 part_14 (all_chunk _ _ 15 1 part_15 (all_chunk _ _ 16 1 part_16 (all_chunk _ _ 17 1 part_17 (all_chunk _ _ 18 1 part_18 (all_chunk _ _ 19 1 part_19 (all_chunk _ _ 20 1 part_20 (all_chunk _ _ 21 1 part_21 (all_chunk _ _ 22 1 part_22 (all_chunk _ _ 23 1 part_23 (all_chunk _ _ 24 1 part_24 (all_chunk _ _ 25 1 part_25 (all_chunk _ _ 26 1 part_26 (all_chunk _ _ 27 1 part_27 (all_chunk _ _ 28 1 part_28 (all_chunk _ _ 29 1 part_29 (all_chunk _ _ 30 1 part_30 (all_chunk _ _ 31 1 part_31 (all_chunk _ _ 32 1 part_32 (all_chunk _ _ 33 1 part_33 (all_chunk _ _ 34 1 part_34 (all_chunk _ _ 35 1 part_35 (all_chunk _ _ 36 1 part_36 (all_chunk _ _ 37 1 part_37 (all_chunk _ _ 38 1 part_38 (all_chunk _ _ 39 1 part_39 (all_chunk _ _ 40 1 part_40 (all_chunk _ _ 41 1 part_41 (all_chunk _ _ 42 1 part_42 (all_chunk _ _ 43 1 part_43 (all_chunk _ _ 44 1 part_44 (all_chunk _ _ 45 1 part_45 (all_chunk _ _ 46 1 part_46 (all_chunk _ _ 47 1 part_47 (all_chunk _ _ 48 1 part_48 (all_chunk _ _ 49 1 part_49 (all_chunk _ _ 50 1 part_50 (all_chunk _ _ 51 1 part_51 (all_chunk _ _ 52 1 part_52 (all_chunk _ _ 53 1 part_53 (all_chunk _ _ 54 1 part_54 (all_chunk _ _ 55 1 part_55 (all_chunk _ _ 56 1 part_56 (all_chunk _ _ 57 1 part_57 (all_chunk _ _ 58 1 part_58 (part_59)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem no_d_binary (t : W) (ht : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 9 inputs.toFinset) : False :=
  refute 8 inputs (by decide) roots_ok kids_ok t ht run

def wgates : List Gate :=
  [⟨.and, [4, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [15, 14]⟩]

def wout : ℕ := 16

theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 ⟨wgates, wout⟩ := by simp [Monotone2, wgates]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wgates, wout⟩ (List.ofFn x) = targetFun x := by
  decide +kernel

end PEqualNP.Outside.V_meta_78402__k11.Comparison

namespace PEqualNP.Outside.V_meta_78402__k11
theorem Comparison :
∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676840 * 2 ^ 32 + 4001933448) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676840 * 2 ^ 32 + 4001933448) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s hs
  obtain ⟨C, hfan, hsz, hev⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have fits : ∀ g' ∈ C.gates, PEqualNP.Outside.V_meta_78402__k11.Comparison.legal g' := fun g' hg' => by
      have h' := hfan g' hg'
      exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h'.1, h'.2⟩
    have short : PEqualNP.Outside.V_meta_78402__k11.Comparison.binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists
        (p := PEqualNP.Outside.V_meta_78402__k11.Comparison.isBinary)).mpr
        ⟨g, mem, by simp [PEqualNP.Outside.V_meta_78402__k11.Comparison.isBinary, op]⟩
    have bound := PEqualNP.Outside.V_meta_78402__k11.Comparison.bound_from_impossible
      9 PEqualNP.Outside.V_meta_78402__k11.Comparison.no_d_binary C.gates C.output fits hev
    have hcsz : C.gates.length ≤ s := hsz
    refine ⟨⟨PEqualNP.Outside.V_meta_78402__k11.Comparison.wgates, PEqualNP.Outside.V_meta_78402__k11.Comparison.wout⟩, PEqualNP.Outside.V_meta_78402__k11.Comparison.witness_mono, ?_, PEqualNP.Outside.V_meta_78402__k11.Comparison.witness_eval⟩
    change 11 ≤ s
    omega
  · refine ⟨C, ?_, hsz, hev⟩
    intro g hg
    obtain ⟨ops, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops ⊢
    rcases ops with h | h | h
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr h, hlen⟩
    · exact False.elim (hasNot ⟨g, hg, h⟩)
end PEqualNP.Outside.V_meta_78402__k11


namespace PEqualNP.Outside.V_meta_78402__k11.Mono

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 154

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 77 := ((x >>> 77) &&& ~~~x).setWidth 77

def cuts (ws : List W) : BitVec 77 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 77) ++ (0 : BitVec 77)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W := [0xffe003fffffffe2484909212424849092, 0x7ff001ffc00000ffe4949292524a49492925, 0x3fffffffe000007ff00093d27a4f49e93d27a4f, 0x3ff800001ffffffff0011e63cc798f31e63cc79, 0x3ff800001fffff800001e3bc778ef1de3bc778e, 0x3fffffffe00000000001fc3f87f0fe1fc3f87f0]

def inputs : List W := rawInputs

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 77) (w : W) : Prop :=
  w.getLsbD (77 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 77) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (77 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (77 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 77, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 77) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 154 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 77)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 154 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 154) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 154) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 154, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 154 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 154 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 154 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 154 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 154) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 154 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def full (x : Fin 6 → Bool) := (18368187167362558088 : ℕ).testBit (tableIndex x)
def inputAt (k : Fin 154) (i : Fin 6) := bit k (rawInputs.getD i.val 0)
theorem input_rows (k : Fin 154) : rawInputs.map (bit k) = List.ofFn (inputAt k) := by
  revert k
  decide +kernel
theorem goal_rows (k : Fin 154) : bit k goal = full (inputAt k) := by
  revert k
  decide +kernel

theorem get_build (C : Circuit) (hg : Monotone2 C)
    (hr : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = full x) :
    build basicOps goal C.gates.length inputs.toFinset := by
  apply compile C.gates C.output hg rawInputs inputs.toFinset
  · intro u hu
    exact .inr (.inr (List.mem_toFinset.mpr hu))
  · intro k
    rw [input_rows,goal_rows]
    exact hr (inputAt k)
theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel


noncomputable section Fast
def M120 : ℕ := 0x3ffffffffffffffffffffffffffffffffffffff
def M60 : ℕ := 0x1fffffffffffffffffff
def P60 : ℕ := 0x20000000000000000000
def gN : ℕ := 0x3ffffffffffffffffffe0000000000000000000

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight x 77) (Nat.sub M120 x)) P60

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w gN) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M60)

def changed (a b w : ℕ) : Bool := !(Nat.beq w a || Nat.beq w b)

def useful (a b w : ℕ) (k : ℕ → Bool) : Bool := Bool.rec false (k w) (changed a b w)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (useful a b (Nat.land a b) (one0 next base pre mid post))
    (useful a b (Nat.lor a b) (one0 next base pre mid post))

def reb (pre mid post : List ℕ) (k : List ℕ → Bool) : Bool :=
  revK mid post (fun m => revK pre m k)

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 =>
    orB (Bool.rec false (reb pre mid post (fun r => insK w2 r (fun c => call next c)))
      (Nat.beq (Nat.lor (nsep w2) base) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK a r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M60))
    (orB (Bool.rec false
        (reb pre mid post (fun r => insK b r (fun r1 => insK w2 r1 (fun c => call next c))))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M60))
      (Bool.rec false
        (reb pre mid post (fun r =>
          insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c)))))
        (Nat.ble 2 extra)))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (useful a b (Nat.land a b) (oneG next extra a b sa sb base pre mid post))
    (useful a b (Nat.lor a b) (oneG next extra a b sa sb base pre mid post))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws



def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  List.filter (changed a b) [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M60 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf reb
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M60 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN useful
  cases h1 : changed a b (Nat.land a b) <;> cases h2 : changed a b (Nat.lor a b) <;>
    simp only [List.filter_cons,h1,h2,Bool.false_eq_true,ite_false,ite_true,List.filter_nil, List.flatMap_cons,List.flatMap_nil,List.any_append,List.any_nil,orB_eq,one0_eq,Bool.or_false,Bool.false_or]


theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN useful
  cases h1 : changed a b (Nat.land a b) <;> cases h2 : changed a b (Nat.lor a b) <;>
    simp only [List.filter_cons,h1,h2,Bool.false_eq_true,ite_false,ite_true,List.filter_nil, List.flatMap_cons,List.flatMap_nil,List.any_append,List.any_nil,orB_eq,oneG_eq,Bool.or_false,Bool.false_or]


def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne60 : (-1 : BitVec 77).toNat = M60 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_mem (a b z : W) (hz : z ∈ basicOps a b) (ha : z ≠ a) (hb : z ≠ b) :
    z.toNat ∈ opsN a.toNat b.toNat := by
  apply List.mem_filter.mpr
  constructor
  · have h : [Nat.land a.toNat b.toNat, Nat.lor a.toNat b.toNat] = (ops a b).map BitVec.toNat := by
      simp only [ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
      rfl
    rw [h]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  · have a' : Nat.beq z.toNat a.toNat = false := by
      cases h : Nat.beq z.toNat a.toNat with
      | false => rfl
      | true => exact False.elim (ha (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)))
    have b' : Nat.beq z.toNat b.toNat = false := by
      cases h : Nat.beq z.toNat b.toNat with
      | false => rfl
      | true => exact False.elim (hb (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true h)))
    simp [changed,a',b']

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = goal) : nisGoal [g.toNat] = true := by
  subst g; decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M60 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M60 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M60 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M60 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne60] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M60 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne60] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = goal) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full (hg ▸ hl2)
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    apply opsN_mem a b z hz
    · rintro rfl; apply hout; rw [hs]; simp
    · rintro rfl; apply hout; rw [hs]; simp
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = goal) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = goal) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M60)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = goal → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full (hg ▸ hl2), negOne60]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

end Bridge
def firsts := allKids 9 (inputs.map BitVec.toNat)
def atFirst (i : ℕ) := firsts.getD i []
def children (i : ℕ) := kidsL 8 (isort (atFirst i))
def noEight (ws : List ℕ) := !(nopt 8 ws)
theorem firstPass (i : ℕ) (h0 : nisGoal (isort (atFirst i)) = false)
    (hs : (children i).all noEight = true) : dead 9 (atFirst i) = true := by
  rw [dead_eq, nopt_succ, h0, Bool.false_or]
  cases h : (kidsL 8 (isort (atFirst i))).any (nopt 8) with
  | false => rfl
  | true =>
    obtain ⟨w,hw,ht⟩ := List.any_eq_true.mp h
    have hf := List.all_eq_true.mp hs w hw
    simp [noEight,ht] at hf
def fwire0 : ℕ := 0x0
def fwire1 : ℕ := 0x40080100200400801
def fwire2 : ℕ := 0x80100200400801002
def fwire3 : ℕ := 0x100200400801002004
def fwire4 : ℕ := 0x400801002004008010
def fwire5 : ℕ := 0x801002004008010020
def fwire6 : ℕ := 0x2004008010020040080
def fwire7 : ℕ := 0x4008010020040080100
def fwire8 : ℕ := 0xffe0000000000000000000
def fwire9 : ℕ := 0x7ff0000000000000000000000
def fwire10 : ℕ := 0x3ff8000000000000000000000000
def fwire11 : ℕ := 0x3ff8000002084108210420841082
def fwire12 : ℕ := 0x3ff800ffe2084108210420841082
def fwire13 : ℕ := 0x3fffff0000400801002004008010
def fwire14 : ℕ := 0x3fffff0002484909212424849092
def fwire15 : ℕ := 0x3fffffffe0400801002004008010
def fwire16 : ℕ := 0x1ffc000000000000000000000000000
def fwire17 : ℕ := 0x1ffc000000000841082104208410821
def fwire18 : ℕ := 0x1ffc000000004108210420841082104
def fwire19 : ℕ := 0x1ffc000000004949292524a49492925
def fwire20 : ℕ := 0x1ffc00000ffe0841082104208410821
def fwire21 : ℕ := 0x1ffc00000ffe4108210420841082104
def fwire22 : ℕ := 0x1fffff800000618c318630c618c3186
def fwire23 : ℕ := 0x1ffffffff0000c4188310620c418831
def fwire24 : ℕ := 0xffe000000000000000000000000000000
def fwire25 : ℕ := 0xffe000000000002404809012024048090
def fwire26 : ℕ := 0xffe00000000ffe2404809012024048090
def fwire27 : ℕ := 0xffe000007ff0000080100200400801002
def fwire28 : ℕ := 0xffe000007ff0002484909212424849092
def fwire29 : ℕ := 0xffe000007ffffe0080100200400801002
def fwire30 : ℕ := 0xffe003ff8000002484909212424849092
def fwire31 : ℕ := 0xffe003fffff0000480901202404809012
def fwire32 : ℕ := 0xffe003fffff0002084108210420841082
def fwire33 : ℕ := 0xffe003fffff0002404809012024048090
def fwire34 : ℕ := 0xffe003fffffffe2484909212424849092
def fwire35 : ℕ := 0xfffffffffffffe2cc598b31662cc598b3
def fwire36 : ℕ := 0xfffffffffffffe658cb19632c658cb196
def fwire37 : ℕ := 0x7ff000000000000000000000000000000000
def fwire38 : ℕ := 0x7ff000000000000000140280500a01402805
def fwire39 : ℕ := 0x7ff000000000000004809012024048090120
def fwire40 : ℕ := 0x7ff000000000000004949292524a49492925
def fwire41 : ℕ := 0x7ff00000000000ffe0140280500a01402805
def fwire42 : ℕ := 0x7ff00000000000ffe4809012024048090120
def fwire43 : ℕ := 0x7ff001ffc000000000941282504a09412825
def fwire44 : ℕ := 0x7ff001ffc000000004148290520a41482905
def fwire45 : ℕ := 0x7ff001ffc000000004849092124248490921
def fwire46 : ℕ := 0x7ff001ffc000000004909212424849092124
def fwire47 : ℕ := 0x7ff001ffc00000ffe4949292524a49492925
def fwire48 : ℕ := 0x7ff001fffff800ffe69cd39a734e69cd39a7
def fwire49 : ℕ := 0x7ff001ffffffffffe4d49a93526a4d49a935
def fwire50 : ℕ := 0x7ffffe000000000006c0d81b03606c0d81b0
def fwire51 : ℕ := 0x7ffffe000007ff00001c0380700e01c03807
def fwire52 : ℕ := 0x7ffffe003fffffffe25c4b89712e25c4b897
def fwire53 : ℕ := 0x7ffffe003fffffffe6c8d91b23646c8d91b2
def fwire54 : ℕ := 0x7fffffffc00000ffe6d4da9b536a6d4da9b5
def fwire55 : ℕ := 0x7fffffffc007ffffe49c9392724e49c93927
def fwire56 : ℕ := 0x7fffffffffffffffe6dcdb9b736e6dcdb9b7
def fwire57 : ℕ := 0x3ff800000000000000000200400801002004008
def fwire58 : ℕ := 0x3ff800000000000000001002004008010020040
def fwire59 : ℕ := 0x3ff800000000000000008010020040080100200
def fwire60 : ℕ := 0x3ff800000000000000008390720e41c8390720e
def fwire61 : ℕ := 0x3ff800000000000000010020040080100200400
def fwire62 : ℕ := 0x3ff800000000000000011c2384708e11c238470
def fwire63 : ℕ := 0x3ff80000000000000001e03c0780f01e03c0780
def fwire64 : ℕ := 0x3ff80000000000000001e3bc778ef1de3bc778e
def fwire65 : ℕ := 0x3ff80000000000000001fc3f87f0fe1fc3f87f0
def fwire66 : ℕ := 0x3ff800000000007ff0001242484909212424849
def fwire67 : ℕ := 0x3ff800000000007ff00093d27a4f49e93d27a4f
def fwire68 : ℕ := 0x3ff800000000007ff0011e63cc798f31e63cc79
def fwire69 : ℕ := 0x3ff800000003ff800000a394728e51ca394728e
def fwire70 : ℕ := 0x3ff800000003ff800001e0bc1782f05e0bc1782
def fwire71 : ℕ := 0x3ff800000003fffff0001642c8590b21642c859
def fwire72 : ℕ := 0x3ff800000003fffff0011c2384708e11c238470
def fwire73 : ℕ := 0x3ff800001ffc00000000c398730e61cc398730e
def fwire74 : ℕ := 0x3ff800001ffc000000011c638c718e31c638c71
def fwire75 : ℕ := 0x3ff800001ffc00000001e13c2784f09e13c2784
def fwire76 : ℕ := 0x3ff800001ffc007ff0001a4348690d21a434869
def fwire77 : ℕ := 0x3ff800001fffff8000010220440881102204408
def fwire78 : ℕ := 0x3ff800001fffff8000010a614c298530a614c29
def fwire79 : ℕ := 0x3ff800001fffff8000011e23c4788f11e23c478
def fwire80 : ℕ := 0x3ff800001fffff80000122a4548a91522a4548a
def fwire81 : ℕ := 0x3ff800001fffff8000014328650ca194328650c
def fwire82 : ℕ := 0x3ff800001fffff80000183b0760ec1d83b0760e
def fwire83 : ℕ := 0x3ff800001fffff800001e23c4788f11e23c4788
def fwire84 : ℕ := 0x3ff800001fffff800001e3bc778ef1de3bc778e
def fwire85 : ℕ := 0x3ff800001fffff800001ebfd7faff5febfd7faf
def fwire86 : ℕ := 0x3ff800001fffff800001ffbff7feffdffbff7fe
def fwire87 : ℕ := 0x3ff800001fffff800fffe3bc778ef1de3bc778e
def fwire88 : ℕ := 0x3ff800001ffffffff0010620c4188310620c418
def fwire89 : ℕ := 0x3ff800001ffffffff00112624c4989312624c49
def fwire90 : ℕ := 0x3ff800001ffffffff0011e63cc798f31e63cc79
def fwire91 : ℕ := 0x3ff800001ffffffff0013ee7dcfb9f73ee7dcfb
def fwire92 : ℕ := 0x3ff800001ffffffff0015f6bed7dafb5f6bed7d
def fwire93 : ℕ := 0x3ff800001ffffffff0019ff3fe7fcff9ff3fe7f
def fwire94 : ℕ := 0x3ff800001ffffffff001e7bcf79ef3de7bcf79e
def fwire95 : ℕ := 0x3ff800001ffffffff001f3fe7fcff9ff3fe7fcf
def fwire96 : ℕ := 0x3ff800001ffffffff001fe7fcff9ff3fe7fcff9
def fwire97 : ℕ := 0x3ff800001ffffffff001fffffffffffffffffff
def fwire98 : ℕ := 0x3ff800001fffffffffff1e63cc798f31e63cc79
def fwire99 : ℕ := 0x3ff800ffe000000000013c2784f09e13c2784f0
def fwire100 : ℕ := 0x3ff800ffe00000000001e43c8790f21e43c8790
def fwire101 : ℕ := 0x3ff800ffe000007ff00012c2584b09612c2584b
def fwire102 : ℕ := 0x3ff800ffe000007ff0008390720e41c8390720e
def fwire103 : ℕ := 0x3ff800ffe003fffffffe36c6d8db1b636c6d8db
def fwire104 : ℕ := 0x3ff800ffe003fffffffea794f29e53ca794f29e
def fwire105 : ℕ := 0x3ff800ffe003ffffffff3ca794f29e53ca794f2
def fwire106 : ℕ := 0x3ff800ffe003ffffffffe4bc9792f25e4bc9792
def fwire107 : ℕ := 0x3ff800ffffffff800001e7bcf79ef3de7bcf79e
def fwire108 : ℕ := 0x3ff800fffffffffff0011ee3dc7b8f71ee3dc7b
def fwire109 : ℕ := 0x3ff800fffffffffff0013e67ccf99f33e67ccf9
def fwire110 : ℕ := 0x3ff800fffffffffff001e3bc778ef1de3bc778e
def fwire111 : ℕ := 0x3ff800ffffffffffffff26a4d49a93526a4d49a
def fwire112 : ℕ := 0x3ff800ffffffffffffff3ee7dcfb9f73ee7dcfb
def fwire113 : ℕ := 0x3ff800ffffffffffffffe7bcf79ef3de7bcf79e
def fwire114 : ℕ := 0x3ff800fffffffffffffffffffffffffffffffff
def fwire115 : ℕ := 0x3fffff0000000000000083d07a0f41e83d07a0f
def fwire116 : ℕ := 0x3fffff000000000000015c2b8570ae15c2b8570
def fwire117 : ℕ := 0x3fffff00000000000001e83d07a0f41e83d07a0
def fwire118 : ℕ := 0x3fffff000000007ff0001342684d09a1342684d
def fwire119 : ℕ := 0x3fffff001ffc00000ffecbd97b2f65ecbd97b2f
def fwire120 : ℕ := 0x3fffff001ffc00000fff5d6bad75aeb5d6bad75
def fwire121 : ℕ := 0x3fffff001ffc00000fffe97d2fa5f4be97d2fa5
def fwire122 : ℕ := 0x3fffff001ffc007ffffe5b4b696d2da5b4b696d
def fwire123 : ℕ := 0x3fffff001fffff800001e3fc7f8ff1fe3fc7f8f
def fwire124 : ℕ := 0x3fffff001fffff800001ebbd77aef5debbd77ae
def fwire125 : ℕ := 0x3fffff001fffff800fff4b696d2da5b4b696d2d
def fwire126 : ℕ := 0x3fffff001fffff800fffebfd7faff5febfd7faf
def fwire127 : ℕ := 0x3fffff001ffffffff0011f63ec7d8fb1f63ec7d
def fwire128 : ℕ := 0x3fffff001ffffffff0015e6bcd79af35e6bcd79
def fwire129 : ℕ := 0x3fffff001fffffffffff5f6bed7dafb5f6bed7d
def fwire130 : ℕ := 0x3fffff001ffffffffffffffffffffffffffffff
def fwire131 : ℕ := 0x3fffffffe000000000009012024048090120240
def fwire132 : ℕ := 0x3fffffffe0000000000091522a4548a91522a45
def fwire133 : ℕ := 0x3fffffffe000000000009392724e49c9392724e
def fwire134 : ℕ := 0x3fffffffe00000000000b41682d05a0b41682d0
def fwire135 : ℕ := 0x3fffffffe00000000000d81b03606c0d81b0360
def fwire136 : ℕ := 0x3fffffffe000000000019c338670ce19c338670
def fwire137 : ℕ := 0x3fffffffe00000000001f03e07c0f81f03e07c0
def fwire138 : ℕ := 0x3fffffffe00000000001fc3f87f0fe1fc3f87f0
def fwire139 : ℕ := 0x3fffffffe00000000001fd7faff5febfd7faff5
def fwire140 : ℕ := 0x3fffffffe00000000001ffbff7feffdffbff7fe
def fwire141 : ℕ := 0x3fffffffe00000000ffffc3f87f0fe1fc3f87f0
def fwire142 : ℕ := 0x3fffffffe000007ff0009092124248490921242
def fwire143 : ℕ := 0x3fffffffe000007ff00092524a4949292524a49
def fwire144 : ℕ := 0x3fffffffe000007ff00093d27a4f49e93d27a4f
def fwire145 : ℕ := 0x3fffffffe000007ff000b7d6fadf5beb7d6fadf
def fwire146 : ℕ := 0x3fffffffe000007ff000dbdb7b6f6dedbdb7b6f
def fwire147 : ℕ := 0x3fffffffe000007ff0019ff3fe7fcff9ff3fe7f
def fwire148 : ℕ := 0x3fffffffe000007ff001f3fe7fcff9ff3fe7fcf
def fwire149 : ℕ := 0x3fffffffe000007ff001fcbf97f2fe5fcbf97f2
def fwire150 : ℕ := 0x3fffffffe000007ff001fe7fcff9ff3fe7fcff9
def fwire151 : ℕ := 0x3fffffffe000007ff001fffffffffffffffffff
def fwire152 : ℕ := 0x3fffffffe000007ffffe93d27a4f49e93d27a4f
def fwire153 : ℕ := 0x3fffffffe003ff800001fcbf97f2fe5fcbf97f2
def fwire154 : ℕ := 0x3fffffffe003fffff00097d2fa5f4be97d2fa5f
def fwire155 : ℕ := 0x3fffffffe003fffff000b3d67acf59eb3d67acf
def fwire156 : ℕ := 0x3fffffffe003fffff001fc3f87f0fe1fc3f87f0
def fwire157 : ℕ := 0x3fffffffe003fffffffeb49692d25a4b49692d2
def fwire158 : ℕ := 0x3fffffffe003fffffffeb7d6fadf5beb7d6fadf
def fwire159 : ℕ := 0x3fffffffe003fffffffffcbf97f2fe5fcbf97f2
def fwire160 : ℕ := 0x3fffffffe003fffffffffffffffffffffffffff
def fwire161 : ℕ := 0x3ffffffffffc00000001fc7f8ff1fe3fc7f8ff1
def fwire162 : ℕ := 0x3ffffffffffc00000001fd3fa7f4fe9fd3fa7f4
def fwire163 : ℕ := 0x3ffffffffffc00000ffed95b2b656cad95b2b65
def fwire164 : ℕ := 0x3ffffffffffc00000ffffd7faff5febfd7faff5
def fwire165 : ℕ := 0x3ffffffffffc007ff0009bd37a6f4de9bd37a6f
def fwire166 : ℕ := 0x3ffffffffffc007ff000d3da7b4f69ed3da7b4f
def fwire167 : ℕ := 0x3ffffffffffc007ffffedbdb7b6f6dedbdb7b6f
def fwire168 : ℕ := 0x3ffffffffffc007ffffffffffffffffffffffff
def fwire169 : ℕ := 0x3fffffffffffff800001f3be77cef9df3be77ce
def fwire170 : ℕ := 0x3fffffffffffff800001fe3fc7f8ff1fe3fc7f8
def fwire171 : ℕ := 0x3fffffffffffff800001ffbff7feffdffbff7fe
def fwire172 : ℕ := 0x3fffffffffffff800ffffffffffffffffffffff
def fwire173 : ℕ := 0x3ffffffffffffffff00193f27e4fc9f93f27e4f
def fwire174 : ℕ := 0x3ffffffffffffffff0019e73ce79cf39e73ce79
def fwire175 : ℕ := 0x3ffffffffffffffff0019ff3fe7fcff9ff3fe7f
def fwire176 : ℕ := 0x3ffffffffffffffff001f3fe7fcff9ff3fe7fcf
def fwire177 : ℕ := 0x3ffffffffffffffff001fe7fcff9ff3fe7fcff9
def fwire178 : ℕ := 0x3ffffffffffffffff001fffffffffffffffffff
def fwire179 : ℕ := 0x3ffffffffffffffffffeffdffbff7feffdffbff
def fwire180 : ℕ := 0x3fffffffffffffffffff7feffdffbff7feffdff
def fwire181 : ℕ := 0x3fffffffffffffffffffbff7feffdffbff7feff
def fwire182 : ℕ := 0x3fffffffffffffffffffdffbff7feffdffbff7f
def fwire183 : ℕ := 0x3fffffffffffffffffffeffdffbff7feffdffbf
def fwire184 : ℕ := 0x3ffffffffffffffffffff7feffdffbff7feffdf
def fwire185 : ℕ := 0x3ffffffffffffffffffffbff7feffdffbff7fef
def fwire186 : ℕ := 0x3ffffffffffffffffffffdffbff7feffdffbff7
def fwire187 : ℕ := 0x3ffffffffffffffffffffeffdffbff7feffdffb
def fwire188 : ℕ := 0x3fffffffffffffffffffff7feffdffbff7feffd
def fwire189 : ℕ := 0x3fffffffffffffffffffffbff7feffdffbff7fe
def bank0 : List ℕ := [fwire0, fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank1 : List ℕ := [fwire0, fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank2 : List ℕ := [fwire0, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank3 : List ℕ := [fwire0, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank4 : List ℕ := [fwire0, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank5 : List ℕ := [fwire0, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank6 : List ℕ := [fwire0, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank7 : List ℕ := [fwire0, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank8 : List ℕ := [fwire0, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank9 : List ℕ := [fwire0, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank10 : List ℕ := [fwire1, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank11 : List ℕ := [fwire1, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank12 : List ℕ := [fwire1, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank13 : List ℕ := [fwire1, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank14 : List ℕ := [fwire2, fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank15 : List ℕ := [fwire2, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank16 : List ℕ := [fwire2, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank17 : List ℕ := [fwire2, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank18 : List ℕ := [fwire3, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank19 : List ℕ := [fwire3, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank20 : List ℕ := [fwire3, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank21 : List ℕ := [fwire3, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank22 : List ℕ := [fwire4, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank23 : List ℕ := [fwire4, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank24 : List ℕ := [fwire4, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank25 : List ℕ := [fwire4, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank26 : List ℕ := [fwire5, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank27 : List ℕ := [fwire5, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank28 : List ℕ := [fwire5, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank29 : List ℕ := [fwire5, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank30 : List ℕ := [fwire6, fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank31 : List ℕ := [fwire6, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank32 : List ℕ := [fwire6, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank33 : List ℕ := [fwire6, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank34 : List ℕ := [fwire7, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank35 : List ℕ := [fwire7, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank36 : List ℕ := [fwire7, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank37 : List ℕ := [fwire7, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank38 : List ℕ := [fwire8, fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank39 : List ℕ := [fwire8, fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank40 : List ℕ := [fwire8, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank41 : List ℕ := [fwire8, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank42 : List ℕ := [fwire8, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank43 : List ℕ := [fwire8, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank44 : List ℕ := [fwire8, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank45 : List ℕ := [fwire8, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank46 : List ℕ := [fwire8, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank47 : List ℕ := [fwire8, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank48 : List ℕ := [fwire8, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank49 : List ℕ := [fwire8, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank50 : List ℕ := [fwire8, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank51 : List ℕ := [fwire8, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank52 : List ℕ := [fwire8, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank53 : List ℕ := [fwire8, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank54 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire87, fwire90, fwire138, fwire144]
def bank55 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank56 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire98, fwire138, fwire144]
def bank57 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank58 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank59 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank60 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank61 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank62 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank63 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire141, fwire144]
def bank64 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank65 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire152]
def bank66 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank67 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank68 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank69 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank70 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank71 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank72 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank73 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank74 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire138, fwire152]
def bank75 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire90, fwire141, fwire144]
def bank76 : List ℕ := [fwire8, fwire34, fwire47, fwire84, fwire98, fwire138, fwire144]
def bank77 : List ℕ := [fwire8, fwire34, fwire47, fwire87, fwire90, fwire138, fwire144]
def bank78 : List ℕ := [fwire8, fwire34, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank79 : List ℕ := [fwire9, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank80 : List ℕ := [fwire9, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank81 : List ℕ := [fwire9, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank82 : List ℕ := [fwire9, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank83 : List ℕ := [fwire10, fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank84 : List ℕ := [fwire10, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank85 : List ℕ := [fwire10, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank86 : List ℕ := [fwire10, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank87 : List ℕ := [fwire10, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank88 : List ℕ := [fwire11, fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank89 : List ℕ := [fwire11, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank90 : List ℕ := [fwire11, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank91 : List ℕ := [fwire11, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank92 : List ℕ := [fwire11, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank93 : List ℕ := [fwire11, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank94 : List ℕ := [fwire11, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank95 : List ℕ := [fwire11, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank96 : List ℕ := [fwire11, fwire34, fwire47, fwire48, fwire84, fwire90, fwire138, fwire144]
def bank97 : List ℕ := [fwire11, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank98 : List ℕ := [fwire11, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank99 : List ℕ := [fwire11, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank100 : List ℕ := [fwire11, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank101 : List ℕ := [fwire11, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank102 : List ℕ := [fwire11, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank103 : List ℕ := [fwire11, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank104 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire91, fwire138, fwire144]
def bank105 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank106 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank107 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank108 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank109 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank110 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank111 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank112 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank113 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire153]
def bank114 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire155]
def bank115 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank116 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank117 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank118 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank119 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank120 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank121 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank122 : List ℕ := [fwire11, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank123 : List ℕ := [fwire11, fwire34, fwire47, fwire90, fwire113, fwire138, fwire144]
def bank124 : List ℕ := [fwire12, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank125 : List ℕ := [fwire12, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank126 : List ℕ := [fwire13, fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank127 : List ℕ := [fwire13, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank128 : List ℕ := [fwire13, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank129 : List ℕ := [fwire13, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank130 : List ℕ := [fwire13, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank131 : List ℕ := [fwire13, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank132 : List ℕ := [fwire13, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank133 : List ℕ := [fwire13, fwire34, fwire47, fwire49, fwire84, fwire90, fwire138, fwire144]
def bank134 : List ℕ := [fwire13, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank135 : List ℕ := [fwire13, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank136 : List ℕ := [fwire13, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank137 : List ℕ := [fwire13, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank138 : List ℕ := [fwire13, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank139 : List ℕ := [fwire13, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank140 : List ℕ := [fwire13, fwire34, fwire47, fwire77, fwire84, fwire138, fwire144]
def bank141 : List ℕ := [fwire13, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank142 : List ℕ := [fwire13, fwire34, fwire47, fwire77, fwire138, fwire144]
def bank143 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire94, fwire138, fwire144]
def bank144 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank145 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank146 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank147 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank148 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank149 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank150 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank151 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank152 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire154]
def bank153 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire156]
def bank154 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank155 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank156 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank157 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank158 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank159 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank160 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank161 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank162 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire90, fwire144, fwire156]
def bank163 : List ℕ := [fwire13, fwire34, fwire47, fwire84, fwire112, fwire138, fwire144]
def bank164 : List ℕ := [fwire14, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank165 : List ℕ := [fwire14, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank166 : List ℕ := [fwire15, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank167 : List ℕ := [fwire15, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank168 : List ℕ := [fwire16, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank169 : List ℕ := [fwire16, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank170 : List ℕ := [fwire16, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank171 : List ℕ := [fwire16, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank172 : List ℕ := [fwire16, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank173 : List ℕ := [fwire17, fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank174 : List ℕ := [fwire17, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank175 : List ℕ := [fwire17, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank176 : List ℕ := [fwire17, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank177 : List ℕ := [fwire17, fwire34, fwire35, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank178 : List ℕ := [fwire17, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank179 : List ℕ := [fwire17, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank180 : List ℕ := [fwire17, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank181 : List ℕ := [fwire17, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank182 : List ℕ := [fwire17, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank183 : List ℕ := [fwire17, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank184 : List ℕ := [fwire17, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank185 : List ℕ := [fwire17, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank186 : List ℕ := [fwire17, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank187 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire85, fwire90, fwire138, fwire144]
def bank188 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank189 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank190 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank191 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank192 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank193 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank194 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank195 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank196 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank197 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank198 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire161]
def bank199 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank200 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire165]
def bank201 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank202 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank203 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank204 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank205 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank206 : List ℕ := [fwire17, fwire34, fwire47, fwire84, fwire129, fwire138, fwire144]
def bank207 : List ℕ := [fwire18, fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank208 : List ℕ := [fwire18, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank209 : List ℕ := [fwire18, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank210 : List ℕ := [fwire18, fwire34, fwire36, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank211 : List ℕ := [fwire18, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank212 : List ℕ := [fwire18, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank213 : List ℕ := [fwire18, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank214 : List ℕ := [fwire18, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank215 : List ℕ := [fwire18, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank216 : List ℕ := [fwire18, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank217 : List ℕ := [fwire18, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank218 : List ℕ := [fwire18, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank219 : List ℕ := [fwire18, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank220 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire92, fwire138, fwire144]
def bank221 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank222 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank223 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank224 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank225 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank226 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank227 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank228 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank229 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank230 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank231 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire162]
def bank232 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank233 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire166]
def bank234 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank235 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank236 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank237 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank238 : List ℕ := [fwire18, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank239 : List ℕ := [fwire18, fwire34, fwire47, fwire90, fwire126, fwire138, fwire144]
def bank240 : List ℕ := [fwire19, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank241 : List ℕ := [fwire19, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank242 : List ℕ := [fwire20, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank243 : List ℕ := [fwire20, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank244 : List ℕ := [fwire21, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank245 : List ℕ := [fwire21, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank246 : List ℕ := [fwire22, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank247 : List ℕ := [fwire22, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank248 : List ℕ := [fwire23, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank249 : List ℕ := [fwire23, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank250 : List ℕ := [fwire24, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank251 : List ℕ := [fwire24, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank252 : List ℕ := [fwire24, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank253 : List ℕ := [fwire24, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank254 : List ℕ := [fwire24, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank255 : List ℕ := [fwire25, fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank256 : List ℕ := [fwire25, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank257 : List ℕ := [fwire25, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank258 : List ℕ := [fwire25, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank259 : List ℕ := [fwire25, fwire34, fwire47, fwire54, fwire84, fwire90, fwire138, fwire144]
def bank260 : List ℕ := [fwire25, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank261 : List ℕ := [fwire25, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank262 : List ℕ := [fwire25, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank263 : List ℕ := [fwire25, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank264 : List ℕ := [fwire25, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank265 : List ℕ := [fwire25, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank266 : List ℕ := [fwire25, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank267 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank268 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire107, fwire138, fwire144]
def bank269 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire109, fwire138, fwire144]
def bank270 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank271 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank272 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank273 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank274 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank275 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank276 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire145]
def bank277 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank278 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank279 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank280 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank281 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank282 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank283 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank284 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank285 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank286 : List ℕ := [fwire25, fwire34, fwire47, fwire84, fwire90, fwire144, fwire159]
def bank287 : List ℕ := [fwire26, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank288 : List ℕ := [fwire26, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank289 : List ℕ := [fwire27, fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank290 : List ℕ := [fwire27, fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank291 : List ℕ := [fwire27, fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank292 : List ℕ := [fwire27, fwire34, fwire47, fwire55, fwire84, fwire90, fwire138, fwire144]
def bank293 : List ℕ := [fwire27, fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank294 : List ℕ := [fwire27, fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank295 : List ℕ := [fwire27, fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank296 : List ℕ := [fwire27, fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank297 : List ℕ := [fwire27, fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank298 : List ℕ := [fwire27, fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank299 : List ℕ := [fwire27, fwire34, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank300 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank301 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire108, fwire138, fwire144]
def bank302 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire110, fwire138, fwire144]
def bank303 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank304 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank305 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank306 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank307 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire131]
def bank308 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138]
def bank309 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank310 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank311 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire149]
def bank312 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank313 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank314 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank315 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank316 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank317 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank318 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank319 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank320 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank321 : List ℕ := [fwire27, fwire34, fwire47, fwire84, fwire90, fwire138, fwire158]
def bank322 : List ℕ := [fwire27, fwire34, fwire47, fwire90, fwire110, fwire138, fwire144]
def bank323 : List ℕ := [fwire28, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank324 : List ℕ := [fwire28, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank325 : List ℕ := [fwire29, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank326 : List ℕ := [fwire29, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank327 : List ℕ := [fwire30, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank328 : List ℕ := [fwire30, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank329 : List ℕ := [fwire31, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank330 : List ℕ := [fwire31, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank331 : List ℕ := [fwire32, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank332 : List ℕ := [fwire32, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank333 : List ℕ := [fwire33, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank334 : List ℕ := [fwire33, fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank335 : List ℕ := [fwire34, fwire35, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank336 : List ℕ := [fwire34, fwire36, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank337 : List ℕ := [fwire34, fwire37, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank338 : List ℕ := [fwire34, fwire37, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank339 : List ℕ := [fwire34, fwire37, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank340 : List ℕ := [fwire34, fwire37, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank341 : List ℕ := [fwire34, fwire37, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank342 : List ℕ := [fwire34, fwire38, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank343 : List ℕ := [fwire34, fwire38, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank344 : List ℕ := [fwire34, fwire38, fwire47, fwire52, fwire84, fwire90, fwire138, fwire144]
def bank345 : List ℕ := [fwire34, fwire38, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank346 : List ℕ := [fwire34, fwire38, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank347 : List ℕ := [fwire34, fwire38, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank348 : List ℕ := [fwire34, fwire38, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank349 : List ℕ := [fwire34, fwire38, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank350 : List ℕ := [fwire34, fwire38, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank351 : List ℕ := [fwire34, fwire38, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank352 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank353 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank354 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank355 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire123, fwire138, fwire144]
def bank356 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank357 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire127, fwire138, fwire144]
def bank358 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank359 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank360 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank361 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire139, fwire144]
def bank362 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank363 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank364 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank365 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank366 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank367 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank368 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank369 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank370 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank371 : List ℕ := [fwire34, fwire38, fwire47, fwire84, fwire90, fwire138, fwire167]
def bank372 : List ℕ := [fwire34, fwire39, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank373 : List ℕ := [fwire34, fwire39, fwire47, fwire53, fwire84, fwire90, fwire138, fwire144]
def bank374 : List ℕ := [fwire34, fwire39, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank375 : List ℕ := [fwire34, fwire39, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank376 : List ℕ := [fwire34, fwire39, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank377 : List ℕ := [fwire34, fwire39, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank378 : List ℕ := [fwire34, fwire39, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank379 : List ℕ := [fwire34, fwire39, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank380 : List ℕ := [fwire34, fwire39, fwire47, fwire77, fwire90, fwire138, fwire144]
def bank381 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank382 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank383 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank384 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire124, fwire138, fwire144]
def bank385 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank386 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire128, fwire138, fwire144]
def bank387 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank388 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank389 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire131, fwire144]
def bank390 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire146]
def bank391 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank392 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank393 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank394 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank395 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank396 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank397 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank398 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank399 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank400 : List ℕ := [fwire34, fwire39, fwire47, fwire84, fwire90, fwire144, fwire164]
def bank401 : List ℕ := [fwire34, fwire40, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank402 : List ℕ := [fwire34, fwire40, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank403 : List ℕ := [fwire34, fwire41, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank404 : List ℕ := [fwire34, fwire41, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank405 : List ℕ := [fwire34, fwire42, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank406 : List ℕ := [fwire34, fwire42, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank407 : List ℕ := [fwire34, fwire43, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank408 : List ℕ := [fwire34, fwire43, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank409 : List ℕ := [fwire34, fwire44, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank410 : List ℕ := [fwire34, fwire44, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank411 : List ℕ := [fwire34, fwire45, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank412 : List ℕ := [fwire34, fwire45, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank413 : List ℕ := [fwire34, fwire46, fwire47, fwire84, fwire90, fwire138, fwire144]
def bank414 : List ℕ := [fwire34, fwire46, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank415 : List ℕ := [fwire34, fwire47, fwire48, fwire84, fwire90, fwire138, fwire144]
def bank416 : List ℕ := [fwire34, fwire47, fwire49, fwire84, fwire90, fwire138, fwire144]
def bank417 : List ℕ := [fwire34, fwire47, fwire50, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank418 : List ℕ := [fwire34, fwire47, fwire50, fwire84, fwire90, fwire138, fwire144]
def bank419 : List ℕ := [fwire34, fwire47, fwire51, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank420 : List ℕ := [fwire34, fwire47, fwire51, fwire84, fwire90, fwire138, fwire144]
def bank421 : List ℕ := [fwire34, fwire47, fwire52, fwire84, fwire90, fwire138, fwire144]
def bank422 : List ℕ := [fwire34, fwire47, fwire53, fwire84, fwire90, fwire138, fwire144]
def bank423 : List ℕ := [fwire34, fwire47, fwire54, fwire84, fwire90, fwire138, fwire144]
def bank424 : List ℕ := [fwire34, fwire47, fwire55, fwire84, fwire90, fwire138, fwire144]
def bank425 : List ℕ := [fwire34, fwire47, fwire56, fwire56, fwire84, fwire90, fwire138, fwire144]
def bank426 : List ℕ := [fwire34, fwire47, fwire56, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank427 : List ℕ := [fwire34, fwire47, fwire56, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank428 : List ℕ := [fwire34, fwire47, fwire56, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank429 : List ℕ := [fwire34, fwire47, fwire56, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank430 : List ℕ := [fwire34, fwire47, fwire56, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank431 : List ℕ := [fwire34, fwire47, fwire56, fwire77, fwire90, fwire138, fwire144]
def bank432 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank433 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank434 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank435 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank436 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank437 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank438 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire131, fwire144]
def bank439 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank440 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank441 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank442 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank443 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank444 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank445 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank446 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank447 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank448 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire179]
def bank449 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire180]
def bank450 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire183]
def bank451 : List ℕ := [fwire34, fwire47, fwire56, fwire84, fwire90, fwire138, fwire144, fwire186]
def bank452 : List ℕ := [fwire34, fwire47, fwire57, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank453 : List ℕ := [fwire34, fwire47, fwire57, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank454 : List ℕ := [fwire34, fwire47, fwire57, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank455 : List ℕ := [fwire34, fwire47, fwire57, fwire77, fwire90, fwire138, fwire144]
def bank456 : List ℕ := [fwire34, fwire47, fwire57, fwire84, fwire90, fwire138, fwire144]
def bank457 : List ℕ := [fwire34, fwire47, fwire58, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank458 : List ℕ := [fwire34, fwire47, fwire58, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank459 : List ℕ := [fwire34, fwire47, fwire58, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank460 : List ℕ := [fwire34, fwire47, fwire58, fwire84, fwire90, fwire131, fwire144]
def bank461 : List ℕ := [fwire34, fwire47, fwire58, fwire84, fwire90, fwire138, fwire144]
def bank462 : List ℕ := [fwire34, fwire47, fwire59, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank463 : List ℕ := [fwire34, fwire47, fwire59, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank464 : List ℕ := [fwire34, fwire47, fwire59, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank465 : List ℕ := [fwire34, fwire47, fwire59, fwire84, fwire90, fwire131, fwire144]
def bank466 : List ℕ := [fwire34, fwire47, fwire59, fwire84, fwire90, fwire138, fwire144]
def bank467 : List ℕ := [fwire34, fwire47, fwire60, fwire60, fwire84, fwire90, fwire138, fwire144]
def bank468 : List ℕ := [fwire34, fwire47, fwire60, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank469 : List ℕ := [fwire34, fwire47, fwire60, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank470 : List ℕ := [fwire34, fwire47, fwire60, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank471 : List ℕ := [fwire34, fwire47, fwire60, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank472 : List ℕ := [fwire34, fwire47, fwire60, fwire77, fwire90, fwire138, fwire144]
def bank473 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire93, fwire138, fwire144]
def bank474 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank475 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire104, fwire138, fwire144]
def bank476 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank477 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank478 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire119, fwire138, fwire144]
def bank479 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank480 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank481 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank482 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire131, fwire144]
def bank483 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire140, fwire144]
def bank484 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank485 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank486 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank487 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank488 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank489 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank490 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank491 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank492 : List ℕ := [fwire34, fwire47, fwire60, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank493 : List ℕ := [fwire34, fwire47, fwire61, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank494 : List ℕ := [fwire34, fwire47, fwire61, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank495 : List ℕ := [fwire34, fwire47, fwire61, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank496 : List ℕ := [fwire34, fwire47, fwire61, fwire77, fwire90, fwire138, fwire144]
def bank497 : List ℕ := [fwire34, fwire47, fwire61, fwire84, fwire90, fwire138, fwire144]
def bank498 : List ℕ := [fwire34, fwire47, fwire62, fwire62, fwire84, fwire90, fwire138, fwire144]
def bank499 : List ℕ := [fwire34, fwire47, fwire62, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank500 : List ℕ := [fwire34, fwire47, fwire62, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank501 : List ℕ := [fwire34, fwire47, fwire62, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank502 : List ℕ := [fwire34, fwire47, fwire62, fwire77, fwire90, fwire138, fwire144]
def bank503 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire86, fwire90, fwire138, fwire144]
def bank504 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank505 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire105, fwire138, fwire144]
def bank506 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank507 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank508 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire120, fwire138, fwire144]
def bank509 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank510 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank511 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank512 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire131, fwire144]
def bank513 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire147]
def bank514 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank515 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank516 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank517 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank518 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank519 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank520 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank521 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank522 : List ℕ := [fwire34, fwire47, fwire62, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank523 : List ℕ := [fwire34, fwire47, fwire63, fwire63, fwire84, fwire90, fwire138, fwire144]
def bank524 : List ℕ := [fwire34, fwire47, fwire63, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank525 : List ℕ := [fwire34, fwire47, fwire63, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank526 : List ℕ := [fwire34, fwire47, fwire63, fwire77, fwire90, fwire138, fwire144]
def bank527 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire96, fwire138, fwire144]
def bank528 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank529 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire106, fwire138, fwire144]
def bank530 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank531 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank532 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire121, fwire138, fwire144]
def bank533 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank534 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank535 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank536 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire131, fwire144]
def bank537 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire148]
def bank538 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank539 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank540 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank541 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank542 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank543 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank544 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank545 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank546 : List ℕ := [fwire34, fwire47, fwire63, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank547 : List ℕ := [fwire34, fwire47, fwire64, fwire84, fwire90, fwire138, fwire144]
def bank548 : List ℕ := [fwire34, fwire47, fwire64, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank549 : List ℕ := [fwire34, fwire47, fwire65, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank550 : List ℕ := [fwire34, fwire47, fwire65, fwire84, fwire90, fwire138, fwire144]
def bank551 : List ℕ := [fwire34, fwire47, fwire66, fwire66, fwire84, fwire90, fwire138, fwire144]
def bank552 : List ℕ := [fwire34, fwire47, fwire66, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank553 : List ℕ := [fwire34, fwire47, fwire66, fwire77, fwire84, fwire138, fwire144]
def bank554 : List ℕ := [fwire34, fwire47, fwire66, fwire77, fwire90, fwire138, fwire144]
def bank555 : List ℕ := [fwire34, fwire47, fwire66, fwire77, fwire138, fwire144]
def bank556 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire95, fwire138, fwire144]
def bank557 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank558 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire103, fwire138, fwire144]
def bank559 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank560 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank561 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire122, fwire138, fwire144]
def bank562 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank563 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank564 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire131]
def bank565 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire131, fwire138]
def bank566 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank567 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire131, fwire144]
def bank568 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire150]
def bank569 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank570 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank571 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank572 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank573 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank574 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank575 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank576 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank577 : List ℕ := [fwire34, fwire47, fwire66, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank578 : List ℕ := [fwire34, fwire47, fwire67, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank579 : List ℕ := [fwire34, fwire47, fwire67, fwire84, fwire90, fwire138, fwire144]
def bank580 : List ℕ := [fwire34, fwire47, fwire68, fwire84, fwire90, fwire138, fwire144]
def bank581 : List ℕ := [fwire34, fwire47, fwire68, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank582 : List ℕ := [fwire34, fwire47, fwire69, fwire84, fwire90, fwire138, fwire144]
def bank583 : List ℕ := [fwire34, fwire47, fwire69, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank584 : List ℕ := [fwire34, fwire47, fwire70, fwire84, fwire90, fwire138, fwire144]
def bank585 : List ℕ := [fwire34, fwire47, fwire70, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank586 : List ℕ := [fwire34, fwire47, fwire71, fwire84, fwire90, fwire138, fwire144]
def bank587 : List ℕ := [fwire34, fwire47, fwire71, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank588 : List ℕ := [fwire34, fwire47, fwire72, fwire84, fwire90, fwire138, fwire144]
def bank589 : List ℕ := [fwire34, fwire47, fwire72, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank590 : List ℕ := [fwire34, fwire47, fwire73, fwire84, fwire90, fwire138, fwire144]
def bank591 : List ℕ := [fwire34, fwire47, fwire73, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank592 : List ℕ := [fwire34, fwire47, fwire74, fwire84, fwire90, fwire138, fwire144]
def bank593 : List ℕ := [fwire34, fwire47, fwire74, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank594 : List ℕ := [fwire34, fwire47, fwire75, fwire84, fwire90, fwire138, fwire144]
def bank595 : List ℕ := [fwire34, fwire47, fwire75, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank596 : List ℕ := [fwire34, fwire47, fwire76, fwire84, fwire90, fwire138, fwire144]
def bank597 : List ℕ := [fwire34, fwire47, fwire76, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank598 : List ℕ := [fwire34, fwire47, fwire77, fwire77, fwire84, fwire90, fwire138, fwire144]
def bank599 : List ℕ := [fwire34, fwire47, fwire77, fwire77, fwire90, fwire138, fwire144]
def bank600 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire97, fwire138, fwire144]
def bank601 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire111, fwire138, fwire144]
def bank602 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank603 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire113, fwire138, fwire144]
def bank604 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire125, fwire138, fwire144]
def bank605 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank606 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank607 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire131, fwire138, fwire144]
def bank608 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire131, fwire144]
def bank609 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire151]
def bank610 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire158]
def bank611 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire159]
def bank612 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire164]
def bank613 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire167]
def bank614 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire170]
def bank615 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank616 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire173]
def bank617 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank618 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire176]
def bank619 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank620 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire129, fwire138, fwire144]
def bank621 : List ℕ := [fwire34, fwire47, fwire77, fwire84, fwire138, fwire144, fwire177]
def bank622 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire97, fwire138, fwire144]
def bank623 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire111, fwire138, fwire144]
def bank624 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire112, fwire138, fwire144]
def bank625 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire113, fwire138, fwire144]
def bank626 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire125, fwire138, fwire144]
def bank627 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire126, fwire138, fwire144]
def bank628 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire129, fwire138, fwire144]
def bank629 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire131, fwire138, fwire144]
def bank630 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire131, fwire144]
def bank631 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire151]
def bank632 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire158]
def bank633 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire159]
def bank634 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire164]
def bank635 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire167]
def bank636 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire170]
def bank637 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire171]
def bank638 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire173]
def bank639 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire175]
def bank640 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire176]
def bank641 : List ℕ := [fwire34, fwire47, fwire77, fwire90, fwire138, fwire144, fwire177]
def bank642 : List ℕ := [fwire34, fwire47, fwire77, fwire129, fwire138, fwire144]
def bank643 : List ℕ := [fwire34, fwire47, fwire77, fwire138, fwire144, fwire177]
def bank644 : List ℕ := [fwire34, fwire47, fwire78, fwire84, fwire90, fwire126, fwire138, fwire144]
def bank645 : List ℕ := [fwire34, fwire47, fwire78, fwire84, fwire90, fwire138, fwire144]
def bank646 : List ℕ := [fwire34, fwire47, fwire79, fwire84, fwire90, fwire138, fwire144]
def bank647 : List ℕ := [fwire34, fwire47, fwire79, fwire84, fwire90, fwire138, fwire144, fwire171]
def bank648 : List ℕ := [fwire34, fwire47, fwire80, fwire84, fwire90, fwire112, fwire138, fwire144]
def bank649 : List ℕ := [fwire34, fwire47, fwire80, fwire84, fwire90, fwire138, fwire144]
def bank650 : List ℕ := [fwire34, fwire47, fwire80, fwire90, fwire112, fwire138, fwire144]
def bank651 : List ℕ := [fwire34, fwire47, fwire80, fwire90, fwire138, fwire144]
def bank652 : List ℕ := [fwire34, fwire47, fwire81, fwire84, fwire90, fwire129, fwire138, fwire144]
def bank653 : List ℕ := [fwire34, fwire47, fwire81, fwire84, fwire90, fwire138, fwire144]
def bank654 : List ℕ := [fwire34, fwire47, fwire81, fwire90, fwire129, fwire138, fwire144]
def bank655 : List ℕ := [fwire34, fwire47, fwire81, fwire90, fwire138, fwire144]
def bank656 : List ℕ := [fwire34, fwire47, fwire82, fwire84, fwire90, fwire138, fwire144]
def bank657 : List ℕ := [fwire34, fwire47, fwire82, fwire84, fwire90, fwire138, fwire144, fwire175]
def bank658 : List ℕ := [fwire34, fwire47, fwire82, fwire90, fwire138, fwire144]
def bank659 : List ℕ := [fwire34, fwire47, fwire82, fwire90, fwire138, fwire144, fwire175]
def bank660 : List ℕ := [fwire34, fwire47, fwire83, fwire84, fwire90, fwire138, fwire144]
def bank661 : List ℕ := [fwire34, fwire47, fwire83, fwire84, fwire90, fwire138, fwire144, fwire177]
def bank662 : List ℕ := [fwire34, fwire47, fwire83, fwire90, fwire138, fwire144]
def bank663 : List ℕ := [fwire34, fwire47, fwire83, fwire90, fwire138, fwire144, fwire177]
def bank664 : List ℕ := [fwire34, fwire47, fwire84, fwire85, fwire90, fwire138, fwire144]
def bank665 : List ℕ := [fwire34, fwire47, fwire84, fwire86, fwire90, fwire138, fwire144]
def bank666 : List ℕ := [fwire34, fwire47, fwire84, fwire87, fwire90, fwire138, fwire144]
def bank667 : List ℕ := [fwire34, fwire47, fwire84, fwire88, fwire90, fwire113, fwire138, fwire144]
def bank668 : List ℕ := [fwire34, fwire47, fwire84, fwire88, fwire90, fwire138, fwire144]
def bank669 : List ℕ := [fwire34, fwire47, fwire84, fwire88, fwire113, fwire138, fwire144]
def bank670 : List ℕ := [fwire34, fwire47, fwire84, fwire88, fwire138, fwire144]
def bank671 : List ℕ := [fwire34, fwire47, fwire84, fwire89, fwire90, fwire138, fwire144]
def bank672 : List ℕ := [fwire34, fwire47, fwire84, fwire89, fwire90, fwire138, fwire144, fwire176]
def bank673 : List ℕ := [fwire34, fwire47, fwire84, fwire89, fwire138, fwire144]
def bank674 : List ℕ := [fwire34, fwire47, fwire84, fwire89, fwire138, fwire144, fwire176]
def bank675 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire91, fwire138, fwire144]
def bank676 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire92, fwire138, fwire144]
def bank677 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire93, fwire138, fwire144]
def bank678 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire94, fwire138, fwire144]
def bank679 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire95, fwire138, fwire144]
def bank680 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire96, fwire138, fwire144]
def bank681 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire97, fwire138, fwire144]
def bank682 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire112, fwire138, fwire144]
def bank683 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire113, fwire138, fwire144]
def bank684 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire114, fwire138, fwire144]
def bank685 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire126, fwire138, fwire144]
def bank686 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire129, fwire138, fwire144]
def bank687 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire130, fwire138, fwire144]
def bank688 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire131, fwire138, fwire144]
def bank689 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire131, fwire144]
def bank690 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire151]
def bank691 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire158]
def bank692 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire159]
def bank693 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire164]
def bank694 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire167]
def bank695 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire171]
def bank696 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire175]
def bank697 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire176]
def bank698 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire177]
def bank699 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire97, fwire138, fwire144, fwire178]
def bank700 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire98, fwire138, fwire144]
def bank701 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire99, fwire112, fwire138, fwire144]
def bank702 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire99, fwire138, fwire144]
def bank703 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire100, fwire113, fwire138, fwire144]
def bank704 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire100, fwire138, fwire144]
def bank705 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire101, fwire112, fwire138, fwire144]
def bank706 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire101, fwire138, fwire144]
def bank707 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire102, fwire113, fwire138, fwire144]
def bank708 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire102, fwire138, fwire144]
def bank709 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire103, fwire138, fwire144]
def bank710 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire104, fwire138, fwire144]
def bank711 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire105, fwire138, fwire144]
def bank712 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire106, fwire138, fwire144]
def bank713 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire107, fwire138, fwire144]
def bank714 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire108, fwire138, fwire144]
def bank715 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire109, fwire138, fwire144]
def bank716 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire110, fwire138, fwire144]
def bank717 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire111, fwire138, fwire144]
def bank718 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire112, fwire138, fwire144]
def bank719 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire113, fwire138, fwire144]
def bank720 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire114, fwire138, fwire144]
def bank721 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire126, fwire138, fwire144]
def bank722 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire129, fwire138, fwire144]
def bank723 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire131, fwire138, fwire144]
def bank724 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire131, fwire144]
def bank725 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire151]
def bank726 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire158]
def bank727 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire159]
def bank728 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire164]
def bank729 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire167]
def bank730 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire171]
def bank731 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire175]
def bank732 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire176]
def bank733 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire177]
def bank734 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire180]
def bank735 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire181]
def bank736 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire112, fwire138, fwire144, fwire187]
def bank737 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire113, fwire138, fwire144]
def bank738 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire114, fwire138, fwire144]
def bank739 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire126, fwire138, fwire144]
def bank740 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire129, fwire138, fwire144]
def bank741 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire131, fwire138, fwire144]
def bank742 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire131, fwire144]
def bank743 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire151]
def bank744 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire158]
def bank745 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire159]
def bank746 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire164]
def bank747 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire167]
def bank748 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire171]
def bank749 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire175]
def bank750 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire176]
def bank751 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire177]
def bank752 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire183]
def bank753 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire184]
def bank754 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire113, fwire138, fwire144, fwire189]
def bank755 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire114, fwire138, fwire144]
def bank756 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire115, fwire126, fwire138, fwire144]
def bank757 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire115, fwire138, fwire144]
def bank758 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire116, fwire129, fwire138, fwire144]
def bank759 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire116, fwire138, fwire144]
def bank760 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire117, fwire126, fwire138, fwire144]
def bank761 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire117, fwire138, fwire144]
def bank762 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire118, fwire129, fwire138, fwire144]
def bank763 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire118, fwire138, fwire144]
def bank764 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire119, fwire138, fwire144]
def bank765 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire120, fwire138, fwire144]
def bank766 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire121, fwire138, fwire144]
def bank767 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire122, fwire138, fwire144]
def bank768 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire123, fwire138, fwire144]
def bank769 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire124, fwire138, fwire144]
def bank770 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire125, fwire138, fwire144]
def bank771 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire126, fwire138, fwire144]
def bank772 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire129, fwire138, fwire144]
def bank773 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire130, fwire138, fwire144]
def bank774 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire131, fwire138, fwire144]
def bank775 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire131, fwire144]
def bank776 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire151]
def bank777 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire158]
def bank778 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire159]
def bank779 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire164]
def bank780 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire167]
def bank781 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire171]
def bank782 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire172]
def bank783 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire175]
def bank784 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire176]
def bank785 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire177]
def bank786 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire183]
def bank787 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire126, fwire138, fwire144, fwire185]
def bank788 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire127, fwire138, fwire144]
def bank789 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire128, fwire138, fwire144]
def bank790 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire129, fwire138, fwire144]
def bank791 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire130, fwire138, fwire144]
def bank792 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire131, fwire138, fwire144]
def bank793 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire131, fwire144]
def bank794 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire151]
def bank795 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire158]
def bank796 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire159]
def bank797 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire164]
def bank798 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire167]
def bank799 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire171]
def bank800 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire175]
def bank801 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire176]
def bank802 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire177]
def bank803 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire180]
def bank804 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire182]
def bank805 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire129, fwire138, fwire144, fwire188]
def bank806 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire130, fwire138, fwire144]
def bank807 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire131, fwire138, fwire144]
def bank808 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire131, fwire144]
def bank809 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire151]
def bank810 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire157]
def bank811 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire158]
def bank812 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire159]
def bank813 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire163]
def bank814 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire164]
def bank815 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire167]
def bank816 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire169]
def bank817 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire171]
def bank818 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire174]
def bank819 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire175]
def bank820 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire176]
def bank821 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire144, fwire177]
def bank822 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire167]
def bank823 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire138, fwire176]
def bank824 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire151]
def bank825 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire157]
def bank826 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire158]
def bank827 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire159]
def bank828 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire163]
def bank829 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire164]
def bank830 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire167]
def bank831 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire169]
def bank832 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire171]
def bank833 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire174]
def bank834 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire175]
def bank835 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire176]
def bank836 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire144, fwire177]
def bank837 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire167]
def bank838 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire131, fwire176]
def bank839 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire132, fwire138, fwire144]
def bank840 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire132, fwire138, fwire144, fwire164]
def bank841 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire133, fwire138, fwire144]
def bank842 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire133, fwire138, fwire144, fwire171]
def bank843 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire134, fwire138, fwire144]
def bank844 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire134, fwire138, fwire144, fwire158]
def bank845 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire134, fwire144]
def bank846 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire134, fwire144, fwire158]
def bank847 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire135, fwire138, fwire144]
def bank848 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire135, fwire138, fwire144, fwire167]
def bank849 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire135, fwire144]
def bank850 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire135, fwire144, fwire167]
def bank851 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire136, fwire138, fwire144]
def bank852 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire136, fwire138, fwire144, fwire175]
def bank853 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire136, fwire144]
def bank854 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire136, fwire144, fwire175]
def bank855 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire137, fwire138, fwire144]
def bank856 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire137, fwire138, fwire144, fwire176]
def bank857 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire137, fwire144]
def bank858 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire137, fwire144, fwire176]
def bank859 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire139, fwire144]
def bank860 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire140, fwire144]
def bank861 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire141, fwire144]
def bank862 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire142]
def bank863 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire142, fwire144]
def bank864 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire142, fwire144, fwire159]
def bank865 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire142, fwire159]
def bank866 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire143]
def bank867 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire143, fwire144]
def bank868 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire143, fwire144, fwire177]
def bank869 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire143, fwire177]
def bank870 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire145]
def bank871 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire146]
def bank872 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire147]
def bank873 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire148]
def bank874 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire149]
def bank875 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire150]
def bank876 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire151]
def bank877 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire158]
def bank878 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire159]
def bank879 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire160]
def bank880 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire164]
def bank881 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire167]
def bank882 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire168]
def bank883 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire171]
def bank884 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire175]
def bank885 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire176]
def bank886 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire177]
def bank887 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire151, fwire178]
def bank888 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire152]
def bank889 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire153]
def bank890 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire154]
def bank891 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire155]
def bank892 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire156]
def bank893 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire157]
def bank894 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire158]
def bank895 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire159]
def bank896 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire160]
def bank897 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire164]
def bank898 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire167]
def bank899 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire171]
def bank900 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire175]
def bank901 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire176]
def bank902 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire177]
def bank903 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire179]
def bank904 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire181]
def bank905 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire158, fwire184]
def bank906 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire159]
def bank907 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire160]
def bank908 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire164]
def bank909 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire167]
def bank910 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire171]
def bank911 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire175]
def bank912 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire176]
def bank913 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire177]
def bank914 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire186]
def bank915 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire187]
def bank916 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire159, fwire189]
def bank917 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire160]
def bank918 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire161]
def bank919 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire162]
def bank920 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire163]
def bank921 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire164]
def bank922 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire167]
def bank923 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire168]
def bank924 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire171]
def bank925 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire172]
def bank926 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire175]
def bank927 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire176]
def bank928 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire177]
def bank929 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire186]
def bank930 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire164, fwire188]
def bank931 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire165]
def bank932 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire166]
def bank933 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire167]
def bank934 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire168]
def bank935 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire171]
def bank936 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire175]
def bank937 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire176]
def bank938 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire177]
def bank939 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire179]
def bank940 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire182]
def bank941 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire167, fwire185]
def bank942 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire168]
def bank943 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire169]
def bank944 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire170]
def bank945 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire171]
def bank946 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire172]
def bank947 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire175]
def bank948 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire176]
def bank949 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire177]
def bank950 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire178]
def bank951 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire171, fwire189]
def bank952 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire172]
def bank953 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire173]
def bank954 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire174]
def bank955 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175, fwire175]
def bank956 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175, fwire176]
def bank957 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175, fwire177]
def bank958 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175, fwire178]
def bank959 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175, fwire181]
def bank960 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire175, fwire182]
def bank961 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176, fwire176]
def bank962 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176, fwire177]
def bank963 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176, fwire178]
def bank964 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176, fwire184]
def bank965 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire176, fwire185]
def bank966 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177, fwire177]
def bank967 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177, fwire178]
def bank968 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177, fwire187]
def bank969 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire177, fwire188]
def bank970 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire178]
def bank971 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire179]
def bank972 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire180]
def bank973 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire181]
def bank974 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire182]
def bank975 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire183]
def bank976 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire184]
def bank977 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire185]
def bank978 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire186]
def bank979 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire187]
def bank980 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire188]
def bank981 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire144, fwire189]
def bank982 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire152]
def bank983 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire138, fwire158, fwire167]
def bank984 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire141, fwire144]
def bank985 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire144, fwire156]
def bank986 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire144, fwire159, fwire164]
def bank987 : List ℕ := [fwire34, fwire47, fwire84, fwire90, fwire144, fwire159, fwire177]
def bank988 : List ℕ := [fwire34, fwire47, fwire84, fwire98, fwire138, fwire144]
def bank989 : List ℕ := [fwire34, fwire47, fwire84, fwire112, fwire129, fwire138, fwire144]
def bank990 : List ℕ := [fwire34, fwire47, fwire87, fwire90, fwire138, fwire144]
def bank991 : List ℕ := [fwire34, fwire47, fwire90, fwire110, fwire138, fwire144]
def bank992 : List ℕ := [fwire34, fwire47, fwire90, fwire113, fwire126, fwire138, fwire144]
def bank993 : List ℕ := [fwire34, fwire47, fwire90, fwire113, fwire138, fwire144, fwire176]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok0 : noEight bank0 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok1 : noEight bank1 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok2 : noEight bank2 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok3 : noEight bank3 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok4 : noEight bank4 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok5 : noEight bank5 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok6 : noEight bank6 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok7 : noEight bank7 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok8 : noEight bank8 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok9 : noEight bank9 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok10 : noEight bank10 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok11 : noEight bank11 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok12 : noEight bank12 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok13 : noEight bank13 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok14 : noEight bank14 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok15 : noEight bank15 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok16 : noEight bank16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok17 : noEight bank17 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok18 : noEight bank18 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok19 : noEight bank19 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok20 : noEight bank20 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok21 : noEight bank21 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok22 : noEight bank22 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok23 : noEight bank23 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok24 : noEight bank24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok25 : noEight bank25 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok26 : noEight bank26 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok27 : noEight bank27 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok28 : noEight bank28 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok29 : noEight bank29 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok30 : noEight bank30 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok31 : noEight bank31 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok32 : noEight bank32 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok33 : noEight bank33 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok34 : noEight bank34 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok35 : noEight bank35 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok36 : noEight bank36 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok37 : noEight bank37 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok38 : noEight bank38 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok39 : noEight bank39 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok40 : noEight bank40 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok41 : noEight bank41 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok42 : noEight bank42 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok43 : noEight bank43 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok44 : noEight bank44 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok45 : noEight bank45 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok46 : noEight bank46 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok47 : noEight bank47 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok48 : noEight bank48 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok49 : noEight bank49 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok50 : noEight bank50 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok51 : noEight bank51 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok52 : noEight bank52 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok53 : noEight bank53 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok54 : noEight bank54 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok55 : noEight bank55 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok56 : noEight bank56 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok57 : noEight bank57 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok58 : noEight bank58 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok59 : noEight bank59 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok60 : noEight bank60 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok61 : noEight bank61 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok62 : noEight bank62 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok63 : noEight bank63 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok64 : noEight bank64 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok65 : noEight bank65 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok66 : noEight bank66 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok67 : noEight bank67 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok68 : noEight bank68 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok69 : noEight bank69 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok70 : noEight bank70 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok71 : noEight bank71 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok72 : noEight bank72 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok73 : noEight bank73 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok74 : noEight bank74 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok75 : noEight bank75 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok76 : noEight bank76 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok77 : noEight bank77 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok78 : noEight bank78 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok79 : noEight bank79 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok80 : noEight bank80 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok81 : noEight bank81 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok82 : noEight bank82 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok83 : noEight bank83 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok84 : noEight bank84 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok85 : noEight bank85 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok86 : noEight bank86 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok87 : noEight bank87 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok88 : noEight bank88 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok89 : noEight bank89 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok90 : noEight bank90 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok91 : noEight bank91 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok92 : noEight bank92 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok93 : noEight bank93 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok94 : noEight bank94 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok95 : noEight bank95 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok96 : noEight bank96 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok97 : noEight bank97 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok98 : noEight bank98 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok99 : noEight bank99 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok100 : noEight bank100 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok101 : noEight bank101 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok102 : noEight bank102 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok103 : noEight bank103 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok104 : noEight bank104 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok105 : noEight bank105 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok106 : noEight bank106 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok107 : noEight bank107 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok108 : noEight bank108 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok109 : noEight bank109 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok110 : noEight bank110 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok111 : noEight bank111 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok112 : noEight bank112 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok113 : noEight bank113 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok114 : noEight bank114 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok115 : noEight bank115 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok116 : noEight bank116 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok117 : noEight bank117 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok118 : noEight bank118 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok119 : noEight bank119 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok120 : noEight bank120 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok121 : noEight bank121 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok122 : noEight bank122 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok123 : noEight bank123 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok124 : noEight bank124 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok125 : noEight bank125 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok126 : noEight bank126 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok127 : noEight bank127 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok128 : noEight bank128 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok129 : noEight bank129 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok130 : noEight bank130 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok131 : noEight bank131 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok132 : noEight bank132 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok133 : noEight bank133 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok134 : noEight bank134 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok135 : noEight bank135 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok136 : noEight bank136 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok137 : noEight bank137 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok138 : noEight bank138 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok139 : noEight bank139 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok140 : noEight bank140 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok141 : noEight bank141 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok142 : noEight bank142 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok143 : noEight bank143 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok144 : noEight bank144 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok145 : noEight bank145 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok146 : noEight bank146 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok147 : noEight bank147 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok148 : noEight bank148 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok149 : noEight bank149 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok150 : noEight bank150 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok151 : noEight bank151 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok152 : noEight bank152 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok153 : noEight bank153 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok154 : noEight bank154 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok155 : noEight bank155 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok156 : noEight bank156 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok157 : noEight bank157 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok158 : noEight bank158 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok159 : noEight bank159 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok160 : noEight bank160 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok161 : noEight bank161 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok162 : noEight bank162 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok163 : noEight bank163 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok164 : noEight bank164 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok165 : noEight bank165 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok166 : noEight bank166 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok167 : noEight bank167 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok168 : noEight bank168 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok169 : noEight bank169 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok170 : noEight bank170 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok171 : noEight bank171 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok172 : noEight bank172 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok173 : noEight bank173 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok174 : noEight bank174 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok175 : noEight bank175 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok176 : noEight bank176 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok177 : noEight bank177 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok178 : noEight bank178 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok179 : noEight bank179 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok180 : noEight bank180 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok181 : noEight bank181 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok182 : noEight bank182 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok183 : noEight bank183 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok184 : noEight bank184 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok185 : noEight bank185 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok186 : noEight bank186 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok187 : noEight bank187 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok188 : noEight bank188 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok189 : noEight bank189 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok190 : noEight bank190 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok191 : noEight bank191 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok192 : noEight bank192 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok193 : noEight bank193 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok194 : noEight bank194 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok195 : noEight bank195 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok196 : noEight bank196 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok197 : noEight bank197 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok198 : noEight bank198 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok199 : noEight bank199 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok200 : noEight bank200 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok201 : noEight bank201 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok202 : noEight bank202 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok203 : noEight bank203 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok204 : noEight bank204 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok205 : noEight bank205 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok206 : noEight bank206 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok207 : noEight bank207 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok208 : noEight bank208 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok209 : noEight bank209 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok210 : noEight bank210 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok211 : noEight bank211 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok212 : noEight bank212 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok213 : noEight bank213 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok214 : noEight bank214 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok215 : noEight bank215 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok216 : noEight bank216 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok217 : noEight bank217 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok218 : noEight bank218 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok219 : noEight bank219 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok220 : noEight bank220 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok221 : noEight bank221 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok222 : noEight bank222 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok223 : noEight bank223 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok224 : noEight bank224 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok225 : noEight bank225 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok226 : noEight bank226 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok227 : noEight bank227 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok228 : noEight bank228 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok229 : noEight bank229 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok230 : noEight bank230 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok231 : noEight bank231 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok232 : noEight bank232 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok233 : noEight bank233 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok234 : noEight bank234 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok235 : noEight bank235 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok236 : noEight bank236 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok237 : noEight bank237 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok238 : noEight bank238 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok239 : noEight bank239 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok240 : noEight bank240 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok241 : noEight bank241 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok242 : noEight bank242 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok243 : noEight bank243 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok244 : noEight bank244 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok245 : noEight bank245 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok246 : noEight bank246 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok247 : noEight bank247 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok248 : noEight bank248 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok249 : noEight bank249 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok250 : noEight bank250 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok251 : noEight bank251 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok252 : noEight bank252 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok253 : noEight bank253 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok254 : noEight bank254 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok255 : noEight bank255 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok256 : noEight bank256 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok257 : noEight bank257 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok258 : noEight bank258 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok259 : noEight bank259 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok260 : noEight bank260 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok261 : noEight bank261 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok262 : noEight bank262 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok263 : noEight bank263 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok264 : noEight bank264 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok265 : noEight bank265 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok266 : noEight bank266 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok267 : noEight bank267 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok268 : noEight bank268 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok269 : noEight bank269 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok270 : noEight bank270 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok271 : noEight bank271 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok272 : noEight bank272 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok273 : noEight bank273 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok274 : noEight bank274 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok275 : noEight bank275 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok276 : noEight bank276 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok277 : noEight bank277 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok278 : noEight bank278 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok279 : noEight bank279 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok280 : noEight bank280 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok281 : noEight bank281 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok282 : noEight bank282 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok283 : noEight bank283 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok284 : noEight bank284 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok285 : noEight bank285 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok286 : noEight bank286 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok287 : noEight bank287 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok288 : noEight bank288 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok289 : noEight bank289 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok290 : noEight bank290 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok291 : noEight bank291 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok292 : noEight bank292 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok293 : noEight bank293 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok294 : noEight bank294 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok295 : noEight bank295 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok296 : noEight bank296 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok297 : noEight bank297 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok298 : noEight bank298 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok299 : noEight bank299 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok300 : noEight bank300 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok301 : noEight bank301 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok302 : noEight bank302 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok303 : noEight bank303 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok304 : noEight bank304 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok305 : noEight bank305 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok306 : noEight bank306 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok307 : noEight bank307 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok308 : noEight bank308 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok309 : noEight bank309 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok310 : noEight bank310 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok311 : noEight bank311 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok312 : noEight bank312 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok313 : noEight bank313 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok314 : noEight bank314 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok315 : noEight bank315 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok316 : noEight bank316 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok317 : noEight bank317 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok318 : noEight bank318 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok319 : noEight bank319 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok320 : noEight bank320 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok321 : noEight bank321 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok322 : noEight bank322 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok323 : noEight bank323 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok324 : noEight bank324 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok325 : noEight bank325 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok326 : noEight bank326 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok327 : noEight bank327 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok328 : noEight bank328 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok329 : noEight bank329 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok330 : noEight bank330 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok331 : noEight bank331 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok332 : noEight bank332 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok333 : noEight bank333 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok334 : noEight bank334 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok335 : noEight bank335 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok336 : noEight bank336 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok337 : noEight bank337 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok338 : noEight bank338 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok339 : noEight bank339 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok340 : noEight bank340 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok341 : noEight bank341 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok342 : noEight bank342 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok343 : noEight bank343 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok344 : noEight bank344 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok345 : noEight bank345 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok346 : noEight bank346 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok347 : noEight bank347 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok348 : noEight bank348 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok349 : noEight bank349 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok350 : noEight bank350 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok351 : noEight bank351 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok352 : noEight bank352 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok353 : noEight bank353 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok354 : noEight bank354 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok355 : noEight bank355 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok356 : noEight bank356 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok357 : noEight bank357 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok358 : noEight bank358 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok359 : noEight bank359 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok360 : noEight bank360 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok361 : noEight bank361 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok362 : noEight bank362 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok363 : noEight bank363 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok364 : noEight bank364 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok365 : noEight bank365 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok366 : noEight bank366 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok367 : noEight bank367 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok368 : noEight bank368 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok369 : noEight bank369 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok370 : noEight bank370 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok371 : noEight bank371 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok372 : noEight bank372 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok373 : noEight bank373 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok374 : noEight bank374 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok375 : noEight bank375 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok376 : noEight bank376 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok377 : noEight bank377 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok378 : noEight bank378 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok379 : noEight bank379 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok380 : noEight bank380 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok381 : noEight bank381 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok382 : noEight bank382 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok383 : noEight bank383 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok384 : noEight bank384 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok385 : noEight bank385 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok386 : noEight bank386 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok387 : noEight bank387 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok388 : noEight bank388 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok389 : noEight bank389 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok390 : noEight bank390 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok391 : noEight bank391 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok392 : noEight bank392 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok393 : noEight bank393 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok394 : noEight bank394 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok395 : noEight bank395 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok396 : noEight bank396 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok397 : noEight bank397 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok398 : noEight bank398 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok399 : noEight bank399 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok400 : noEight bank400 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok401 : noEight bank401 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok402 : noEight bank402 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok403 : noEight bank403 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok404 : noEight bank404 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok405 : noEight bank405 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok406 : noEight bank406 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok407 : noEight bank407 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok408 : noEight bank408 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok409 : noEight bank409 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok410 : noEight bank410 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok411 : noEight bank411 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok412 : noEight bank412 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok413 : noEight bank413 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok414 : noEight bank414 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok415 : noEight bank415 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok416 : noEight bank416 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok417 : noEight bank417 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok418 : noEight bank418 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok419 : noEight bank419 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok420 : noEight bank420 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok421 : noEight bank421 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok422 : noEight bank422 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok423 : noEight bank423 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok424 : noEight bank424 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok425 : noEight bank425 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok426 : noEight bank426 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok427 : noEight bank427 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok428 : noEight bank428 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok429 : noEight bank429 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok430 : noEight bank430 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok431 : noEight bank431 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok432 : noEight bank432 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok433 : noEight bank433 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok434 : noEight bank434 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok435 : noEight bank435 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok436 : noEight bank436 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok437 : noEight bank437 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok438 : noEight bank438 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok439 : noEight bank439 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok440 : noEight bank440 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok441 : noEight bank441 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok442 : noEight bank442 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok443 : noEight bank443 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok444 : noEight bank444 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok445 : noEight bank445 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok446 : noEight bank446 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok447 : noEight bank447 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok448 : noEight bank448 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok449 : noEight bank449 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok450 : noEight bank450 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok451 : noEight bank451 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok452 : noEight bank452 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok453 : noEight bank453 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok454 : noEight bank454 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok455 : noEight bank455 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok456 : noEight bank456 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok457 : noEight bank457 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok458 : noEight bank458 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok459 : noEight bank459 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok460 : noEight bank460 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok461 : noEight bank461 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok462 : noEight bank462 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok463 : noEight bank463 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok464 : noEight bank464 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok465 : noEight bank465 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok466 : noEight bank466 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok467 : noEight bank467 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok468 : noEight bank468 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok469 : noEight bank469 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok470 : noEight bank470 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok471 : noEight bank471 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok472 : noEight bank472 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok473 : noEight bank473 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok474 : noEight bank474 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok475 : noEight bank475 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok476 : noEight bank476 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok477 : noEight bank477 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok478 : noEight bank478 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok479 : noEight bank479 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok480 : noEight bank480 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok481 : noEight bank481 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok482 : noEight bank482 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok483 : noEight bank483 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok484 : noEight bank484 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok485 : noEight bank485 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok486 : noEight bank486 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok487 : noEight bank487 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok488 : noEight bank488 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok489 : noEight bank489 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok490 : noEight bank490 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok491 : noEight bank491 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok492 : noEight bank492 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok493 : noEight bank493 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok494 : noEight bank494 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok495 : noEight bank495 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok496 : noEight bank496 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok497 : noEight bank497 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok498 : noEight bank498 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok499 : noEight bank499 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok500 : noEight bank500 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok501 : noEight bank501 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok502 : noEight bank502 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok503 : noEight bank503 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok504 : noEight bank504 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok505 : noEight bank505 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok506 : noEight bank506 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok507 : noEight bank507 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok508 : noEight bank508 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok509 : noEight bank509 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok510 : noEight bank510 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok511 : noEight bank511 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok512 : noEight bank512 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok513 : noEight bank513 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok514 : noEight bank514 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok515 : noEight bank515 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok516 : noEight bank516 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok517 : noEight bank517 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok518 : noEight bank518 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok519 : noEight bank519 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok520 : noEight bank520 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok521 : noEight bank521 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok522 : noEight bank522 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok523 : noEight bank523 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok524 : noEight bank524 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok525 : noEight bank525 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok526 : noEight bank526 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok527 : noEight bank527 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok528 : noEight bank528 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok529 : noEight bank529 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok530 : noEight bank530 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok531 : noEight bank531 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok532 : noEight bank532 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok533 : noEight bank533 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok534 : noEight bank534 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok535 : noEight bank535 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok536 : noEight bank536 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok537 : noEight bank537 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok538 : noEight bank538 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok539 : noEight bank539 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok540 : noEight bank540 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok541 : noEight bank541 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok542 : noEight bank542 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok543 : noEight bank543 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok544 : noEight bank544 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok545 : noEight bank545 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok546 : noEight bank546 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok547 : noEight bank547 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok548 : noEight bank548 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok549 : noEight bank549 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok550 : noEight bank550 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok551 : noEight bank551 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok552 : noEight bank552 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok553 : noEight bank553 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok554 : noEight bank554 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok555 : noEight bank555 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok556 : noEight bank556 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok557 : noEight bank557 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok558 : noEight bank558 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok559 : noEight bank559 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok560 : noEight bank560 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok561 : noEight bank561 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok562 : noEight bank562 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok563 : noEight bank563 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok564 : noEight bank564 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok565 : noEight bank565 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok566 : noEight bank566 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok567 : noEight bank567 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok568 : noEight bank568 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok569 : noEight bank569 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok570 : noEight bank570 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok571 : noEight bank571 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok572 : noEight bank572 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok573 : noEight bank573 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok574 : noEight bank574 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok575 : noEight bank575 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok576 : noEight bank576 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok577 : noEight bank577 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok578 : noEight bank578 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok579 : noEight bank579 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok580 : noEight bank580 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok581 : noEight bank581 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok582 : noEight bank582 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok583 : noEight bank583 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok584 : noEight bank584 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok585 : noEight bank585 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok586 : noEight bank586 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok587 : noEight bank587 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok588 : noEight bank588 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok589 : noEight bank589 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok590 : noEight bank590 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok591 : noEight bank591 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok592 : noEight bank592 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok593 : noEight bank593 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok594 : noEight bank594 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok595 : noEight bank595 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok596 : noEight bank596 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok597 : noEight bank597 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok598 : noEight bank598 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok599 : noEight bank599 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok600 : noEight bank600 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok601 : noEight bank601 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok602 : noEight bank602 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok603 : noEight bank603 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok604 : noEight bank604 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok605 : noEight bank605 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok606 : noEight bank606 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok607 : noEight bank607 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok608 : noEight bank608 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok609 : noEight bank609 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok610 : noEight bank610 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok611 : noEight bank611 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok612 : noEight bank612 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok613 : noEight bank613 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok614 : noEight bank614 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok615 : noEight bank615 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok616 : noEight bank616 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok617 : noEight bank617 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok618 : noEight bank618 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok619 : noEight bank619 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok620 : noEight bank620 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok621 : noEight bank621 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok622 : noEight bank622 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok623 : noEight bank623 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok624 : noEight bank624 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok625 : noEight bank625 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok626 : noEight bank626 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok627 : noEight bank627 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok628 : noEight bank628 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok629 : noEight bank629 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok630 : noEight bank630 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok631 : noEight bank631 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok632 : noEight bank632 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok633 : noEight bank633 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok634 : noEight bank634 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok635 : noEight bank635 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok636 : noEight bank636 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok637 : noEight bank637 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok638 : noEight bank638 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok639 : noEight bank639 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok640 : noEight bank640 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok641 : noEight bank641 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok642 : noEight bank642 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok643 : noEight bank643 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok644 : noEight bank644 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok645 : noEight bank645 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok646 : noEight bank646 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok647 : noEight bank647 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok648 : noEight bank648 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok649 : noEight bank649 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok650 : noEight bank650 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok651 : noEight bank651 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok652 : noEight bank652 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok653 : noEight bank653 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok654 : noEight bank654 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok655 : noEight bank655 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok656 : noEight bank656 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok657 : noEight bank657 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok658 : noEight bank658 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok659 : noEight bank659 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok660 : noEight bank660 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok661 : noEight bank661 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok662 : noEight bank662 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok663 : noEight bank663 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok664 : noEight bank664 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok665 : noEight bank665 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok666 : noEight bank666 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok667 : noEight bank667 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok668 : noEight bank668 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok669 : noEight bank669 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok670 : noEight bank670 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok671 : noEight bank671 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok672 : noEight bank672 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok673 : noEight bank673 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok674 : noEight bank674 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok675 : noEight bank675 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok676 : noEight bank676 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok677 : noEight bank677 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok678 : noEight bank678 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok679 : noEight bank679 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok680 : noEight bank680 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok681 : noEight bank681 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok682 : noEight bank682 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok683 : noEight bank683 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok684 : noEight bank684 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok685 : noEight bank685 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok686 : noEight bank686 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok687 : noEight bank687 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok688 : noEight bank688 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok689 : noEight bank689 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok690 : noEight bank690 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok691 : noEight bank691 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok692 : noEight bank692 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok693 : noEight bank693 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok694 : noEight bank694 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok695 : noEight bank695 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok696 : noEight bank696 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok697 : noEight bank697 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok698 : noEight bank698 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok699 : noEight bank699 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok700 : noEight bank700 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok701 : noEight bank701 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok702 : noEight bank702 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok703 : noEight bank703 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok704 : noEight bank704 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok705 : noEight bank705 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok706 : noEight bank706 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok707 : noEight bank707 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok708 : noEight bank708 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok709 : noEight bank709 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok710 : noEight bank710 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok711 : noEight bank711 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok712 : noEight bank712 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok713 : noEight bank713 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok714 : noEight bank714 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok715 : noEight bank715 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok716 : noEight bank716 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok717 : noEight bank717 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok718 : noEight bank718 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok719 : noEight bank719 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok720 : noEight bank720 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok721 : noEight bank721 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok722 : noEight bank722 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok723 : noEight bank723 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok724 : noEight bank724 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok725 : noEight bank725 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok726 : noEight bank726 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok727 : noEight bank727 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok728 : noEight bank728 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok729 : noEight bank729 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok730 : noEight bank730 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok731 : noEight bank731 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok732 : noEight bank732 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok733 : noEight bank733 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok734 : noEight bank734 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok735 : noEight bank735 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok736 : noEight bank736 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok737 : noEight bank737 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok738 : noEight bank738 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok739 : noEight bank739 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok740 : noEight bank740 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok741 : noEight bank741 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok742 : noEight bank742 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok743 : noEight bank743 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok744 : noEight bank744 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok745 : noEight bank745 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok746 : noEight bank746 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok747 : noEight bank747 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok748 : noEight bank748 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok749 : noEight bank749 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok750 : noEight bank750 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok751 : noEight bank751 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok752 : noEight bank752 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok753 : noEight bank753 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok754 : noEight bank754 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok755 : noEight bank755 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok756 : noEight bank756 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok757 : noEight bank757 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok758 : noEight bank758 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok759 : noEight bank759 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok760 : noEight bank760 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok761 : noEight bank761 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok762 : noEight bank762 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok763 : noEight bank763 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok764 : noEight bank764 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok765 : noEight bank765 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok766 : noEight bank766 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok767 : noEight bank767 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok768 : noEight bank768 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok769 : noEight bank769 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok770 : noEight bank770 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok771 : noEight bank771 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok772 : noEight bank772 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok773 : noEight bank773 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok774 : noEight bank774 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok775 : noEight bank775 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok776 : noEight bank776 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok777 : noEight bank777 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok778 : noEight bank778 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok779 : noEight bank779 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok780 : noEight bank780 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok781 : noEight bank781 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok782 : noEight bank782 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok783 : noEight bank783 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok784 : noEight bank784 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok785 : noEight bank785 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok786 : noEight bank786 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok787 : noEight bank787 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok788 : noEight bank788 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok789 : noEight bank789 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok790 : noEight bank790 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok791 : noEight bank791 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok792 : noEight bank792 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok793 : noEight bank793 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok794 : noEight bank794 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok795 : noEight bank795 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok796 : noEight bank796 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok797 : noEight bank797 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok798 : noEight bank798 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok799 : noEight bank799 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok800 : noEight bank800 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok801 : noEight bank801 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok802 : noEight bank802 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok803 : noEight bank803 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok804 : noEight bank804 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok805 : noEight bank805 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok806 : noEight bank806 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok807 : noEight bank807 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok808 : noEight bank808 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok809 : noEight bank809 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok810 : noEight bank810 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok811 : noEight bank811 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok812 : noEight bank812 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok813 : noEight bank813 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok814 : noEight bank814 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok815 : noEight bank815 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok816 : noEight bank816 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok817 : noEight bank817 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok818 : noEight bank818 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok819 : noEight bank819 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok820 : noEight bank820 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok821 : noEight bank821 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok822 : noEight bank822 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok823 : noEight bank823 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok824 : noEight bank824 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok825 : noEight bank825 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok826 : noEight bank826 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok827 : noEight bank827 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok828 : noEight bank828 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok829 : noEight bank829 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok830 : noEight bank830 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok831 : noEight bank831 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok832 : noEight bank832 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok833 : noEight bank833 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok834 : noEight bank834 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok835 : noEight bank835 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok836 : noEight bank836 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok837 : noEight bank837 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok838 : noEight bank838 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok839 : noEight bank839 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok840 : noEight bank840 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok841 : noEight bank841 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok842 : noEight bank842 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok843 : noEight bank843 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok844 : noEight bank844 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok845 : noEight bank845 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok846 : noEight bank846 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok847 : noEight bank847 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok848 : noEight bank848 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok849 : noEight bank849 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok850 : noEight bank850 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok851 : noEight bank851 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok852 : noEight bank852 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok853 : noEight bank853 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok854 : noEight bank854 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok855 : noEight bank855 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok856 : noEight bank856 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok857 : noEight bank857 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok858 : noEight bank858 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok859 : noEight bank859 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok860 : noEight bank860 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok861 : noEight bank861 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok862 : noEight bank862 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok863 : noEight bank863 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok864 : noEight bank864 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok865 : noEight bank865 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok866 : noEight bank866 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok867 : noEight bank867 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok868 : noEight bank868 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok869 : noEight bank869 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok870 : noEight bank870 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok871 : noEight bank871 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok872 : noEight bank872 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok873 : noEight bank873 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok874 : noEight bank874 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok875 : noEight bank875 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok876 : noEight bank876 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok877 : noEight bank877 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok878 : noEight bank878 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok879 : noEight bank879 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok880 : noEight bank880 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok881 : noEight bank881 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok882 : noEight bank882 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok883 : noEight bank883 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok884 : noEight bank884 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok885 : noEight bank885 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok886 : noEight bank886 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok887 : noEight bank887 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok888 : noEight bank888 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok889 : noEight bank889 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok890 : noEight bank890 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok891 : noEight bank891 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok892 : noEight bank892 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok893 : noEight bank893 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok894 : noEight bank894 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok895 : noEight bank895 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok896 : noEight bank896 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok897 : noEight bank897 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok898 : noEight bank898 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok899 : noEight bank899 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok900 : noEight bank900 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok901 : noEight bank901 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok902 : noEight bank902 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok903 : noEight bank903 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok904 : noEight bank904 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok905 : noEight bank905 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok906 : noEight bank906 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok907 : noEight bank907 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok908 : noEight bank908 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok909 : noEight bank909 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok910 : noEight bank910 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok911 : noEight bank911 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok912 : noEight bank912 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok913 : noEight bank913 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok914 : noEight bank914 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok915 : noEight bank915 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok916 : noEight bank916 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok917 : noEight bank917 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok918 : noEight bank918 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok919 : noEight bank919 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok920 : noEight bank920 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok921 : noEight bank921 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok922 : noEight bank922 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok923 : noEight bank923 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok924 : noEight bank924 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok925 : noEight bank925 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok926 : noEight bank926 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok927 : noEight bank927 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok928 : noEight bank928 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok929 : noEight bank929 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok930 : noEight bank930 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok931 : noEight bank931 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok932 : noEight bank932 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok933 : noEight bank933 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok934 : noEight bank934 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok935 : noEight bank935 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok936 : noEight bank936 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok937 : noEight bank937 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok938 : noEight bank938 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok939 : noEight bank939 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok940 : noEight bank940 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok941 : noEight bank941 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok942 : noEight bank942 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok943 : noEight bank943 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok944 : noEight bank944 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok945 : noEight bank945 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok946 : noEight bank946 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok947 : noEight bank947 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok948 : noEight bank948 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok949 : noEight bank949 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok950 : noEight bank950 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok951 : noEight bank951 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok952 : noEight bank952 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok953 : noEight bank953 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok954 : noEight bank954 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok955 : noEight bank955 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok956 : noEight bank956 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok957 : noEight bank957 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok958 : noEight bank958 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok959 : noEight bank959 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok960 : noEight bank960 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok961 : noEight bank961 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok962 : noEight bank962 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok963 : noEight bank963 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok964 : noEight bank964 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok965 : noEight bank965 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok966 : noEight bank966 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok967 : noEight bank967 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok968 : noEight bank968 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok969 : noEight bank969 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok970 : noEight bank970 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok971 : noEight bank971 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok972 : noEight bank972 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok973 : noEight bank973 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok974 : noEight bank974 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok975 : noEight bank975 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok976 : noEight bank976 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok977 : noEight bank977 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok978 : noEight bank978 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok979 : noEight bank979 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok980 : noEight bank980 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok981 : noEight bank981 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok982 : noEight bank982 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok983 : noEight bank983 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok984 : noEight bank984 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok985 : noEight bank985 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok986 : noEight bank986 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok987 : noEight bank987 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok988 : noEight bank988 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok989 : noEight bank989 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok990 : noEight bank990 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok991 : noEight bank991 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok992 : noEight bank992 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank_ok993 : noEight bank993 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport0 : children 0 = [bank9, bank0, bank990, bank77, bank666, bank54, bank9, bank0, bank988, bank76, bank700, bank56, bank9, bank0, bank984, bank75, bank861, bank63, bank9, bank0, bank982, bank74, bank888, bank65, bank38, bank78, bank47, bank39, bank58, bank40, bank57, bank43, bank67, bank44, bank66, bank42, bank59, bank41, bank60, bank46, bank68, bank45, bank69, bank53, bank52, bank55, bank50, bank70, bank48, bank72, bank49, bank73, bank51, bank71, bank62, bank61, bank64] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case0 : (children 0).all noEight = true := by
  rw [transport0]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok0, bank_ok990, bank_ok77, bank_ok666, bank_ok54, bank_ok988, bank_ok76, bank_ok700, bank_ok56, bank_ok984, bank_ok75, bank_ok861, bank_ok63, bank_ok982, bank_ok74, bank_ok888, bank_ok65, bank_ok38, bank_ok78, bank_ok47, bank_ok39, bank_ok58, bank_ok40, bank_ok57, bank_ok43, bank_ok67, bank_ok44, bank_ok66, bank_ok42, bank_ok59, bank_ok41, bank_ok60, bank_ok46, bank_ok68, bank_ok45, bank_ok69, bank_ok53, bank_ok52, bank_ok55, bank_ok50, bank_ok70, bank_ok48, bank_ok72, bank_ok49, bank_ok73, bank_ok51, bank_ok71, bank_ok62, bank_ok61, bank_ok64]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_0 : (((firsts.drop 0).take 1).all (dead 9)) = true := by
  have h := firstPass 0 (by decide +kernel) case0
  change dead 9 (atFirst 0) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport1 : children 1 = [bank78, bank47, bank425, bank97, bank434, bank134, bank433, bank260, bank441, bank293, bank440, bank213, bank435, bank180, bank436, bank374, bank442, bank345, bank443, bank247, bank246, bank975, bank450, bank249, bank248, bank972, bank449, bank418, bank417, bank978, bank451, bank420, bank419, bank971, bank448, bank431, bank430, bank432, bank428, bank444, bank426, bank446, bank427, bank447, bank429, bank445, bank438, bank437, bank439] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case1 : (children 1).all noEight = true := by
  rw [transport1]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok78, bank_ok47, bank_ok425, bank_ok97, bank_ok434, bank_ok134, bank_ok433, bank_ok260, bank_ok441, bank_ok293, bank_ok440, bank_ok213, bank_ok435, bank_ok180, bank_ok436, bank_ok374, bank_ok442, bank_ok345, bank_ok443, bank_ok247, bank_ok246, bank_ok975, bank_ok450, bank_ok249, bank_ok248, bank_ok972, bank_ok449, bank_ok418, bank_ok417, bank_ok978, bank_ok451, bank_ok420, bank_ok419, bank_ok971, bank_ok448, bank_ok431, bank_ok430, bank_ok432, bank_ok428, bank_ok444, bank_ok426, bank_ok446, bank_ok427, bank_ok447, bank_ok429, bank_ok445, bank_ok438, bank_ok437, bank_ok439]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_1 : (((firsts.drop 1).take 1).all (dead 9)) = true := by
  have h := firstPass 1 (by decide +kernel) case1
  change dead 9 (atFirst 1) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport2 : children 2 = [bank9, bank6, bank424, bank292, bank17, bank15, bank991, bank322, bank716, bank302, bank82, bank80, bank714, bank301, bank254, bank251, bank874, bank311, bank44, bank293, bank93, bank304, bank130, bank303, bank256, bank314, bank289, bank321, bank313, bank209, bank305, bank176, bank306, bank291, bank315, bank290, bank316, bank299, bank298, bank300, bank296, bank317, bank294, bank319, bank295, bank320, bank297, bank318, bank307, bank308, bank310, bank309, bank312] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case2 : (children 2).all noEight = true := by
  rw [transport2]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok6, bank_ok424, bank_ok292, bank_ok17, bank_ok15, bank_ok991, bank_ok322, bank_ok716, bank_ok302, bank_ok82, bank_ok80, bank_ok714, bank_ok301, bank_ok254, bank_ok251, bank_ok874, bank_ok311, bank_ok44, bank_ok293, bank_ok93, bank_ok304, bank_ok130, bank_ok303, bank_ok256, bank_ok314, bank_ok289, bank_ok321, bank_ok313, bank_ok209, bank_ok305, bank_ok176, bank_ok306, bank_ok291, bank_ok315, bank_ok290, bank_ok316, bank_ok299, bank_ok298, bank_ok300, bank_ok296, bank_ok317, bank_ok294, bank_ok319, bank_ok295, bank_ok320, bank_ok297, bank_ok318, bank_ok307, bank_ok308, bank_ok310, bank_ok309, bank_ok312]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_2 : (((firsts.drop 2).take 1).all (dead 9)) = true := by
  have h := firstPass 2 (by decide +kernel) case2
  change dead 9 (atFirst 2) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport3 : children 3 = [bank66, bank440, bank115, bank744, bank154, bank726, bank278, bank895, bank321, bank313, bank894, bank229, bank777, bank196, bank795, bank392, bank897, bank363, bank983, bank898, bank403, bank404, bank971, bank903, bank632, bank610, bank691, bank539, bank899, bank485, bank901, bank582, bank583, bank976, bank905, bank515, bank902, bank570, bank900, bank586, bank587, bank973, bank904, bank826, bank811, bank877, bank845, bank843, bank846, bank844, bank917, bank896] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case3 : (children 3).all noEight = true := by
  rw [transport3]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok66, bank_ok440, bank_ok115, bank_ok744, bank_ok154, bank_ok726, bank_ok278, bank_ok895, bank_ok321, bank_ok313, bank_ok894, bank_ok229, bank_ok777, bank_ok196, bank_ok795, bank_ok392, bank_ok897, bank_ok363, bank_ok983, bank_ok898, bank_ok403, bank_ok404, bank_ok971, bank_ok903, bank_ok632, bank_ok610, bank_ok691, bank_ok539, bank_ok899, bank_ok485, bank_ok901, bank_ok582, bank_ok583, bank_ok976, bank_ok905, bank_ok515, bank_ok902, bank_ok570, bank_ok900, bank_ok586, bank_ok587, bank_ok973, bank_ok904, bank_ok826, bank_ok811, bank_ok877, bank_ok845, bank_ok843, bank_ok846, bank_ok844, bank_ok917, bank_ok896]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_3 : (((firsts.drop 3).take 1).all (dead 9)) = true := by
  have h := firstPass 3 (by decide +kernel) case3
  change dead 9 (atFirst 3) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport4 : children 4 = [bank9, bank2, bank416, bank133, bank87, bank84, bank678, bank143, bank25, bank22, bank985, bank162, bank892, bank153, bank82, bank79, bank890, bank152, bank40, bank134, bank89, bank146, bank126, bank163, bank145, bank129, bank155, bank130, bank154, bank128, bank147, bank127, bank148, bank132, bank156, bank131, bank157, bank142, bank140, bank141, bank139, bank144, bank137, bank158, bank135, bank160, bank136, bank161, bank138, bank159, bank150, bank149, bank151] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case4 : (children 4).all noEight = true := by
  rw [transport4]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok2, bank_ok416, bank_ok133, bank_ok87, bank_ok84, bank_ok678, bank_ok143, bank_ok25, bank_ok22, bank_ok985, bank_ok162, bank_ok892, bank_ok153, bank_ok82, bank_ok79, bank_ok890, bank_ok152, bank_ok40, bank_ok134, bank_ok89, bank_ok146, bank_ok126, bank_ok163, bank_ok145, bank_ok129, bank_ok155, bank_ok130, bank_ok154, bank_ok128, bank_ok147, bank_ok127, bank_ok148, bank_ok132, bank_ok156, bank_ok131, bank_ok157, bank_ok142, bank_ok140, bank_ok141, bank_ok139, bank_ok144, bank_ok137, bank_ok158, bank_ok135, bank_ok160, bank_ok136, bank_ok161, bank_ok138, bank_ok159, bank_ok150, bank_ok149, bank_ok151]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_4 : (((firsts.drop 4).take 1).all (dead 9)) = true := by
  have h := firstPass 4 (by decide +kernel) case4
  change dead 9 (atFirst 4) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport5 : children 5 = [bank57, bank433, bank106, bank719, bank163, bank145, bank718, bank270, bank727, bank303, bank726, bank222, bank721, bank189, bank989, bank722, bank243, bank242, bank972, bank734, bank382, bank728, bank353, bank729, bank624, bank602, bank682, bank651, bank649, bank650, bank648, bank755, bank720, bank530, bank730, bank476, bank732, bank506, bank733, bank559, bank731, bank702, bank701, bank979, bank736, bank706, bank705, bank973, bank735, bank724, bank723, bank725] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case5 : (children 5).all noEight = true := by
  rw [transport5]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok57, bank_ok433, bank_ok106, bank_ok719, bank_ok163, bank_ok145, bank_ok718, bank_ok270, bank_ok727, bank_ok303, bank_ok726, bank_ok222, bank_ok721, bank_ok189, bank_ok989, bank_ok722, bank_ok243, bank_ok242, bank_ok972, bank_ok734, bank_ok382, bank_ok728, bank_ok353, bank_ok729, bank_ok624, bank_ok602, bank_ok682, bank_ok651, bank_ok649, bank_ok650, bank_ok648, bank_ok755, bank_ok720, bank_ok530, bank_ok730, bank_ok476, bank_ok732, bank_ok506, bank_ok733, bank_ok559, bank_ok731, bank_ok702, bank_ok701, bank_ok979, bank_ok736, bank_ok706, bank_ok705, bank_ok973, bank_ok735, bank_ok724, bank_ok723, bank_ok725]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_5 : (((firsts.drop 5).take 1).all (dead 9)) = true := by
  have h := firstPass 5 (by decide +kernel) case5
  change dead 9 (atFirst 5) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport6 : children 6 = [bank9, bank1, bank415, bank96, bank87, bank83, bank675, bank104, bank33, bank30, bank889, bank113, bank17, bank14, bank891, bank114, bank39, bank97, bank88, bank123, bank107, bank89, bank106, bank92, bank116, bank93, bank115, bank91, bank108, bank90, bank109, bank95, bank117, bank94, bank118, bank103, bank102, bank105, bank100, bank119, bank98, bank121, bank99, bank122, bank101, bank120, bank111, bank110, bank112] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case6 : (children 6).all noEight = true := by
  rw [transport6]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok1, bank_ok415, bank_ok96, bank_ok87, bank_ok83, bank_ok675, bank_ok104, bank_ok33, bank_ok30, bank_ok889, bank_ok113, bank_ok17, bank_ok14, bank_ok891, bank_ok114, bank_ok39, bank_ok97, bank_ok88, bank_ok123, bank_ok107, bank_ok89, bank_ok106, bank_ok92, bank_ok116, bank_ok93, bank_ok115, bank_ok91, bank_ok108, bank_ok90, bank_ok109, bank_ok95, bank_ok117, bank_ok94, bank_ok118, bank_ok103, bank_ok102, bank_ok105, bank_ok100, bank_ok119, bank_ok98, bank_ok121, bank_ok99, bank_ok122, bank_ok101, bank_ok120, bank_ok111, bank_ok110, bank_ok112]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_6 : (((firsts.drop 6).take 1).all (dead 9)) = true := by
  have h := firstPass 6 (by decide +kernel) case6
  change dead 9 (atFirst 6) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport7 : children 7 = [bank58, bank434, bank123, bank107, bank737, bank146, bank719, bank271, bank745, bank304, bank744, bank223, bank992, bank739, bank190, bank740, bank245, bank244, bank975, bank752, bank383, bank746, bank354, bank747, bank625, bank603, bank683, bank531, bank748, bank477, bank993, bank750, bank670, bank668, bank669, bank667, bank755, bank738, bank507, bank751, bank560, bank749, bank704, bank703, bank981, bank754, bank708, bank707, bank976, bank753, bank742, bank741, bank743] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case7 : (children 7).all noEight = true := by
  rw [transport7]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok58, bank_ok434, bank_ok123, bank_ok107, bank_ok737, bank_ok146, bank_ok719, bank_ok271, bank_ok745, bank_ok304, bank_ok744, bank_ok223, bank_ok992, bank_ok739, bank_ok190, bank_ok740, bank_ok245, bank_ok244, bank_ok975, bank_ok752, bank_ok383, bank_ok746, bank_ok354, bank_ok747, bank_ok625, bank_ok603, bank_ok683, bank_ok531, bank_ok748, bank_ok477, bank_ok993, bank_ok750, bank_ok670, bank_ok668, bank_ok669, bank_ok667, bank_ok755, bank_ok738, bank_ok507, bank_ok751, bank_ok560, bank_ok749, bank_ok704, bank_ok703, bank_ok981, bank_ok754, bank_ok708, bank_ok707, bank_ok976, bank_ok753, bank_ok742, bank_ok741, bank_ok743]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_7 : (((firsts.drop 7).take 1).all (dead 9)) = true := by
  have h := firstPass 7 (by decide +kernel) case7
  change dead 9 (atFirst 7) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport8 : children 8 = [bank9, bank5, bank423, bank259, bank33, bank31, bank713, bank268, bank25, bank23, bank715, bank269, bank254, bank250, bank870, bank276, bank43, bank260, bank92, bank271, bank129, bank270, bank255, bank286, bank279, bank256, bank278, bank208, bank272, bank175, bank273, bank258, bank280, bank257, bank281, bank266, bank265, bank267, bank263, bank282, bank261, bank284, bank262, bank285, bank264, bank283, bank275, bank274, bank277] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case8 : (children 8).all noEight = true := by
  rw [transport8]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok5, bank_ok423, bank_ok259, bank_ok33, bank_ok31, bank_ok713, bank_ok268, bank_ok25, bank_ok23, bank_ok715, bank_ok269, bank_ok254, bank_ok250, bank_ok870, bank_ok276, bank_ok43, bank_ok260, bank_ok92, bank_ok271, bank_ok129, bank_ok270, bank_ok255, bank_ok286, bank_ok279, bank_ok256, bank_ok278, bank_ok208, bank_ok272, bank_ok175, bank_ok273, bank_ok258, bank_ok280, bank_ok257, bank_ok281, bank_ok266, bank_ok265, bank_ok267, bank_ok263, bank_ok282, bank_ok261, bank_ok284, bank_ok262, bank_ok285, bank_ok264, bank_ok283, bank_ok275, bank_ok274, bank_ok277]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_8 : (((firsts.drop 8).take 1).all (dead 9)) = true := by
  have h := firstPass 8 (by decide +kernel) case8
  change dead 9 (atFirst 8) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport9 : children 9 = [bank67, bank441, bank116, bank745, bank155, bank727, bank286, bank279, bank906, bank314, bank895, bank230, bank778, bank197, bank796, bank393, bank986, bank908, bank364, bank909, bank405, bank406, bank978, bank914, bank633, bank611, bank692, bank540, bank910, bank486, bank912, bank584, bank585, bank981, bank916, bank516, bank987, bank913, bank571, bank911, bank588, bank589, bank979, bank915, bank827, bank812, bank878, bank862, bank863, bank865, bank864, bank917, bank907] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case9 : (children 9).all noEight = true := by
  rw [transport9]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok67, bank_ok441, bank_ok116, bank_ok745, bank_ok155, bank_ok727, bank_ok286, bank_ok279, bank_ok906, bank_ok314, bank_ok895, bank_ok230, bank_ok778, bank_ok197, bank_ok796, bank_ok393, bank_ok986, bank_ok908, bank_ok364, bank_ok909, bank_ok405, bank_ok406, bank_ok978, bank_ok914, bank_ok633, bank_ok611, bank_ok692, bank_ok540, bank_ok910, bank_ok486, bank_ok912, bank_ok584, bank_ok585, bank_ok981, bank_ok916, bank_ok516, bank_ok987, bank_ok913, bank_ok571, bank_ok911, bank_ok588, bank_ok589, bank_ok979, bank_ok915, bank_ok827, bank_ok812, bank_ok878, bank_ok862, bank_ok863, bank_ok865, bank_ok864, bank_ok917, bank_ok907]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_9 : (((firsts.drop 9).take 1).all (dead 9)) = true := by
  have h := firstPass 9 (by decide +kernel) case9
  change dead 9 (atFirst 9) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport10 : children 10 = [bank9, bank7, bank421, bank344, bank45, bank345, bank94, bank354, bank131, bank353, bank257, bank364, bank290, bank363, bank21, bank19, bank768, bank355, bank13, bank11, bank788, bank357, bank341, bank337, bank859, bank361, bank211, bank356, bank178, bank358, bank343, bank365, bank342, bank371, bank366, bank351, bank350, bank352, bank348, bank367, bank346, bank369, bank347, bank370, bank349, bank368, bank360, bank359, bank362] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case10 : (children 10).all noEight = true := by
  rw [transport10]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok7, bank_ok421, bank_ok344, bank_ok45, bank_ok345, bank_ok94, bank_ok354, bank_ok131, bank_ok353, bank_ok257, bank_ok364, bank_ok290, bank_ok363, bank_ok21, bank_ok19, bank_ok768, bank_ok355, bank_ok13, bank_ok11, bank_ok788, bank_ok357, bank_ok341, bank_ok337, bank_ok859, bank_ok361, bank_ok211, bank_ok356, bank_ok178, bank_ok358, bank_ok343, bank_ok365, bank_ok342, bank_ok371, bank_ok366, bank_ok351, bank_ok350, bank_ok352, bank_ok348, bank_ok367, bank_ok346, bank_ok369, bank_ok347, bank_ok370, bank_ok349, bank_ok368, bank_ok360, bank_ok359, bank_ok362]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_10 : (((firsts.drop 10).take 1).all (dead 9)) = true := by
  have h := firstPass 10 (by decide +kernel) case10
  change dead 9 (atFirst 10) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport11 : children 11 = [bank69, bank443, bank118, bank747, bank157, bank729, bank281, bank909, bank316, bank983, bank898, bank325, bank326, bank971, bank939, bank234, bank780, bank201, bank798, bank395, bank922, bank371, bank366, bank933, bank635, bank613, bank694, bank542, bank935, bank488, bank937, bank590, bank591, bank977, bank941, bank518, bank938, bank573, bank936, bank596, bank597, bank974, bank940, bank837, bank822, bank830, bank815, bank881, bank849, bank847, bank850, bank848, bank942, bank934] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case11 : (children 11).all noEight = true := by
  rw [transport11]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok69, bank_ok443, bank_ok118, bank_ok747, bank_ok157, bank_ok729, bank_ok281, bank_ok909, bank_ok316, bank_ok983, bank_ok898, bank_ok325, bank_ok326, bank_ok971, bank_ok939, bank_ok234, bank_ok780, bank_ok201, bank_ok798, bank_ok395, bank_ok922, bank_ok371, bank_ok366, bank_ok933, bank_ok635, bank_ok613, bank_ok694, bank_ok542, bank_ok935, bank_ok488, bank_ok937, bank_ok590, bank_ok591, bank_ok977, bank_ok941, bank_ok518, bank_ok938, bank_ok573, bank_ok936, bank_ok596, bank_ok597, bank_ok974, bank_ok940, bank_ok837, bank_ok822, bank_ok830, bank_ok815, bank_ok881, bank_ok849, bank_ok847, bank_ok850, bank_ok848, bank_ok942, bank_ok934]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_11 : (((firsts.drop 11).take 1).all (dead 9)) = true := by
  have h := firstPass 11 (by decide +kernel) case11
  change dead 9 (atFirst 11) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport12 : children 12 = [bank9, bank3, bank335, bank177, bank172, bank168, bank664, bank187, bank29, bank26, bank918, bank198, bank13, bank10, bank931, bank200, bank41, bank180, bank90, bank190, bank127, bank189, bank175, bank197, bank176, bank196, bank174, bank191, bank173, bank206, bank192, bank179, bank199, bank178, bank201, bank186, bank185, bank188, bank183, bank202, bank181, bank204, bank182, bank205, bank184, bank203, bank194, bank193, bank195] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case12 : (children 12).all noEight = true := by
  rw [transport12]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok3, bank_ok335, bank_ok177, bank_ok172, bank_ok168, bank_ok664, bank_ok187, bank_ok29, bank_ok26, bank_ok918, bank_ok198, bank_ok13, bank_ok10, bank_ok931, bank_ok200, bank_ok41, bank_ok180, bank_ok90, bank_ok190, bank_ok127, bank_ok189, bank_ok175, bank_ok197, bank_ok176, bank_ok196, bank_ok174, bank_ok191, bank_ok173, bank_ok206, bank_ok192, bank_ok179, bank_ok199, bank_ok178, bank_ok201, bank_ok186, bank_ok185, bank_ok188, bank_ok183, bank_ok202, bank_ok181, bank_ok204, bank_ok182, bank_ok205, bank_ok184, bank_ok203, bank_ok194, bank_ok193, bank_ok195]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_12 : (((firsts.drop 12).take 1).all (dead 9)) = true := by
  have h := firstPass 12 (by decide +kernel) case12
  change dead 9 (atFirst 12) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport13 : children 13 = [bank60, bank436, bank109, bank740, bank148, bank989, bank722, bank167, bank166, bank972, bank803, bank273, bank796, bank306, bank795, bank225, bank772, bank206, bank192, bank790, bank387, bank797, bank358, bank798, bank642, bank620, bank628, bank606, bank686, bank655, bank653, bank654, bank652, bank806, bank791, bank534, bank799, bank480, bank801, bank510, bank802, bank563, bank800, bank759, bank758, bank980, bank805, bank763, bank762, bank974, bank804, bank793, bank792, bank794] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case13 : (children 13).all noEight = true := by
  rw [transport13]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok60, bank_ok436, bank_ok109, bank_ok740, bank_ok148, bank_ok989, bank_ok722, bank_ok167, bank_ok166, bank_ok972, bank_ok803, bank_ok273, bank_ok796, bank_ok306, bank_ok795, bank_ok225, bank_ok772, bank_ok206, bank_ok192, bank_ok790, bank_ok387, bank_ok797, bank_ok358, bank_ok798, bank_ok642, bank_ok620, bank_ok628, bank_ok606, bank_ok686, bank_ok655, bank_ok653, bank_ok654, bank_ok652, bank_ok806, bank_ok791, bank_ok534, bank_ok799, bank_ok480, bank_ok801, bank_ok510, bank_ok802, bank_ok563, bank_ok800, bank_ok759, bank_ok758, bank_ok980, bank_ok805, bank_ok763, bank_ok762, bank_ok974, bank_ok804, bank_ok793, bank_ok792, bank_ok794]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_13 : (((firsts.drop 13).take 1).all (dead 9)) = true := by
  have h := firstPass 13 (by decide +kernel) case13
  change dead 9 (atFirst 13) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport14 : children 14 = [bank9, bank4, bank336, bank210, bank172, bank169, bank676, bank220, bank37, bank34, bank919, bank231, bank21, bank18, bank932, bank233, bank42, bank213, bank91, bank223, bank128, bank222, bank208, bank230, bank209, bank229, bank207, bank239, bank224, bank174, bank225, bank212, bank232, bank211, bank234, bank219, bank218, bank221, bank216, bank235, bank214, bank237, bank215, bank238, bank217, bank236, bank227, bank226, bank228] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case14 : (children 14).all noEight = true := by
  rw [transport14]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok4, bank_ok336, bank_ok210, bank_ok172, bank_ok169, bank_ok676, bank_ok220, bank_ok37, bank_ok34, bank_ok919, bank_ok231, bank_ok21, bank_ok18, bank_ok932, bank_ok233, bank_ok42, bank_ok213, bank_ok91, bank_ok223, bank_ok128, bank_ok222, bank_ok208, bank_ok230, bank_ok209, bank_ok229, bank_ok207, bank_ok239, bank_ok224, bank_ok174, bank_ok225, bank_ok212, bank_ok232, bank_ok211, bank_ok234, bank_ok219, bank_ok218, bank_ok221, bank_ok216, bank_ok235, bank_ok214, bank_ok237, bank_ok215, bank_ok238, bank_ok217, bank_ok236, bank_ok227, bank_ok226, bank_ok228]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_14 : (((firsts.drop 14).take 1).all (dead 9)) = true := by
  have h := firstPass 14 (by decide +kernel) case14
  change dead 9 (atFirst 14) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport15 : children 15 = [bank59, bank435, bank108, bank992, bank739, bank147, bank721, bank125, bank124, bank975, bank786, bank272, bank778, bank305, bank777, bank239, bank224, bank771, bank191, bank772, bank385, bank779, bank356, bank780, bank627, bank605, bank685, bank533, bank781, bank479, bank784, bank645, bank644, bank806, bank773, bank509, bank785, bank562, bank783, bank761, bank760, bank952, bank782, bank757, bank756, bank977, bank787, bank775, bank774, bank776] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case15 : (children 15).all noEight = true := by
  rw [transport15]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok59, bank_ok435, bank_ok108, bank_ok992, bank_ok739, bank_ok147, bank_ok721, bank_ok125, bank_ok124, bank_ok975, bank_ok786, bank_ok272, bank_ok778, bank_ok305, bank_ok777, bank_ok239, bank_ok224, bank_ok771, bank_ok191, bank_ok772, bank_ok385, bank_ok779, bank_ok356, bank_ok780, bank_ok627, bank_ok605, bank_ok685, bank_ok533, bank_ok781, bank_ok479, bank_ok784, bank_ok645, bank_ok644, bank_ok806, bank_ok773, bank_ok509, bank_ok785, bank_ok562, bank_ok783, bank_ok761, bank_ok760, bank_ok952, bank_ok782, bank_ok757, bank_ok756, bank_ok977, bank_ok787, bank_ok775, bank_ok774, bank_ok776]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_15 : (((firsts.drop 15).take 1).all (dead 9)) = true := by
  have h := firstPass 15 (by decide +kernel) case15
  change dead 9 (atFirst 15) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport16 : children 16 = [bank9, bank8, bank422, bank373, bank46, bank374, bank95, bank383, bank132, bank382, bank258, bank393, bank291, bank392, bank37, bank35, bank769, bank384, bank29, bank27, bank789, bank386, bank341, bank338, bank871, bank390, bank212, bank385, bank179, bank387, bank372, bank400, bank394, bank343, bank395, bank380, bank379, bank381, bank377, bank396, bank375, bank398, bank376, bank399, bank378, bank397, bank389, bank388, bank391] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case16 : (children 16).all noEight = true := by
  rw [transport16]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok9, bank_ok8, bank_ok422, bank_ok373, bank_ok46, bank_ok374, bank_ok95, bank_ok383, bank_ok132, bank_ok382, bank_ok258, bank_ok393, bank_ok291, bank_ok392, bank_ok37, bank_ok35, bank_ok769, bank_ok384, bank_ok29, bank_ok27, bank_ok789, bank_ok386, bank_ok341, bank_ok338, bank_ok871, bank_ok390, bank_ok212, bank_ok385, bank_ok179, bank_ok387, bank_ok372, bank_ok400, bank_ok394, bank_ok343, bank_ok395, bank_ok380, bank_ok379, bank_ok381, bank_ok377, bank_ok396, bank_ok375, bank_ok398, bank_ok376, bank_ok399, bank_ok378, bank_ok397, bank_ok389, bank_ok388, bank_ok391]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_16 : (((firsts.drop 16).take 1).all (dead 9)) = true := by
  have h := firstPass 16 (by decide +kernel) case16
  change dead 9 (atFirst 16) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport17 : children 17 = [bank68, bank442, bank117, bank746, bank156, bank728, bank280, bank986, bank908, bank315, bank897, bank287, bank288, bank978, bank929, bank232, bank779, bank199, bank797, bank400, bank394, bank921, bank365, bank922, bank634, bank612, bank693, bank541, bank924, bank487, bank927, bank594, bank595, bank952, bank925, bank517, bank928, bank572, bank926, bank592, bank593, bank980, bank930, bank829, bank814, bank880, bank839, bank840, bank942, bank923] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case17 : (children 17).all noEight = true := by
  rw [transport17]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok68, bank_ok442, bank_ok117, bank_ok746, bank_ok156, bank_ok728, bank_ok280, bank_ok986, bank_ok908, bank_ok315, bank_ok897, bank_ok287, bank_ok288, bank_ok978, bank_ok929, bank_ok232, bank_ok779, bank_ok199, bank_ok797, bank_ok400, bank_ok394, bank_ok921, bank_ok365, bank_ok922, bank_ok634, bank_ok612, bank_ok693, bank_ok541, bank_ok924, bank_ok487, bank_ok927, bank_ok594, bank_ok595, bank_ok952, bank_ok925, bank_ok517, bank_ok928, bank_ok572, bank_ok926, bank_ok592, bank_ok593, bank_ok980, bank_ok930, bank_ok829, bank_ok814, bank_ok880, bank_ok839, bank_ok840, bank_ok942, bank_ok923]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_17 : (((firsts.drop 17).take 1).all (dead 9)) = true := by
  have h := firstPass 17 (by decide +kernel) case17
  change dead 9 (atFirst 17) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport18 : children 18 = [bank51, bank429, bank82, bank81, bank709, bank558, bank101, bank560, bank138, bank559, bank264, bank571, bank297, bank570, bank13, bank12, bank767, bank561, bank217, bank562, bank184, bank563, bank378, bank572, bank349, bank573, bank456, bank453, bank679, bank556, bank461, bank458, bank875, bank568, bank555, bank553, bank554, bank552, bank557, bank524, bank574, bank470, bank576, bank500, bank577, bank551, bank575, bank564, bank565, bank567, bank566, bank569] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case18 : (children 18).all noEight = true := by
  rw [transport18]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok51, bank_ok429, bank_ok82, bank_ok81, bank_ok709, bank_ok558, bank_ok101, bank_ok560, bank_ok138, bank_ok559, bank_ok264, bank_ok571, bank_ok297, bank_ok570, bank_ok13, bank_ok12, bank_ok767, bank_ok561, bank_ok217, bank_ok562, bank_ok184, bank_ok563, bank_ok378, bank_ok572, bank_ok349, bank_ok573, bank_ok456, bank_ok453, bank_ok679, bank_ok556, bank_ok461, bank_ok458, bank_ok875, bank_ok568, bank_ok555, bank_ok553, bank_ok554, bank_ok552, bank_ok557, bank_ok524, bank_ok574, bank_ok470, bank_ok576, bank_ok500, bank_ok577, bank_ok551, bank_ok575, bank_ok564, bank_ok565, bank_ok567, bank_ok566, bank_ok569]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_18 : (((firsts.drop 18).take 1).all (dead 9)) = true := by
  have h := firstPass 18 (by decide +kernel) case18
  change dead 9 (atFirst 18) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport19 : children 19 = [bank71, bank445, bank120, bank749, bank159, bank731, bank283, bank911, bank318, bank900, bank329, bank330, bank973, bank959, bank236, bank783, bank203, bank800, bank397, bank926, bank368, bank936, bank407, bank408, bank974, bank960, bank639, bank617, bank696, bank544, bank947, bank490, bank956, bank658, bank656, bank659, bank657, bank970, bank958, bank520, bank957, bank575, bank955, bank834, bank819, bank884, bank853, bank851, bank854, bank852, bank970, bank958] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case19 : (children 19).all noEight = true := by
  rw [transport19]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok71, bank_ok445, bank_ok120, bank_ok749, bank_ok159, bank_ok731, bank_ok283, bank_ok911, bank_ok318, bank_ok900, bank_ok329, bank_ok330, bank_ok973, bank_ok959, bank_ok236, bank_ok783, bank_ok203, bank_ok800, bank_ok397, bank_ok926, bank_ok368, bank_ok936, bank_ok407, bank_ok408, bank_ok974, bank_ok960, bank_ok639, bank_ok617, bank_ok696, bank_ok544, bank_ok947, bank_ok490, bank_ok956, bank_ok658, bank_ok656, bank_ok659, bank_ok657, bank_ok970, bank_ok958, bank_ok520, bank_ok957, bank_ok575, bank_ok955, bank_ok834, bank_ok819, bank_ok884, bank_ok853, bank_ok851, bank_ok854, bank_ok852]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_19 : (((firsts.drop 19).take 1).all (dead 9)) = true := by
  have h := firstPass 19 (by decide +kernel) case19
  change dead 9 (atFirst 19) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport20 : children 20 = [bank48, bank426, bank17, bank16, bank710, bank475, bank98, bank477, bank135, bank476, bank261, bank486, bank294, bank485, bank21, bank20, bank764, bank478, bank214, bank479, bank181, bank480, bank375, bank487, bank346, bank488, bank456, bank452, bank677, bank473, bank466, bank462, bank860, bank483, bank472, bank471, bank474, bank469, bank489, bank467, bank491, bank468, bank492, bank470, bank490, bank482, bank481, bank484] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case20 : (children 20).all noEight = true := by
  rw [transport20]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok48, bank_ok426, bank_ok17, bank_ok16, bank_ok710, bank_ok475, bank_ok98, bank_ok477, bank_ok135, bank_ok476, bank_ok261, bank_ok486, bank_ok294, bank_ok485, bank_ok21, bank_ok20, bank_ok764, bank_ok478, bank_ok214, bank_ok479, bank_ok181, bank_ok480, bank_ok375, bank_ok487, bank_ok346, bank_ok488, bank_ok456, bank_ok452, bank_ok677, bank_ok473, bank_ok466, bank_ok462, bank_ok860, bank_ok483, bank_ok472, bank_ok471, bank_ok474, bank_ok469, bank_ok489, bank_ok467, bank_ok491, bank_ok468, bank_ok492, bank_ok470, bank_ok490, bank_ok482, bank_ok481, bank_ok484]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_20 : (((firsts.drop 20).take 1).all (dead 9)) = true := by
  have h := firstPass 20 (by decide +kernel) case20
  change dead 9 (atFirst 20) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport21 : children 21 = [bank72, bank446, bank121, bank993, bank750, bank160, bank732, bank284, bank912, bank319, bank901, bank331, bank332, bank976, bank964, bank237, bank784, bank204, bank801, bank398, bank927, bank369, bank937, bank409, bank410, bank977, bank965, bank640, bank618, bank697, bank545, bank948, bank491, bank961, bank521, bank962, bank576, bank956, bank673, bank671, bank674, bank672, bank970, bank963, bank838, bank823, bank835, bank820, bank885, bank857, bank855, bank858, bank856, bank970, bank963] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case21 : (children 21).all noEight = true := by
  rw [transport21]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok72, bank_ok446, bank_ok121, bank_ok993, bank_ok750, bank_ok160, bank_ok732, bank_ok284, bank_ok912, bank_ok319, bank_ok901, bank_ok331, bank_ok332, bank_ok976, bank_ok964, bank_ok237, bank_ok784, bank_ok204, bank_ok801, bank_ok398, bank_ok927, bank_ok369, bank_ok937, bank_ok409, bank_ok410, bank_ok977, bank_ok965, bank_ok640, bank_ok618, bank_ok697, bank_ok545, bank_ok948, bank_ok491, bank_ok961, bank_ok521, bank_ok962, bank_ok576, bank_ok956, bank_ok673, bank_ok671, bank_ok674, bank_ok672, bank_ok970, bank_ok963, bank_ok838, bank_ok823, bank_ok835, bank_ok820, bank_ok885, bank_ok857, bank_ok855, bank_ok858, bank_ok856]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_21 : (((firsts.drop 21).take 1).all (dead 9)) = true := by
  have h := firstPass 21 (by decide +kernel) case21
  change dead 9 (atFirst 21) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport22 : children 22 = [bank62, bank438, bank111, bank742, bank150, bank724, bank253, bank825, bank307, bank310, bank826, bank227, bank775, bank194, bank793, bank340, bank828, bank360, bank837, bank830, bank630, bank608, bank689, bank465, bank831, bank482, bank838, bank835, bank460, bank833, bank564, bank567, bank834] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case22 : (children 22).all noEight = true := by
  rw [transport22]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok62, bank_ok438, bank_ok111, bank_ok742, bank_ok150, bank_ok724, bank_ok253, bank_ok825, bank_ok307, bank_ok310, bank_ok826, bank_ok227, bank_ok775, bank_ok194, bank_ok793, bank_ok340, bank_ok828, bank_ok360, bank_ok837, bank_ok830, bank_ok630, bank_ok608, bank_ok689, bank_ok465, bank_ok831, bank_ok482, bank_ok838, bank_ok835, bank_ok460, bank_ok833, bank_ok564, bank_ok567, bank_ok834]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_22 : (((firsts.drop 22).take 1).all (dead 9)) = true := by
  have h := firstPass 22 (by decide +kernel) case22
  change dead 9 (atFirst 22) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport23 : children 23 = [bank61, bank437, bank110, bank741, bank149, bank723, bank254, bank252, bank893, bank810, bank275, bank274, bank827, bank812, bank308, bank309, bank811, bank226, bank774, bank193, bank792, bank341, bank339, bank920, bank813, bank389, bank388, bank829, bank814, bank359, bank822, bank815, bank629, bank607, bank688, bank466, bank464, bank943, bank816, bank536, bank535, bank832, bank817, bank481, bank823, bank820, bank461, bank459, bank954, bank818, bank512, bank511, bank836, bank821, bank565, bank566, bank819, bank808, bank807, bank824, bank809] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case23 : (children 23).all noEight = true := by
  rw [transport23]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok61, bank_ok437, bank_ok110, bank_ok741, bank_ok149, bank_ok723, bank_ok254, bank_ok252, bank_ok893, bank_ok810, bank_ok275, bank_ok274, bank_ok827, bank_ok812, bank_ok308, bank_ok309, bank_ok811, bank_ok226, bank_ok774, bank_ok193, bank_ok792, bank_ok341, bank_ok339, bank_ok920, bank_ok813, bank_ok389, bank_ok388, bank_ok829, bank_ok814, bank_ok359, bank_ok822, bank_ok815, bank_ok629, bank_ok607, bank_ok688, bank_ok466, bank_ok464, bank_ok943, bank_ok816, bank_ok536, bank_ok535, bank_ok832, bank_ok817, bank_ok481, bank_ok823, bank_ok820, bank_ok461, bank_ok459, bank_ok954, bank_ok818, bank_ok512, bank_ok511, bank_ok836, bank_ok821, bank_ok565, bank_ok566, bank_ok819, bank_ok808, bank_ok807, bank_ok824, bank_ok809]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_23 : (((firsts.drop 23).take 1).all (dead 9)) = true := by
  have h := firstPass 23 (by decide +kernel) case23
  change dead 9 (atFirst 23) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport24 : children 24 = [bank64, bank439, bank112, bank743, bank151, bank725, bank277, bank878, bank312, bank877, bank323, bank324, bank917, bank879, bank228, bank776, bank195, bank794, bank391, bank880, bank362, bank881, bank401, bank402, bank942, bank882, bank631, bank609, bank690, bank538, bank883, bank484, bank885, bank547, bank548, bank970, bank887, bank514, bank886, bank569, bank884, bank580, bank581, bank970, bank887, bank824, bank809, bank876] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case24 : (children 24).all noEight = true := by
  rw [transport24]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok64, bank_ok439, bank_ok112, bank_ok743, bank_ok151, bank_ok725, bank_ok277, bank_ok878, bank_ok312, bank_ok877, bank_ok323, bank_ok324, bank_ok917, bank_ok879, bank_ok228, bank_ok776, bank_ok195, bank_ok794, bank_ok391, bank_ok880, bank_ok362, bank_ok881, bank_ok401, bank_ok402, bank_ok942, bank_ok882, bank_ok631, bank_ok609, bank_ok690, bank_ok538, bank_ok883, bank_ok484, bank_ok885, bank_ok547, bank_ok548, bank_ok970, bank_ok887, bank_ok514, bank_ok886, bank_ok569, bank_ok884, bank_ok580, bank_ok581, bank_ok824, bank_ok809, bank_ok876]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_24 : (((firsts.drop 24).take 1).all (dead 9)) = true := by
  have h := firstPass 24 (by decide +kernel) case24
  change dead 9 (atFirst 24) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport25 : children 25 = [bank53, bank431, bank86, bank623, bank142, bank141, bank624, bank266, bank633, bank299, bank632, bank171, bank626, bank186, bank642, bank628, bank380, bank634, bank351, bank635, bank496, bank636, bank455, bank638, bank502, bank643, bank641, bank555, bank554, bank639, bank630, bank629, bank631] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case25 : (children 25).all noEight = true := by
  rw [transport25]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok53, bank_ok431, bank_ok86, bank_ok623, bank_ok142, bank_ok141, bank_ok624, bank_ok266, bank_ok633, bank_ok299, bank_ok632, bank_ok171, bank_ok626, bank_ok186, bank_ok642, bank_ok628, bank_ok380, bank_ok634, bank_ok351, bank_ok635, bank_ok496, bank_ok636, bank_ok455, bank_ok638, bank_ok502, bank_ok643, bank_ok641, bank_ok555, bank_ok554, bank_ok639, bank_ok630, bank_ok629, bank_ok631]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_25 : (((firsts.drop 25).take 1).all (dead 9)) = true := by
  have h := firstPass 25 (by decide +kernel) case25
  change dead 9 (atFirst 25) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport26 : children 26 = [bank52, bank430, bank87, bank85, bank717, bank601, bank103, bank102, bank625, bank603, bank140, bank139, bank602, bank265, bank611, bank298, bank610, bank172, bank170, bank770, bank604, bank219, bank218, bank627, bank605, bank185, bank620, bank606, bank379, bank612, bank350, bank613, bank497, bank495, bank944, bank614, bank456, bank454, bank953, bank616, bank599, bank598, bank622, bank600, bank526, bank525, bank637, bank615, bank472, bank471, bank640, bank618, bank501, bank621, bank619, bank553, bank552, bank617, bank608, bank607, bank609] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case26 : (children 26).all noEight = true := by
  rw [transport26]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok52, bank_ok430, bank_ok87, bank_ok85, bank_ok717, bank_ok601, bank_ok103, bank_ok102, bank_ok625, bank_ok603, bank_ok140, bank_ok139, bank_ok602, bank_ok265, bank_ok611, bank_ok298, bank_ok610, bank_ok172, bank_ok170, bank_ok770, bank_ok604, bank_ok219, bank_ok218, bank_ok627, bank_ok605, bank_ok185, bank_ok620, bank_ok606, bank_ok379, bank_ok612, bank_ok350, bank_ok613, bank_ok497, bank_ok495, bank_ok944, bank_ok614, bank_ok456, bank_ok454, bank_ok953, bank_ok616, bank_ok599, bank_ok598, bank_ok622, bank_ok600, bank_ok526, bank_ok525, bank_ok637, bank_ok615, bank_ok472, bank_ok471, bank_ok640, bank_ok618, bank_ok501, bank_ok621, bank_ok619, bank_ok553, bank_ok552, bank_ok617, bank_ok608, bank_ok607, bank_ok609]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_26 : (((firsts.drop 26).take 1).all (dead 9)) = true := by
  have h := firstPass 26 (by decide +kernel) case26
  change dead 9 (atFirst 26) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport27 : children 27 = [bank55, bank432, bank105, bank683, bank144, bank682, bank165, bank164, bank755, bank684, bank267, bank692, bank300, bank691, bank221, bank685, bank188, bank686, bank241, bank240, bank806, bank687, bank381, bank693, bank352, bank694, bank622, bank600, bank681, bank528, bank695, bank474, bank697, bank504, bank698, bank557, bank696, bank550, bank549, bank970, bank699, bank579, bank578, bank970, bank699, bank689, bank688, bank690] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case27 : (children 27).all noEight = true := by
  rw [transport27]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok55, bank_ok432, bank_ok105, bank_ok683, bank_ok144, bank_ok682, bank_ok165, bank_ok164, bank_ok755, bank_ok684, bank_ok267, bank_ok692, bank_ok300, bank_ok691, bank_ok221, bank_ok685, bank_ok188, bank_ok686, bank_ok241, bank_ok240, bank_ok806, bank_ok687, bank_ok381, bank_ok693, bank_ok352, bank_ok694, bank_ok622, bank_ok600, bank_ok681, bank_ok528, bank_ok695, bank_ok474, bank_ok697, bank_ok504, bank_ok698, bank_ok557, bank_ok696, bank_ok550, bank_ok549, bank_ok970, bank_ok699, bank_ok579, bank_ok578, bank_ok689, bank_ok688, bank_ok690]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_27 : (((firsts.drop 27).take 1).all (dead 9)) = true := by
  have h := firstPass 27 (by decide +kernel) case27
  change dead 9 (atFirst 27) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport28 : children 28 = [bank49, bank427, bank25, bank24, bank711, bank505, bank99, bank507, bank136, bank506, bank262, bank516, bank295, bank515, bank29, bank28, bank765, bank508, bank215, bank509, bank182, bank510, bank376, bank517, bank347, bank518, bank497, bank493, bank665, bank503, bank461, bank457, bank872, bank513, bank502, bank501, bank504, bank499, bank519, bank468, bank521, bank498, bank522, bank500, bank520, bank512, bank511, bank514] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case28 : (children 28).all noEight = true := by
  rw [transport28]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok49, bank_ok427, bank_ok25, bank_ok24, bank_ok711, bank_ok505, bank_ok99, bank_ok507, bank_ok136, bank_ok506, bank_ok262, bank_ok516, bank_ok295, bank_ok515, bank_ok29, bank_ok28, bank_ok765, bank_ok508, bank_ok215, bank_ok509, bank_ok182, bank_ok510, bank_ok376, bank_ok517, bank_ok347, bank_ok518, bank_ok497, bank_ok493, bank_ok665, bank_ok503, bank_ok461, bank_ok457, bank_ok872, bank_ok513, bank_ok502, bank_ok501, bank_ok504, bank_ok499, bank_ok519, bank_ok468, bank_ok521, bank_ok498, bank_ok522, bank_ok500, bank_ok520, bank_ok512, bank_ok511, bank_ok514]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_28 : (((firsts.drop 28).take 1).all (dead 9)) = true := by
  have h := firstPass 28 (by decide +kernel) case28
  change dead 9 (atFirst 28) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport29 : children 29 = [bank73, bank447, bank122, bank751, bank161, bank733, bank285, bank987, bank913, bank320, bank902, bank333, bank334, bank979, bank968, bank238, bank785, bank205, bank802, bank399, bank928, bank370, bank938, bank411, bank412, bank980, bank969, bank643, bank621, bank641, bank619, bank698, bank546, bank949, bank492, bank962, bank662, bank660, bank663, bank661, bank970, bank967, bank522, bank966, bank577, bank957, bank836, bank821, bank886, bank866, bank867, bank869, bank868, bank970, bank967] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case29 : (children 29).all noEight = true := by
  rw [transport29]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok73, bank_ok447, bank_ok122, bank_ok751, bank_ok161, bank_ok733, bank_ok285, bank_ok987, bank_ok913, bank_ok320, bank_ok902, bank_ok333, bank_ok334, bank_ok979, bank_ok968, bank_ok238, bank_ok785, bank_ok205, bank_ok802, bank_ok399, bank_ok928, bank_ok370, bank_ok938, bank_ok411, bank_ok412, bank_ok980, bank_ok969, bank_ok643, bank_ok621, bank_ok641, bank_ok619, bank_ok698, bank_ok546, bank_ok949, bank_ok492, bank_ok962, bank_ok662, bank_ok660, bank_ok663, bank_ok661, bank_ok970, bank_ok967, bank_ok522, bank_ok966, bank_ok577, bank_ok957, bank_ok836, bank_ok821, bank_ok886, bank_ok866, bank_ok867, bank_ok869, bank_ok868]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_29 : (((firsts.drop 29).take 1).all (dead 9)) = true := by
  have h := firstPass 29 (by decide +kernel) case29
  change dead 9 (atFirst 29) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport30 : children 30 = [bank50, bank428, bank33, bank32, bank712, bank529, bank100, bank531, bank137, bank530, bank263, bank540, bank296, bank539, bank37, bank36, bank766, bank532, bank216, bank533, bank183, bank534, bank377, bank541, bank348, bank542, bank497, bank494, bank680, bank527, bank466, bank463, bank873, bank537, bank526, bank525, bank528, bank523, bank543, bank469, bank545, bank499, bank546, bank524, bank544, bank536, bank535, bank538] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case30 : (children 30).all noEight = true := by
  rw [transport30]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok50, bank_ok428, bank_ok33, bank_ok32, bank_ok712, bank_ok529, bank_ok100, bank_ok531, bank_ok137, bank_ok530, bank_ok263, bank_ok540, bank_ok296, bank_ok539, bank_ok37, bank_ok36, bank_ok766, bank_ok532, bank_ok216, bank_ok533, bank_ok183, bank_ok534, bank_ok377, bank_ok541, bank_ok348, bank_ok542, bank_ok497, bank_ok494, bank_ok680, bank_ok527, bank_ok466, bank_ok463, bank_ok873, bank_ok537, bank_ok526, bank_ok525, bank_ok528, bank_ok523, bank_ok543, bank_ok469, bank_ok545, bank_ok499, bank_ok546, bank_ok524, bank_ok544, bank_ok536, bank_ok535, bank_ok538]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_30 : (((firsts.drop 30).take 1).all (dead 9)) = true := by
  have h := firstPass 30 (by decide +kernel) case30
  change dead 9 (atFirst 30) && true = true
  rw [h]; rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transport31 : children 31 = [bank70, bank444, bank119, bank748, bank158, bank730, bank282, bank910, bank317, bank899, bank327, bank328, bank981, bank951, bank235, bank781, bank202, bank799, bank396, bank924, bank367, bank935, bank413, bank414, bank952, bank946, bank637, bank615, bank695, bank543, bank945, bank489, bank948, bank519, bank949, bank574, bank947, bank646, bank647, bank970, bank950, bank832, bank817, bank883, bank841, bank842, bank970, bank950] := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem case31 : (children 31).all noEight = true := by
  rw [transport31]
  simp only [List.all_cons, List.all_nil, Bool.true_and, bank_ok70, bank_ok444, bank_ok119, bank_ok748, bank_ok158, bank_ok730, bank_ok282, bank_ok910, bank_ok317, bank_ok899, bank_ok327, bank_ok328, bank_ok981, bank_ok951, bank_ok235, bank_ok781, bank_ok202, bank_ok799, bank_ok396, bank_ok924, bank_ok367, bank_ok935, bank_ok413, bank_ok414, bank_ok952, bank_ok946, bank_ok637, bank_ok615, bank_ok695, bank_ok543, bank_ok945, bank_ok489, bank_ok948, bank_ok519, bank_ok949, bank_ok574, bank_ok947, bank_ok646, bank_ok647, bank_ok970, bank_ok950, bank_ok832, bank_ok817, bank_ok883, bank_ok841, bank_ok842]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem first_31 : (((firsts.drop 31).take 1).all (dead 9)) = true := by
  have h := firstPass 31 (by decide +kernel) case31
  change dead 9 (atFirst 31) && true = true
  rw [h]; rfl
theorem tail_empty : (firsts.drop 32).all (dead 9) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kids_ok : firsts.all (dead 9) = true :=
  all_chunk _ _ 0 1 first_0 (all_chunk _ _ 1 1 first_1 (all_chunk _ _ 2 1 first_2 (all_chunk _ _ 3 1 first_3 (all_chunk _ _ 4 1 first_4 (all_chunk _ _ 5 1 first_5 (all_chunk _ _ 6 1 first_6 (all_chunk _ _ 7 1 first_7 (all_chunk _ _ 8 1 first_8 (all_chunk _ _ 9 1 first_9 (all_chunk _ _ 10 1 first_10 (all_chunk _ _ 11 1 first_11 (all_chunk _ _ 12 1 first_12 (all_chunk _ _ 13 1 first_13 (all_chunk _ _ 14 1 first_14 (all_chunk _ _ 15 1 first_15 (all_chunk _ _ 16 1 first_16 (all_chunk _ _ 17 1 first_17 (all_chunk _ _ 18 1 first_18 (all_chunk _ _ 19 1 first_19 (all_chunk _ _ 20 1 first_20 (all_chunk _ _ 21 1 first_21 (all_chunk _ _ 22 1 first_22 (all_chunk _ _ 23 1 first_23 (all_chunk _ _ 24 1 first_24 (all_chunk _ _ 25 1 first_25 (all_chunk _ _ 26 1 first_26 (all_chunk _ _ 27 1 first_27 (all_chunk _ _ 28 1 first_28 (all_chunk _ _ 29 1 first_29 (all_chunk _ _ 30 1 first_30 (all_chunk _ _ 31 1 first_31 (tail_empty))))))))))))))))))))))))))))))))
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok : (rootsN 10 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide +kernel
theorem monoLower (C : Circuit) (hm : Monotone2 C)
   (hr : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = full x) : 11 ≤ C.size := by
  by_contra! small
  have b := get_build C hm hr
  have lift {a b : ℕ} (le : a ≤ b) (h0 : build basicOps goal a inputs.toFinset) :
      build basicOps goal b inputs.toFinset := by
    induction le with
    | refl => exact h0
    | step _ ih => exact Or.inl ih
  have le : C.gates.length ≤ 10 := by change C.size ≤ 10; omega
  exact refute 9 inputs inputs_nodup roots_ok kids_ok goal rfl (lift le b)
end PEqualNP.Outside.V_meta_78402__k11.Mono


namespace PEqualNP.Outside.V_meta_78402__k11
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def assigned (x : Fin 6 → Bool) := (18368187167362558088 : ℕ).testBit (tableIndex x)
def wit : Circuit := ⟨[⟨.or,[0,1]⟩, ⟨.and,[6,2]⟩, ⟨.and,[3,4]⟩, ⟨.or,[8,7]⟩, ⟨.and,[5,2]⟩, ⟨.and,[0,3]⟩, ⟨.or,[11,10]⟩, ⟨.and,[12,9]⟩, ⟨.or,[8,0]⟩, ⟨.and,[14,1]⟩, ⟨.or,[15,13]⟩],16⟩
theorem upper : HasCircuitSize 6 assigned 11 := by
  refine ⟨wit,?_,by decide +kernel,by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [wit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
end PEqualNP.Outside.V_meta_78402__k11

open PEqualNP.Outside.V_meta_78402__k11 in
theorem PEqualNP.Outside.V_meta_78402__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167362558088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368187167362558088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  constructor
  · exact upper
  · intro t ht
    obtain ⟨C,hm,hsize,hev⟩ := Comparison t ht
    exact le_trans (Mono.monoLower C hm hev) hsize
