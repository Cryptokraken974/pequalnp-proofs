import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103323__k12.Signs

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

abbrev W := BitVec 164

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 82 := ((x >>> 82) ^^^ x).setWidth 82
def cuts (ws : List W) : BitVec 82 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 82) ++ (0 : BitVec 82)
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

def differs (i : Fin 82) (w : W) : Prop :=
  w.getLsbD (82+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 82) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 82+i.val < 164 := by omega
  have hi' : i.val < 164 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 82) :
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
  change (cuts ws)[j] = (BitVec.allOnes 82)[j]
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

def M120 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffff
def M60 : ℕ := 0x3ffffffffffffffffffff
def P60 : ℕ := 0x400000000000000000000
def gN : ℕ := 0xffffffffffffffffffffc00000000000000000000

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 82) x) P60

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

def changed (a b w : ℕ) : Bool := !(Nat.beq w a || Nat.beq w b)

def useful (a b w : ℕ) (k : ℕ → Bool) : Bool := Bool.rec false (k w) (changed a b w)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (useful a b (Nat.land a b) (one0 next base pre mid post)) (orB (useful a b (Nat.lor a b) (one0 next base pre mid post)) (orB (useful a b (Nat.land a (Nat.sub M120 b)) (one0 next base pre mid post)) (useful a b (Nat.land b (Nat.sub M120 a)) (one0 next base pre mid post))))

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
  orB (useful a b (Nat.land a b) (oneG next extra a b sa sb base pre mid post)) (orB (useful a b (Nat.lor a b) (oneG next extra a b sa sb base pre mid post)) (orB (useful a b (Nat.land a (Nat.sub M120 b)) (oneG next extra a b sa sb base pre mid post)) (useful a b (Nat.land b (Nat.sub M120 a)) (oneG next extra a b sa sb base pre mid post))))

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
  List.filter (changed a b) [Nat.land a b, Nat.lor a b, Nat.land a (Nat.sub M120 b), Nat.land b (Nat.sub M120 a)]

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
  cases h1 : changed a b (Nat.land a b) <;>
    cases h2 : changed a b (Nat.lor a b) <;>
    cases h3 : changed a b (Nat.land a (Nat.sub M120 b)) <;>
    cases h4 : changed a b (Nat.land b (Nat.sub M120 a)) <;>
    simp only [List.filter_cons,h1,h2,h3,h4,Bool.false_eq_true,ite_false,ite_true,List.filter_nil, List.flatMap_cons,List.flatMap_nil,List.any_append,List.any_nil,orB_eq,one0_eq,Bool.or_false,Bool.false_or]


theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN useful
  cases h1 : changed a b (Nat.land a b) <;>
    cases h2 : changed a b (Nat.lor a b) <;>
    cases h3 : changed a b (Nat.land a (Nat.sub M120 b)) <;>
    cases h4 : changed a b (Nat.land b (Nat.sub M120 a)) <;>
    simp only [List.filter_cons,h1,h2,h3,h4,Bool.false_eq_true,ite_false,ite_true,List.filter_nil, List.flatMap_cons,List.flatMap_nil,List.any_append,List.any_nil,orB_eq,oneG_eq,Bool.or_false,Bool.false_or]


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

theorem negOne60 : (-1 : BitVec 82).toNat = M60 := by decide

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

theorem opsN_mem (a b z : W) (hz : z ∈ basicOps a b) (ha : z ≠ a) (hb : z ≠ b) :
    z.toNat ∈ opsN a.toNat b.toNat := by
  apply List.mem_filter.mpr
  constructor
  · have h : [Nat.land a.toNat b.toNat, Nat.lor a.toNat b.toNat, Nat.land a.toNat (Nat.sub M120 b.toNat), Nat.land b.toNat (Nat.sub M120 a.toNat)] = (ops a b).map BitVec.toNat := by
      simp only [ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]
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
  · change reachable av (BitVec.allOnes 164 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 164)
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

private def bit (k : Fin 164) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 164) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 164) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#164)[k.val] = false; simp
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
def inputs : List W := [0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff]

def complementInputs : List W := inputs.map (fun w => ~~~w)

def targetFun (x : Fin 7 → Bool) : Bool :=
  Nat.testBit 0xfffffffffffefefeffffffeaffc0c0c0 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_rows : ∀ j : Fin 164,
    targetFun (fun i => (complementInputs.getD i.val 0)[j.val]) = (~~~goal)[j.val] := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ complementInputs, holds inputs.toFinset u := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inr rfl⟩)
  have evaluate (k : Fin 164) :
      (gs.foldl step (complementInputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (complementInputs.getD i.val 0)
    have width : complementInputs.length = 7 := rfl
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

def shuffle {n : ℕ} (p : Fin n → Fin n) (x : BitVec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => x.getLsbD (p i).val))).cast (by simp)
theorem shuffle_bit {n : ℕ} (p : Fin n → Fin n) (x : BitVec n) (i : Fin n) :
    (shuffle p x)[i.val] = x[(p i).val] := by
  simp [shuffle,← BitVec.getLsbD_eq_getElem]
theorem shuffle_injective {n : ℕ} (p q : Fin n → Fin n) (iq : ∀ i, p (q i) = i) :
    Function.Injective (shuffle p) := by
  intro a b h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have eq := congrArg (fun w : BitVec n => w[(q ⟨i,hi⟩).val]) h
  simpa only [shuffle_bit,iq] using eq
theorem shuffle_and {n : ℕ} (p : Fin n → Fin n) (a b : BitVec n) :
    shuffle p (a &&& b) = shuffle p a &&& shuffle p b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (shuffle p (a &&& b))[(⟨i,hi⟩ : Fin n).val] = _
  rw [shuffle_bit]
  simp only [BitVec.getElem_and]
  rw [show (shuffle p a)[i] = a[(p ⟨i,hi⟩).val] from shuffle_bit p a ⟨i,hi⟩,
      show (shuffle p b)[i] = b[(p ⟨i,hi⟩).val] from shuffle_bit p b ⟨i,hi⟩]
theorem shuffle_or {n : ℕ} (p : Fin n → Fin n) (a b : BitVec n) :
    shuffle p (a ||| b) = shuffle p a ||| shuffle p b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (shuffle p (a ||| b))[(⟨i,hi⟩ : Fin n).val] = _
  rw [shuffle_bit]
  simp only [BitVec.getElem_or]
  rw [show (shuffle p a)[i] = a[(p ⟨i,hi⟩).val] from shuffle_bit p a ⟨i,hi⟩,
      show (shuffle p b)[i] = b[(p ⟨i,hi⟩).val] from shuffle_bit p b ⟨i,hi⟩]
theorem shuffle_not {n : ℕ} (p : Fin n → Fin n) (a : BitVec n) :
    shuffle p (~~~a) = ~~~(shuffle p a) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (shuffle p (~~~a))[(⟨i,hi⟩ : Fin n).val] = _
  rw [shuffle_bit]
  simp only [BitVec.getElem_not]
  rw [show (shuffle p a)[i] = a[(p ⟨i,hi⟩).val] from shuffle_bit p a ⟨i,hi⟩]
theorem live_shuffle (p : Fin 164 → Fin 164) (inj : Function.Injective (shuffle p))
    (op : ∀ a b z : W, z ∈ basicOps a b → shuffle p z ∈ basicOps (shuffle p a) (shuffle p b))
    {k : ℕ} {s : Finset W} {g : W} (hl : live basicOps g k s) :
    live basicOps (shuffle p g) k (s.image (shuffle p)) := by
  induction k generalizing s with
  | zero =>
    change s = {g} at hl
    change s.image _ = {_}
    simp [hl]
  | succ k ih =>
    rcases hl with skip | ⟨a, ha, b, hb, ab, z, hz, fresh, rest, hs, tail⟩
    · exact .inl (ih skip)
    · refine .inr ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
          fun e => ab (inj e),_,op _ _ _ hz,?_,rest.image (shuffle p),?_,?_⟩
      · intro hh
        obtain ⟨v,hv,ve⟩ := Finset.mem_image.mp hh
        exact fresh (inj ve ▸ hv)
      · simp [hs,Finset.image_insert]
      · simpa [Finset.image_insert] using ih tail
def goalKind (g : W) := g = goal ∨ g = ~~~goal
def blocked (k : Nat) (s : Finset W) := ∀ g : W, goalKind g → live basicOps g k s → False
theorem op_shuffle (p : Fin 164 → Fin 164) (a b z : W) (hz : z ∈ basicOps a b) :
    shuffle p z ∈ basicOps (shuffle p a) (shuffle p b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with rfl|rfl|rfl|rfl <;> simp [shuffle_and,shuffle_or,shuffle_not]
theorem move_block {p q : Fin 164 → Fin 164} (iq : ∀ i, p (q i) = i)
    (fixed : shuffle p goal = goal) {k : Nat} {s r : Finset W}
    (maps : s.image (shuffle p) = r) (hr : blocked k r) : blocked k s := by
  intro g hg run
  have res := live_shuffle p (shuffle_injective p q iq) (op_shuffle p) run
  rw [maps] at res
  apply hr _ _ res
  rcases hg with rfl|rfl
  · exact Or.inl fixed
  · exact Or.inr (by rw [shuffle_not,fixed])
theorem rep_block (k : Nat) (ws : List W) (hn : ws.Nodup)
    (hd : nopt k (ws.map BitVec.toNat) = false) : blocked k ws.toFinset := by
  intro g hg hl
  have h := nopt_complete hg k ws hn hl
  rw [hd] at h
  contradiction
def unpack (c : List Nat) : List W := (isort c).map (BitVec.ofNat 164)
theorem unpack_eq (ws : List W) : unpack (ws.map BitVec.toNat) = isortW ws := by
  unfold unpack
  rw [←isortW_map,List.map_map]
  simp [Function.comp_def]
theorem literal_block (k : Nat) (ws : List W) (raw : List Nat)
    (eq : ws.map BitVec.toNat = raw) (hn : ws.Nodup) (hd : dead k raw = true) :
    blocked k ws.toFinset := by
  intro g hg hl
  have hp := isortW_perm ws
  have same : (isortW ws).toFinset = ws.toFinset := List.toFinset_eq_of_perm _ _ hp
  have run := nopt_complete hg k (isortW ws) (hp.nodup_iff.mpr hn) (same ▸ hl)
  rw [isortW_map,eq] at run
  rw [dead_eq,run] at hd
  contradiction

def prows1 : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 24, 25, 26, 27, 28, 29, 30, 31, 41, 42, 43, 44, 45, 46, 47, 48, 49, 32, 33, 34, 35, 36, 37, 38, 39, 40, 50, 51, 52, 53, 54, 55, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73, 58, 59, 60, 61, 62, 63, 64, 65, 75, 74, 76, 77, 78, 79, 81, 80, 82, 83, 84, 85, 90, 91, 92, 93, 86, 87, 88, 89, 95, 94, 97, 96, 99, 98, 101, 100, 103, 102, 105, 104, 106, 107, 108, 109, 110, 111, 112, 113, 123, 124, 125, 126, 127, 128, 129, 130, 131, 114, 115, 116, 117, 118, 119, 120, 121, 122, 132, 133, 134, 135, 136, 137, 138, 139, 148, 149, 150, 151, 152, 153, 154, 155, 140, 141, 142, 143, 144, 145, 146, 147, 157, 156, 158, 159, 160, 161, 163, 162]
def p1 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows1.getD j.val 0)
def qrows1 : List Nat := [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 24, 25, 26, 27, 28, 29, 30, 31, 41, 42, 43, 44, 45, 46, 47, 48, 49, 32, 33, 34, 35, 36, 37, 38, 39, 40, 50, 51, 52, 53, 54, 55, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73, 58, 59, 60, 61, 62, 63, 64, 65, 75, 74, 76, 77, 78, 79, 81, 80, 82, 83, 84, 85, 90, 91, 92, 93, 86, 87, 88, 89, 95, 94, 97, 96, 99, 98, 101, 100, 103, 102, 105, 104, 106, 107, 108, 109, 110, 111, 112, 113, 123, 124, 125, 126, 127, 128, 129, 130, 131, 114, 115, 116, 117, 118, 119, 120, 121, 122, 132, 133, 134, 135, 136, 137, 138, 139, 148, 149, 150, 151, 152, 153, 154, 155, 140, 141, 142, 143, 144, 145, 146, 147, 157, 156, 158, 159, 160, 161, 163, 162]
def q1 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows1.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_1 : ∀ j, p1 (q1 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_1 : shuffle p1 goal = goal := by decide +kernel
def prows2 : List Nat := [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19, 24, 25, 28, 29, 26, 27, 31, 30, 32, 33, 34, 38, 39, 40, 35, 36, 37, 41, 42, 43, 47, 48, 49, 44, 45, 46, 50, 51, 55, 56, 57, 52, 53, 54, 58, 59, 63, 64, 65, 60, 61, 62, 66, 67, 71, 72, 73, 68, 69, 70, 74, 75, 76, 77, 79, 78, 80, 81, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 94, 95, 96, 97, 102, 103, 104, 105, 98, 99, 100, 101, 106, 107, 110, 111, 108, 109, 113, 112, 114, 115, 116, 120, 121, 122, 117, 118, 119, 123, 124, 125, 129, 130, 131, 126, 127, 128, 132, 133, 137, 138, 139, 134, 135, 136, 140, 141, 145, 146, 147, 142, 143, 144, 148, 149, 153, 154, 155, 150, 151, 152, 156, 157, 158, 159, 161, 160, 162, 163]
def p2 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows2.getD j.val 0)
def qrows2 : List Nat := [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19, 24, 25, 28, 29, 26, 27, 31, 30, 32, 33, 34, 38, 39, 40, 35, 36, 37, 41, 42, 43, 47, 48, 49, 44, 45, 46, 50, 51, 55, 56, 57, 52, 53, 54, 58, 59, 63, 64, 65, 60, 61, 62, 66, 67, 71, 72, 73, 68, 69, 70, 74, 75, 76, 77, 79, 78, 80, 81, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 94, 95, 96, 97, 102, 103, 104, 105, 98, 99, 100, 101, 106, 107, 110, 111, 108, 109, 113, 112, 114, 115, 116, 120, 121, 122, 117, 118, 119, 123, 124, 125, 129, 130, 131, 126, 127, 128, 132, 133, 137, 138, 139, 134, 135, 136, 140, 141, 145, 146, 147, 142, 143, 144, 148, 149, 153, 154, 155, 150, 151, 152, 156, 157, 158, 159, 161, 160, 162, 163]
def q2 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows2.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_2 : ∀ j, p2 (q2 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_2 : shuffle p2 goal = goal := by decide +kernel
def prows3 : List Nat := [1, 0, 3, 2, 9, 8, 11, 10, 5, 4, 7, 6, 13, 12, 15, 14, 21, 20, 23, 22, 17, 16, 19, 18, 24, 25, 28, 29, 26, 27, 31, 30, 41, 42, 43, 47, 48, 49, 44, 45, 46, 32, 33, 34, 38, 39, 40, 35, 36, 37, 50, 51, 55, 56, 57, 52, 53, 54, 66, 67, 71, 72, 73, 68, 69, 70, 58, 59, 63, 64, 65, 60, 61, 62, 75, 74, 76, 77, 79, 78, 81, 80, 83, 82, 85, 84, 91, 90, 93, 92, 87, 86, 89, 88, 95, 94, 97, 96, 103, 102, 105, 104, 99, 98, 101, 100, 106, 107, 110, 111, 108, 109, 113, 112, 123, 124, 125, 129, 130, 131, 126, 127, 128, 114, 115, 116, 120, 121, 122, 117, 118, 119, 132, 133, 137, 138, 139, 134, 135, 136, 148, 149, 153, 154, 155, 150, 151, 152, 140, 141, 145, 146, 147, 142, 143, 144, 157, 156, 158, 159, 161, 160, 163, 162]
def p3 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows3.getD j.val 0)
def qrows3 : List Nat := [1, 0, 3, 2, 9, 8, 11, 10, 5, 4, 7, 6, 13, 12, 15, 14, 21, 20, 23, 22, 17, 16, 19, 18, 24, 25, 28, 29, 26, 27, 31, 30, 41, 42, 43, 47, 48, 49, 44, 45, 46, 32, 33, 34, 38, 39, 40, 35, 36, 37, 50, 51, 55, 56, 57, 52, 53, 54, 66, 67, 71, 72, 73, 68, 69, 70, 58, 59, 63, 64, 65, 60, 61, 62, 75, 74, 76, 77, 79, 78, 81, 80, 83, 82, 85, 84, 91, 90, 93, 92, 87, 86, 89, 88, 95, 94, 97, 96, 103, 102, 105, 104, 99, 98, 101, 100, 106, 107, 110, 111, 108, 109, 113, 112, 123, 124, 125, 129, 130, 131, 126, 127, 128, 114, 115, 116, 120, 121, 122, 117, 118, 119, 132, 133, 137, 138, 139, 134, 135, 136, 148, 149, 153, 154, 155, 150, 151, 152, 140, 141, 145, 146, 147, 142, 143, 144, 157, 156, 158, 159, 161, 160, 163, 162]
def q3 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows3.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_3 : ∀ j, p3 (q3 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_3 : shuffle p3 goal = goal := by decide +kernel
def prows4 : List Nat := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 50, 51, 58, 59, 66, 67, 74, 75, 52, 53, 54, 60, 61, 62, 68, 69, 70, 55, 56, 57, 63, 64, 65, 71, 72, 73, 24, 25, 32, 33, 34, 41, 42, 43, 26, 27, 35, 36, 37, 44, 45, 46, 28, 29, 38, 39, 40, 47, 48, 49, 30, 31, 77, 76, 80, 81, 78, 79, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 132, 133, 140, 141, 148, 149, 156, 157, 134, 135, 136, 142, 143, 144, 150, 151, 152, 137, 138, 139, 145, 146, 147, 153, 154, 155, 106, 107, 114, 115, 116, 123, 124, 125, 108, 109, 117, 118, 119, 126, 127, 128, 110, 111, 120, 121, 122, 129, 130, 131, 112, 113, 159, 158, 162, 163, 160, 161]
def p4 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows4.getD j.val 0)
def qrows4 : List Nat := [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 50, 51, 58, 59, 66, 67, 74, 75, 52, 53, 54, 60, 61, 62, 68, 69, 70, 55, 56, 57, 63, 64, 65, 71, 72, 73, 24, 25, 32, 33, 34, 41, 42, 43, 26, 27, 35, 36, 37, 44, 45, 46, 28, 29, 38, 39, 40, 47, 48, 49, 30, 31, 77, 76, 80, 81, 78, 79, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 132, 133, 140, 141, 148, 149, 156, 157, 134, 135, 136, 142, 143, 144, 150, 151, 152, 137, 138, 139, 145, 146, 147, 153, 154, 155, 106, 107, 114, 115, 116, 123, 124, 125, 108, 109, 117, 118, 119, 126, 127, 128, 110, 111, 120, 121, 122, 129, 130, 131, 112, 113, 159, 158, 162, 163, 160, 161]
def q4 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows4.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_4 : ∀ j, p4 (q4 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_4 : shuffle p4 goal = goal := by decide +kernel
def prows5 : List Nat := [12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 50, 51, 58, 59, 66, 67, 74, 75, 55, 56, 57, 63, 64, 65, 71, 72, 73, 52, 53, 54, 60, 61, 62, 68, 69, 70, 24, 25, 32, 33, 34, 41, 42, 43, 28, 29, 38, 39, 40, 47, 48, 49, 26, 27, 35, 36, 37, 44, 45, 46, 31, 30, 77, 76, 80, 81, 79, 78, 94, 95, 96, 97, 102, 103, 104, 105, 98, 99, 100, 101, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 132, 133, 140, 141, 148, 149, 156, 157, 137, 138, 139, 145, 146, 147, 153, 154, 155, 134, 135, 136, 142, 143, 144, 150, 151, 152, 106, 107, 114, 115, 116, 123, 124, 125, 110, 111, 120, 121, 122, 129, 130, 131, 108, 109, 117, 118, 119, 126, 127, 128, 113, 112, 159, 158, 162, 163, 161, 160]
def p5 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows5.getD j.val 0)
def qrows5 : List Nat := [13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 50, 51, 66, 67, 58, 59, 75, 74, 52, 53, 54, 68, 69, 70, 60, 61, 62, 55, 56, 57, 71, 72, 73, 63, 64, 65, 24, 25, 41, 42, 43, 32, 33, 34, 26, 27, 44, 45, 46, 35, 36, 37, 28, 29, 47, 48, 49, 38, 39, 40, 30, 31, 77, 76, 81, 80, 78, 79, 95, 94, 97, 96, 99, 98, 101, 100, 103, 102, 105, 104, 82, 83, 84, 85, 90, 91, 92, 93, 86, 87, 88, 89, 132, 133, 148, 149, 140, 141, 157, 156, 134, 135, 136, 150, 151, 152, 142, 143, 144, 137, 138, 139, 153, 154, 155, 145, 146, 147, 106, 107, 123, 124, 125, 114, 115, 116, 108, 109, 126, 127, 128, 117, 118, 119, 110, 111, 129, 130, 131, 120, 121, 122, 112, 113, 159, 158, 163, 162, 160, 161]
def q5 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows5.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_5 : ∀ j, p5 (q5 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_5 : shuffle p5 goal = goal := by decide +kernel
def prows6 : List Nat := [13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 50, 51, 66, 67, 58, 59, 75, 74, 52, 53, 54, 68, 69, 70, 60, 61, 62, 55, 56, 57, 71, 72, 73, 63, 64, 65, 24, 25, 41, 42, 43, 32, 33, 34, 26, 27, 44, 45, 46, 35, 36, 37, 28, 29, 47, 48, 49, 38, 39, 40, 30, 31, 77, 76, 81, 80, 78, 79, 95, 94, 97, 96, 99, 98, 101, 100, 103, 102, 105, 104, 82, 83, 84, 85, 90, 91, 92, 93, 86, 87, 88, 89, 132, 133, 148, 149, 140, 141, 157, 156, 134, 135, 136, 150, 151, 152, 142, 143, 144, 137, 138, 139, 153, 154, 155, 145, 146, 147, 106, 107, 123, 124, 125, 114, 115, 116, 108, 109, 126, 127, 128, 117, 118, 119, 110, 111, 129, 130, 131, 120, 121, 122, 112, 113, 159, 158, 163, 162, 160, 161]
def p6 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows6.getD j.val 0)
def qrows6 : List Nat := [12, 13, 14, 15, 20, 21, 22, 23, 16, 17, 18, 19, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 50, 51, 58, 59, 66, 67, 74, 75, 55, 56, 57, 63, 64, 65, 71, 72, 73, 52, 53, 54, 60, 61, 62, 68, 69, 70, 24, 25, 32, 33, 34, 41, 42, 43, 28, 29, 38, 39, 40, 47, 48, 49, 26, 27, 35, 36, 37, 44, 45, 46, 31, 30, 77, 76, 80, 81, 79, 78, 94, 95, 96, 97, 102, 103, 104, 105, 98, 99, 100, 101, 83, 82, 85, 84, 87, 86, 89, 88, 91, 90, 93, 92, 132, 133, 140, 141, 148, 149, 156, 157, 137, 138, 139, 145, 146, 147, 153, 154, 155, 134, 135, 136, 142, 143, 144, 150, 151, 152, 106, 107, 114, 115, 116, 123, 124, 125, 110, 111, 120, 121, 122, 129, 130, 131, 108, 109, 117, 118, 119, 126, 127, 128, 113, 112, 159, 158, 162, 163, 161, 160]
def q6 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows6.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_6 : ∀ j, p6 (q6 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_6 : shuffle p6 goal = goal := by decide +kernel
def prows7 : List Nat := [13, 12, 15, 14, 21, 20, 23, 22, 17, 16, 19, 18, 1, 0, 3, 2, 9, 8, 11, 10, 5, 4, 7, 6, 50, 51, 66, 67, 58, 59, 75, 74, 55, 56, 57, 71, 72, 73, 63, 64, 65, 52, 53, 54, 68, 69, 70, 60, 61, 62, 24, 25, 41, 42, 43, 32, 33, 34, 28, 29, 47, 48, 49, 38, 39, 40, 26, 27, 44, 45, 46, 35, 36, 37, 31, 30, 77, 76, 81, 80, 79, 78, 95, 94, 97, 96, 103, 102, 105, 104, 99, 98, 101, 100, 83, 82, 85, 84, 91, 90, 93, 92, 87, 86, 89, 88, 132, 133, 148, 149, 140, 141, 157, 156, 137, 138, 139, 153, 154, 155, 145, 146, 147, 134, 135, 136, 150, 151, 152, 142, 143, 144, 106, 107, 123, 124, 125, 114, 115, 116, 110, 111, 129, 130, 131, 120, 121, 122, 108, 109, 126, 127, 128, 117, 118, 119, 113, 112, 159, 158, 163, 162, 161, 160]
def p7 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (prows7.getD j.val 0)
def qrows7 : List Nat := [13, 12, 15, 14, 21, 20, 23, 22, 17, 16, 19, 18, 1, 0, 3, 2, 9, 8, 11, 10, 5, 4, 7, 6, 50, 51, 66, 67, 58, 59, 75, 74, 55, 56, 57, 71, 72, 73, 63, 64, 65, 52, 53, 54, 68, 69, 70, 60, 61, 62, 24, 25, 41, 42, 43, 32, 33, 34, 28, 29, 47, 48, 49, 38, 39, 40, 26, 27, 44, 45, 46, 35, 36, 37, 31, 30, 77, 76, 81, 80, 79, 78, 95, 94, 97, 96, 103, 102, 105, 104, 99, 98, 101, 100, 83, 82, 85, 84, 91, 90, 93, 92, 87, 86, 89, 88, 132, 133, 148, 149, 140, 141, 157, 156, 137, 138, 139, 153, 154, 155, 145, 146, 147, 134, 135, 136, 150, 151, 152, 142, 143, 144, 106, 107, 123, 124, 125, 114, 115, 116, 110, 111, 129, 130, 131, 120, 121, 122, 108, 109, 126, 127, 128, 117, 118, 119, 113, 112, 159, 158, 163, 162, 161, 160]
def q7 (j : Fin 164) : Fin 164 := Fin.ofNat 164 (qrows7.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_7 : ∀ j, p7 (q7 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_7 : shuffle p7 goal = goal := by decide +kernel
def bank0 : List W := [0x9191004905511033000024e4c01243f0000cc, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank1 : List W := [0xb500005b4015543c00000000001ff00fff0f0, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank2 : List W := [0x1111111209014331110004c4c4c48240f0cc000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank3 : List W := [0x141414140a0103c1554007070700000000f0fff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank4 : List W := [0x8181818241047032220020e0e0e090433c0c000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank5 : List W := [0x9100919200056223030024c024e48003f000c0c, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank6 : List W := [0x91919192490573333300000000249243fcccccc, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank7 : List W := [0x9191919249057333330024e4e4c000000cccccc, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank8 : List W := [0xa0a0a0a050043c02aa803838380000000f00fff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank9 : List W := [0xb50000b680002aabc0000000003fe0000ffff00, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank10 : List W := [0xb5b5b5b6db457fffffc00000000000000ffffff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank11 : List W := [0x10001414080e130140154400070700038cc0000ff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank12 : List W := [0x100404040c061200c0444403030303018c0030333, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank13 : List W := [0x101400141c04130281414407000707000cc000f0f, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank14 : List W := [0x101414141c0e1303c1554000000007038cc0f0fff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank15 : List W := [0x101414141c0e1303c15544070707070380c0f0000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank16 : List W := [0x140000000904928000003700000007e3f0f000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank17 : List W := [0x141515151f8fd3c3fd554000000007e3f0f0ff000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank18 : List W := [0x2000a0a040702c14002a88003838001c0f00000ff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank19 : List W := [0x202020206030280c008888181818180c0c0300333, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank20 : List W := [0x20a000a0e0202c2802828838003838000f0000f0f, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank21 : List W := [0x20a0a0a0e0702c3c02aa80000000381c0f0f00fff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank22 : List W := [0x20a0a0a0e0702c3c02aa88383838381c030f00000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank23 : List W := [0x240000004120a88000003b00000038fc733000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank24 : List W := [0x24a1a1a1e3f1ecfc3eaa8000000038fc733f0f000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank25 : List W := [0x340000004924ba800000000000003ffffff000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank26 : List W := [0x340000004924ba8000001f000000001ffff000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank27 : List W := [0x340000004924ba8000002f0000003fe00ff000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank28 : List W := [0x340000004924ba8000003f0000001b6dbc0000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank29 : List W := [0x3400b5b5497fffd5543fc0000000001ffff0000ff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank30 : List W := [0x342424246db6fa8cccccc00000001b6dbc0333333, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank31 : List W := [0x34b500b5ffa4bfeaabc3c00000003fe00ff000f0f, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank32 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x3c0000ff4924bfc00003cf00003fc0000ff00000f, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank33 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x41005f00000b4001541410c007c00003f000ff000, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank34 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x41006e0000124004440c10c01b00000db00333030, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank35 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x4100eb0000514014142810c038c0001c700f0f000, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank36 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x4100ff00005b4015543c00c03fc00000000fff0f0, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank37 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x4100ff00005b4015543c10003fc0001ff000000f0, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank38 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x49004a4a0000000000001f003fffc000000000000, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank39 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x4900ffff005b4555543fc0003fffc0000000000ff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank40 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x5d005f5f090fd3c15415570007c7c003f0f000000, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank41 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x6d00ebeb4171ecd4142a9b0038f8c01c733000000, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank42 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d006e6e4936fa84440cdf001b1b000dbc0000033, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank43 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x7db5ffffffffffffffffdf003ffffffffffffffff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank44 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x825f000016800002a94020c7c00007e00000ff000, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank45 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x826e00002480000888c020db00001b60000333300, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank46 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x82eb0000a28000282a8020f8c00038e0000f0f000, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank47 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x82ff0000b680002aabc000ffc0000000000ffff00, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank48 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x82ff0000b680002aabc0203fc0003fe0000000f00, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank49 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x8a4a004a0000000000002f3fc03fc000000000000, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank50 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x8aff00ffb680056aabc3c03fc03fc000000000f0f, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank51 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x9e5f005f1f8493c2a9416707c007c7e000f000000, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank52 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xaeeb00ebe3a0ace82a82ab38c038f8e0033000000, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank53 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbe6e006e6da4ba8888c0ef1b001b1b600c0000303, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank54 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xbeffb5ffffffffffffffef3fc03ffffffffffffff, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank55 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcb4a4a4a00000000000000ffffffc000000000000, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank56 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcb4a4a4a00000000000037c7c7c7c000000000000, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank57 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcb4a4a4a0000000000003bf8f8f8c000000000000, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank58 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcb4a4a4a0000000000003fdb1b1b0000000000000, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank59 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcb5f5f5f168b4143fd5540c7c7c7c0000000ff000, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank60 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcb6e6e6e2492400cccccc0db1b1b0000000333333, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank61 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbebebeba2d1447c3eaa80f8f8f8c000000f0f000, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank62 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xcf4b4b4b0381c0c03c0033c0c0c0c0e070300f000, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank63 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf4e4e4e0d86d280cc4477c303030361b00033000, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank64 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xdfffffffbfdfd7fffffff7ffffffc7e3f0fffffff, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank65 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xef6a6a6a61b0e88c0c88bbd81818186c300303000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank66 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xeffffffff7fbedfffffffbfffffff8fc733ffffff, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank67 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff5fffff5fffffd7fd7fffc7ffffc7fffff0ff0ff, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333]
def bank68 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xff6effff6dffffdddcffffdb3fffdb7ffff3333ff]
def bank69 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xff7f7f7f7fbffbcffdddffdfdfdfdfeffcf3ff333]
def bank70 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffebffffebfffffd7ebffff8fffff8ffffff0f0ff]
def bank71 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffefefefeff7fefcfeeefffbfbfbfbfdff3f3f333]
def bank72 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffff5fffffafffebffd7ffffc7ffffe3fff0fff0f]
def bank73 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffff6effffb6ffeeefcfffffdb3fffedbff333f3f]
def bank74 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffebfffff5fffebfebfffff8fffffc7fff0ff0f]
def bank75 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffc0fffffffffffffffffff]
def bank76 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffdfffffffc01ffffffffff]
def bank77 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffefffffffffe00ffffffff]
def bank78 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xfffffffffffffffffffff7c7c7c7fffffffffffff]
def bank79 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xfffffffffffffffffffffbf8f8f8fffffffffffff]
def bank80 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffff3ffffffffffff000fff]
def bank81 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffffdb1b1b3ffffffffffff]
def bank82 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffffffffffdb6dbc0ffffff]
def bank83 : List W := [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xfffffffffffffffffffffffffffffffff3ffff000]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b0 : blocked 9 bank0.toFinset := literal_block 9 bank0 [0x9191004905511033000024e4c01243f0000cc, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b1 : blocked 9 bank1.toFinset := literal_block 9 bank1 [0xb500005b4015543c00000000001ff00fff0f0, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b6 : blocked 9 bank6.toFinset := literal_block 9 bank6 [0x91919192490573333300000000249243fcccccc, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b10 : blocked 9 bank10.toFinset := literal_block 9 bank10 [0xb5b5b5b6db457fffffc00000000000000ffffff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b11 : blocked 9 bank11.toFinset := literal_block 9 bank11 [0x10001414080e130140154400070700038cc0000ff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b12 : blocked 9 bank12.toFinset := literal_block 9 bank12 [0x100404040c061200c0444403030303018c0030333, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b14 : blocked 9 bank14.toFinset := literal_block 9 bank14 [0x101414141c0e1303c1554000000007038cc0f0fff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b15 : blocked 9 bank15.toFinset := literal_block 9 bank15 [0x101414141c0e1303c15544070707070380c0f0000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b16 : blocked 9 bank16.toFinset := literal_block 9 bank16 [0x140000000904928000003700000007e3f0f000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b17 : blocked 9 bank17.toFinset := literal_block 9 bank17 [0x141515151f8fd3c3fd554000000007e3f0f0ff000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b25 : blocked 9 bank25.toFinset := literal_block 9 bank25 [0x340000004924ba800000000000003ffffff000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b26 : blocked 9 bank26.toFinset := literal_block 9 bank26 [0x340000004924ba8000001f000000001ffff000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b28 : blocked 9 bank28.toFinset := literal_block 9 bank28 [0x340000004924ba8000003f0000001b6dbc0000000, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b29 : blocked 9 bank29.toFinset := literal_block 9 bank29 [0x3400b5b5497fffd5543fc0000000001ffff0000ff, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b30 : blocked 9 bank30.toFinset := literal_block 9 bank30 [0x342424246db6fa8cccccc00000001b6dbc0333333, 0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b32 : blocked 9 bank32.toFinset := literal_block 9 bank32 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x3c0000ff4924bfc00003cf00003fc0000ff00000f, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b40 : blocked 9 bank40.toFinset := literal_block 9 bank40 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x5d005f5f090fd3c15415570007c7c003f0f000000, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b42 : blocked 9 bank42.toFinset := literal_block 9 bank42 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d006e6e4936fa84440cdf001b1b000dbc0000033, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b43 : blocked 9 bank43.toFinset := literal_block 9 bank43 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0x7db5ffffffffffffffffdf003ffffffffffffffff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b67 : blocked 9 bank67.toFinset := literal_block 9 bank67 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff5fffff5fffffd7fd7fffc7ffffc7fffff0ff0ff, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b68 : blocked 9 bank68.toFinset := literal_block 9 bank68 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xff6effff6dffffdddcffffdb3fffdb7ffff3333ff] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b75 : blocked 9 bank75.toFinset := literal_block 9 bank75 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffc0fffffffffffffffffff] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b76 : blocked 9 bank76.toFinset := literal_block 9 bank76 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffdfffffffc01ffffffffff] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b80 : blocked 9 bank80.toFinset := literal_block 9 bank80 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffff3ffffffffffff000fff] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b81 : blocked 9 bank81.toFinset := literal_block 9 bank81 [0x34b5b5b5ffffffffffffc00000003ffffffffffff, 0x7d00ffff497fffd5543fdf003fffc01ffff0000ff, 0xbeff00ffffa4bfeaabc3ef3fc03fffe00ff000f0f, 0xcbffffffb6db457fffffc0ffffffc000000ffffff, 0xdf5f5f5f1f8fd3c3fd5577c7c7c7c7e3f0f0ff000, 0xefebebebe3f1ecfc3eaabbf8f8f8f8fc733f0f000, 0xff6e6e6e6db6fa8cccccffdb1b1b1b6dbc0333333, 0xffffffffffffffffffffffdb1b1b3ffffffffffff] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_2 : bank2.toFinset.image (shuffle p4) = bank0.toFinset := by decide +kernel
theorem b2 : blocked 9 bank2.toFinset := move_block inv_4 fixed_4 transfer_2 b0
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_3 : bank3.toFinset.image (shuffle p4) = bank1.toFinset := by decide +kernel
theorem b3 : blocked 9 bank3.toFinset := move_block inv_4 fixed_4 transfer_3 b1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_4 : bank4.toFinset.image (shuffle p5) = bank0.toFinset := by decide +kernel
theorem b4 : blocked 9 bank4.toFinset := move_block inv_5 fixed_5 transfer_4 b0
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_5 : bank5.toFinset.image (shuffle p1) = bank0.toFinset := by decide +kernel
theorem b5 : blocked 9 bank5.toFinset := move_block inv_1 fixed_1 transfer_5 b0
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_7 : bank7.toFinset.image (shuffle p4) = bank6.toFinset := by decide +kernel
theorem b7 : blocked 9 bank7.toFinset := move_block inv_4 fixed_4 transfer_7 b6
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_8 : bank8.toFinset.image (shuffle p5) = bank1.toFinset := by decide +kernel
theorem b8 : blocked 9 bank8.toFinset := move_block inv_5 fixed_5 transfer_8 b1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_9 : bank9.toFinset.image (shuffle p1) = bank1.toFinset := by decide +kernel
theorem b9 : blocked 9 bank9.toFinset := move_block inv_1 fixed_1 transfer_9 b1
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_13 : bank13.toFinset.image (shuffle p1) = bank11.toFinset := by decide +kernel
theorem b13 : blocked 9 bank13.toFinset := move_block inv_1 fixed_1 transfer_13 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_18 : bank18.toFinset.image (shuffle p2) = bank11.toFinset := by decide +kernel
theorem b18 : blocked 9 bank18.toFinset := move_block inv_2 fixed_2 transfer_18 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_19 : bank19.toFinset.image (shuffle p2) = bank12.toFinset := by decide +kernel
theorem b19 : blocked 9 bank19.toFinset := move_block inv_2 fixed_2 transfer_19 b12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_20 : bank20.toFinset.image (shuffle p3) = bank11.toFinset := by decide +kernel
theorem b20 : blocked 9 bank20.toFinset := move_block inv_3 fixed_3 transfer_20 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_21 : bank21.toFinset.image (shuffle p2) = bank14.toFinset := by decide +kernel
theorem b21 : blocked 9 bank21.toFinset := move_block inv_2 fixed_2 transfer_21 b14
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_22 : bank22.toFinset.image (shuffle p2) = bank15.toFinset := by decide +kernel
theorem b22 : blocked 9 bank22.toFinset := move_block inv_2 fixed_2 transfer_22 b15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_23 : bank23.toFinset.image (shuffle p2) = bank16.toFinset := by decide +kernel
theorem b23 : blocked 9 bank23.toFinset := move_block inv_2 fixed_2 transfer_23 b16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_24 : bank24.toFinset.image (shuffle p2) = bank17.toFinset := by decide +kernel
theorem b24 : blocked 9 bank24.toFinset := move_block inv_2 fixed_2 transfer_24 b17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_27 : bank27.toFinset.image (shuffle p1) = bank26.toFinset := by decide +kernel
theorem b27 : blocked 9 bank27.toFinset := move_block inv_1 fixed_1 transfer_27 b26
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_31 : bank31.toFinset.image (shuffle p1) = bank29.toFinset := by decide +kernel
theorem b31 : blocked 9 bank31.toFinset := move_block inv_1 fixed_1 transfer_31 b29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_33 : bank33.toFinset.image (shuffle p4) = bank11.toFinset := by decide +kernel
theorem b33 : blocked 9 bank33.toFinset := move_block inv_4 fixed_4 transfer_33 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_34 : bank34.toFinset.image (shuffle p4) = bank12.toFinset := by decide +kernel
theorem b34 : blocked 9 bank34.toFinset := move_block inv_4 fixed_4 transfer_34 b12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_35 : bank35.toFinset.image (shuffle p5) = bank11.toFinset := by decide +kernel
theorem b35 : blocked 9 bank35.toFinset := move_block inv_5 fixed_5 transfer_35 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_36 : bank36.toFinset.image (shuffle p4) = bank14.toFinset := by decide +kernel
theorem b36 : blocked 9 bank36.toFinset := move_block inv_4 fixed_4 transfer_36 b14
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_37 : bank37.toFinset.image (shuffle p4) = bank15.toFinset := by decide +kernel
theorem b37 : blocked 9 bank37.toFinset := move_block inv_4 fixed_4 transfer_37 b15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_38 : bank38.toFinset.image (shuffle p4) = bank16.toFinset := by decide +kernel
theorem b38 : blocked 9 bank38.toFinset := move_block inv_4 fixed_4 transfer_38 b16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_39 : bank39.toFinset.image (shuffle p4) = bank17.toFinset := by decide +kernel
theorem b39 : blocked 9 bank39.toFinset := move_block inv_4 fixed_4 transfer_39 b17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_41 : bank41.toFinset.image (shuffle p2) = bank40.toFinset := by decide +kernel
theorem b41 : blocked 9 bank41.toFinset := move_block inv_2 fixed_2 transfer_41 b40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_44 : bank44.toFinset.image (shuffle p6) = bank11.toFinset := by decide +kernel
theorem b44 : blocked 9 bank44.toFinset := move_block inv_6 fixed_6 transfer_44 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_45 : bank45.toFinset.image (shuffle p6) = bank12.toFinset := by decide +kernel
theorem b45 : blocked 9 bank45.toFinset := move_block inv_6 fixed_6 transfer_45 b12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_46 : bank46.toFinset.image (shuffle p7) = bank11.toFinset := by decide +kernel
theorem b46 : blocked 9 bank46.toFinset := move_block inv_7 fixed_7 transfer_46 b11
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_47 : bank47.toFinset.image (shuffle p6) = bank14.toFinset := by decide +kernel
theorem b47 : blocked 9 bank47.toFinset := move_block inv_6 fixed_6 transfer_47 b14
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_48 : bank48.toFinset.image (shuffle p6) = bank15.toFinset := by decide +kernel
theorem b48 : blocked 9 bank48.toFinset := move_block inv_6 fixed_6 transfer_48 b15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_49 : bank49.toFinset.image (shuffle p6) = bank16.toFinset := by decide +kernel
theorem b49 : blocked 9 bank49.toFinset := move_block inv_6 fixed_6 transfer_49 b16
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_50 : bank50.toFinset.image (shuffle p6) = bank17.toFinset := by decide +kernel
theorem b50 : blocked 9 bank50.toFinset := move_block inv_6 fixed_6 transfer_50 b17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_51 : bank51.toFinset.image (shuffle p1) = bank40.toFinset := by decide +kernel
theorem b51 : blocked 9 bank51.toFinset := move_block inv_1 fixed_1 transfer_51 b40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_52 : bank52.toFinset.image (shuffle p3) = bank40.toFinset := by decide +kernel
theorem b52 : blocked 9 bank52.toFinset := move_block inv_3 fixed_3 transfer_52 b40
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_53 : bank53.toFinset.image (shuffle p1) = bank42.toFinset := by decide +kernel
theorem b53 : blocked 9 bank53.toFinset := move_block inv_1 fixed_1 transfer_53 b42
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_54 : bank54.toFinset.image (shuffle p1) = bank43.toFinset := by decide +kernel
theorem b54 : blocked 9 bank54.toFinset := move_block inv_1 fixed_1 transfer_54 b43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_55 : bank55.toFinset.image (shuffle p4) = bank25.toFinset := by decide +kernel
theorem b55 : blocked 9 bank55.toFinset := move_block inv_4 fixed_4 transfer_55 b25
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_56 : bank56.toFinset.image (shuffle p4) = bank26.toFinset := by decide +kernel
theorem b56 : blocked 9 bank56.toFinset := move_block inv_4 fixed_4 transfer_56 b26
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_57 : bank57.toFinset.image (shuffle p5) = bank26.toFinset := by decide +kernel
theorem b57 : blocked 9 bank57.toFinset := move_block inv_5 fixed_5 transfer_57 b26
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_58 : bank58.toFinset.image (shuffle p4) = bank28.toFinset := by decide +kernel
theorem b58 : blocked 9 bank58.toFinset := move_block inv_4 fixed_4 transfer_58 b28
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_59 : bank59.toFinset.image (shuffle p4) = bank29.toFinset := by decide +kernel
theorem b59 : blocked 9 bank59.toFinset := move_block inv_4 fixed_4 transfer_59 b29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_60 : bank60.toFinset.image (shuffle p4) = bank30.toFinset := by decide +kernel
theorem b60 : blocked 9 bank60.toFinset := move_block inv_4 fixed_4 transfer_60 b30
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_61 : bank61.toFinset.image (shuffle p5) = bank29.toFinset := by decide +kernel
theorem b61 : blocked 9 bank61.toFinset := move_block inv_5 fixed_5 transfer_61 b29
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_62 : bank62.toFinset.image (shuffle p4) = bank32.toFinset := by decide +kernel
theorem b62 : blocked 9 bank62.toFinset := move_block inv_4 fixed_4 transfer_62 b32
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_63 : bank63.toFinset.image (shuffle p4) = bank42.toFinset := by decide +kernel
theorem b63 : blocked 9 bank63.toFinset := move_block inv_4 fixed_4 transfer_63 b42
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_64 : bank64.toFinset.image (shuffle p4) = bank43.toFinset := by decide +kernel
theorem b64 : blocked 9 bank64.toFinset := move_block inv_4 fixed_4 transfer_64 b43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_65 : bank65.toFinset.image (shuffle p5) = bank42.toFinset := by decide +kernel
theorem b65 : blocked 9 bank65.toFinset := move_block inv_5 fixed_5 transfer_65 b42
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_66 : bank66.toFinset.image (shuffle p5) = bank43.toFinset := by decide +kernel
theorem b66 : blocked 9 bank66.toFinset := move_block inv_5 fixed_5 transfer_66 b43
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_69 : bank69.toFinset.image (shuffle p4) = bank68.toFinset := by decide +kernel
theorem b69 : blocked 9 bank69.toFinset := move_block inv_4 fixed_4 transfer_69 b68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_70 : bank70.toFinset.image (shuffle p2) = bank67.toFinset := by decide +kernel
theorem b70 : blocked 9 bank70.toFinset := move_block inv_2 fixed_2 transfer_70 b67
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_71 : bank71.toFinset.image (shuffle p5) = bank68.toFinset := by decide +kernel
theorem b71 : blocked 9 bank71.toFinset := move_block inv_5 fixed_5 transfer_71 b68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_72 : bank72.toFinset.image (shuffle p1) = bank67.toFinset := by decide +kernel
theorem b72 : blocked 9 bank72.toFinset := move_block inv_1 fixed_1 transfer_72 b67
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_73 : bank73.toFinset.image (shuffle p1) = bank68.toFinset := by decide +kernel
theorem b73 : blocked 9 bank73.toFinset := move_block inv_1 fixed_1 transfer_73 b68
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_74 : bank74.toFinset.image (shuffle p3) = bank67.toFinset := by decide +kernel
theorem b74 : blocked 9 bank74.toFinset := move_block inv_3 fixed_3 transfer_74 b67
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_77 : bank77.toFinset.image (shuffle p1) = bank76.toFinset := by decide +kernel
theorem b77 : blocked 9 bank77.toFinset := move_block inv_1 fixed_1 transfer_77 b76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_78 : bank78.toFinset.image (shuffle p4) = bank76.toFinset := by decide +kernel
theorem b78 : blocked 9 bank78.toFinset := move_block inv_4 fixed_4 transfer_78 b76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_79 : bank79.toFinset.image (shuffle p5) = bank76.toFinset := by decide +kernel
theorem b79 : blocked 9 bank79.toFinset := move_block inv_5 fixed_5 transfer_79 b76
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_82 : bank82.toFinset.image (shuffle p4) = bank81.toFinset := by decide +kernel
theorem b82 : blocked 9 bank82.toFinset := move_block inv_4 fixed_4 transfer_82 b81
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_83 : bank83.toFinset.image (shuffle p4) = bank80.toFinset := by decide +kernel
theorem b83 : blocked 9 bank83.toFinset := move_block inv_4 fixed_4 transfer_83 b80
def atlas : List (List W) := [bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7, bank8, bank9, bank10, bank11, bank12, bank13, bank14, bank15, bank16, bank17, bank18, bank19, bank20, bank21, bank22, bank23, bank24, bank25, bank26, bank27, bank28, bank29, bank30, bank31, bank32, bank33, bank34, bank35, bank36, bank37, bank38, bank39, bank40, bank41, bank42, bank43, bank44, bank45, bank46, bank47, bank48, bank49, bank50, bank51, bank52, bank53, bank54, bank55, bank56, bank57, bank58, bank59, bank60, bank61, bank62, bank63, bank64, bank65, bank66, bank67, bank68, bank69, bank70, bank71, bank72, bank73, bank74, bank75, bank76, bank77, bank78, bank79, bank80, bank81, bank82, bank83]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cover : (allKids 9 (inputs.map BitVec.toNat)).all (fun c => atlas.contains (unpack c)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem atlas_block (c : List W) (hc : c ∈ atlas) : blocked 9 c.toFinset := by
  simp only [atlas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41
  · exact b42
  · exact b43
  · exact b44
  · exact b45
  · exact b46
  · exact b47
  · exact b48
  · exact b49
  · exact b50
  · exact b51
  · exact b52
  · exact b53
  · exact b54
  · exact b55
  · exact b56
  · exact b57
  · exact b58
  · exact b59
  · exact b60
  · exact b61
  · exact b62
  · exact b63
  · exact b64
  · exact b65
  · exact b66
  · exact b67
  · exact b68
  · exact b69
  · exact b70
  · exact b71
  · exact b72
  · exact b73
  · exact b74
  · exact b75
  · exact b76
  · exact b77
  · exact b78
  · exact b79
  · exact b80
  · exact b81
  · exact b82
  · exact b83
theorem orbit_refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : ∀ c, c ∈ allKids m (inputs.map BitVec.toNat) → blocked m (unpack c).toFinset) :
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
  · have hh := hk _ (List.mem_flatMap.mpr ⟨_,hroot,hmem⟩)
    rw [unpack_eq] at hh
    have eq : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ (isortW_perm cW)
    rw [eq] at hh
    exact hh _ hg hcl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem rootZero : (rootsN 10 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide +kernel
theorem allBlocked (c : List Nat) (hc : c ∈ allKids 9 (inputs.map BitVec.toNat)) : blocked 9 (unpack c).toFinset := by
  apply atlas_block
  simpa using List.all_eq_true.mp cover _ hc
theorem no_short (t : W) (ht : t = goal ∨ t = ~~~goal) (run : build basicOps t 10 inputs.toFinset) : False := orbit_refute 9 inputs (by decide +kernel) rootZero allBlocked t ht run
end PEqualNP.Outside.V_meta_103323__k12.Signs


namespace PEqualNP.Outside.V_meta_103323__k12.Positive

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

abbrev W := BitVec 144

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 72 := ((x >>> 72) &&& ~~~x).setWidth 72

def cuts (ws : List W) : BitVec 72 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 72) ++ (0 : BitVec 72)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W := [0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]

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

def differs (i : Fin 72) (w : W) : Prop :=
  w.getLsbD (72 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 72) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (72 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (72 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 72, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 72) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 144 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 72)[j]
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
  z == 0 || z == BitVec.allOnes 144 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 144) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 144) :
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
    · exact ⟨BitVec.allOnes 144, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 144 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 144 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 144 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 144 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 144) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 144 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def full (x : Fin 7 → Bool) := (0xfffffffffffefefeffffffeaffc0c0c0 : ℕ).testBit (tableIndex x)
def inputAt (k : Fin 144) (i : Fin 7) := bit k (rawInputs.getD i.val 0)
theorem input_rows (k : Fin 144) : rawInputs.map (bit k) = List.ofFn (inputAt k) := by
  revert k
  decide +kernel
theorem goal_rows (k : Fin 144) : bit k goal = full (inputAt k) := by
  revert k
  decide +kernel

theorem get_build (C : Circuit) (hg : Monotone2 C)
    (hr : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = full x) :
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
def M120 : ℕ := 0xffffffffffffffffffffffffffffffffffff
def M60 : ℕ := 0xffffffffffffffffff
def P60 : ℕ := 0x1000000000000000000
def gN : ℕ := 0xffffffffffffffffff000000000000000000

def nsep (x : ℕ) : ℕ := Nat.mod (Nat.land (Nat.shiftRight x 72) (Nat.sub M120 x)) P60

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

theorem negOne60 : (-1 : BitVec 72).toNat = M60 := by decide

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
def shuffle {n : ℕ} (p : Fin n → Fin n) (x : BitVec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => x.getLsbD (p i).val))).cast (by simp)
theorem shuffle_bit {n : ℕ} (p : Fin n → Fin n) (x : BitVec n) (i : Fin n) :
    (shuffle p x)[i.val] = x[(p i).val] := by
  simp [shuffle,← BitVec.getLsbD_eq_getElem]
theorem shuffle_injective {n : ℕ} (p q : Fin n → Fin n) (iq : ∀ i, p (q i) = i) :
    Function.Injective (shuffle p) := by
  intro a b h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have eq := congrArg (fun w : BitVec n => w[(q ⟨i,hi⟩).val]) h
  simpa only [shuffle_bit,iq] using eq
theorem shuffle_and {n : ℕ} (p : Fin n → Fin n) (a b : BitVec n) :
    shuffle p (a &&& b) = shuffle p a &&& shuffle p b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (shuffle p (a &&& b))[(⟨i,hi⟩ : Fin n).val] = _
  rw [shuffle_bit]
  simp only [BitVec.getElem_and]
  rw [show (shuffle p a)[i] = a[(p ⟨i,hi⟩).val] from shuffle_bit p a ⟨i,hi⟩,
      show (shuffle p b)[i] = b[(p ⟨i,hi⟩).val] from shuffle_bit p b ⟨i,hi⟩]
theorem shuffle_or {n : ℕ} (p : Fin n → Fin n) (a b : BitVec n) :
    shuffle p (a ||| b) = shuffle p a ||| shuffle p b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (shuffle p (a ||| b))[(⟨i,hi⟩ : Fin n).val] = _
  rw [shuffle_bit]
  simp only [BitVec.getElem_or]
  rw [show (shuffle p a)[i] = a[(p ⟨i,hi⟩).val] from shuffle_bit p a ⟨i,hi⟩,
      show (shuffle p b)[i] = b[(p ⟨i,hi⟩).val] from shuffle_bit p b ⟨i,hi⟩]
theorem shuffle_not {n : ℕ} (p : Fin n → Fin n) (a : BitVec n) :
    shuffle p (~~~a) = ~~~(shuffle p a) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (shuffle p (~~~a))[(⟨i,hi⟩ : Fin n).val] = _
  rw [shuffle_bit]
  simp only [BitVec.getElem_not]
  rw [show (shuffle p a)[i] = a[(p ⟨i,hi⟩).val] from shuffle_bit p a ⟨i,hi⟩]
theorem live_shuffle (p : Fin 144 → Fin 144) (inj : Function.Injective (shuffle p))
    (op : ∀ a b z : W, z ∈ basicOps a b → shuffle p z ∈ basicOps (shuffle p a) (shuffle p b))
    {k : ℕ} {s : Finset W} {g : W} (hl : live basicOps g k s) :
    live basicOps (shuffle p g) k (s.image (shuffle p)) := by
  induction k generalizing s with
  | zero =>
    change s = {g} at hl
    change s.image _ = {_}
    simp [hl]
  | succ k ih =>
    rcases hl with skip | ⟨a, ha, b, hb, ab, z, hz, fresh, rest, hs, tail⟩
    · exact .inl (ih skip)
    · refine .inr ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
          fun e => ab (inj e),_,op _ _ _ hz,?_,rest.image (shuffle p),?_,?_⟩
      · intro hh
        obtain ⟨v,hv,ve⟩ := Finset.mem_image.mp hh
        exact fresh (inj ve ▸ hv)
      · simp [hs,Finset.image_insert]
      · simpa [Finset.image_insert] using ih tail
def goalKind (g : W) := g = goal
def blocked (k : Nat) (s : Finset W) := ∀ g : W, goalKind g → live basicOps g k s → False
theorem op_shuffle (p : Fin 144 → Fin 144) (a b z : W) (hz : z ∈ basicOps a b) :
    shuffle p z ∈ basicOps (shuffle p a) (shuffle p b) := by
  simp only [basicOps,ops,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
  rcases hz with rfl|rfl <;> simp [shuffle_and,shuffle_or,shuffle_not]
theorem move_block {p q : Fin 144 → Fin 144} (iq : ∀ i, p (q i) = i)
    (fixed : shuffle p goal = goal) {k : Nat} {s r : Finset W}
    (maps : s.image (shuffle p) = r) (hr : blocked k r) : blocked k s := by
  intro g hg run
  have res := live_shuffle p (shuffle_injective p q iq) (op_shuffle p) run
  rw [maps] at res
  apply hr _ _ res
  change g = goal at hg
  subst g
  exact fixed
theorem rep_block (k : Nat) (ws : List W) (hn : ws.Nodup)
    (hd : nopt k (ws.map BitVec.toNat) = false) : blocked k ws.toFinset := by
  intro g hg hl
  have h := nopt_complete hg k ws hn hl
  rw [hd] at h
  contradiction
def unpack (c : List Nat) : List W := (isort c).map (BitVec.ofNat 144)
theorem unpack_eq (ws : List W) : unpack (ws.map BitVec.toNat) = isortW ws := by
  unfold unpack
  rw [←isortW_map,List.map_map]
  simp [Function.comp_def]
theorem literal_block (k : Nat) (ws : List W) (raw : List Nat)
    (eq : ws.map BitVec.toNat = raw) (hn : ws.Nodup) (hd : dead k raw = true) :
    blocked k ws.toFinset := by
  intro g hg hl
  have hp := isortW_perm ws
  have same : (isortW ws).toFinset = ws.toFinset := List.toFinset_eq_of_perm _ _ hp
  have run := nopt_complete hg k (isortW ws) (hp.nodup_iff.mpr hn) (same ▸ hl)
  rw [isortW_map,eq] at run
  rw [dead_eq,run] at hd
  contradiction

def prows1 : List Nat := [2, 3, 0, 1, 4, 5, 7, 6, 10, 11, 8, 9, 12, 13, 15, 14, 18, 19, 16, 17, 20, 21, 23, 22, 34, 35, 32, 33, 36, 37, 39, 38, 26, 27, 24, 25, 28, 29, 31, 30, 42, 43, 40, 41, 44, 45, 47, 46, 50, 51, 48, 49, 52, 53, 55, 54, 58, 59, 56, 57, 60, 61, 63, 62, 66, 67, 64, 65, 68, 69, 71, 70, 74, 75, 72, 73, 76, 77, 79, 78, 82, 83, 80, 81, 84, 85, 87, 86, 90, 91, 88, 89, 92, 93, 95, 94, 106, 107, 104, 105, 108, 109, 111, 110, 98, 99, 96, 97, 100, 101, 103, 102, 114, 115, 112, 113, 116, 117, 119, 118, 122, 123, 120, 121, 124, 125, 127, 126, 130, 131, 128, 129, 132, 133, 135, 134, 138, 139, 136, 137, 140, 141, 143, 142]
def p1 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (prows1.getD j.val 0)
def qrows1 : List Nat := [2, 3, 0, 1, 4, 5, 7, 6, 10, 11, 8, 9, 12, 13, 15, 14, 18, 19, 16, 17, 20, 21, 23, 22, 34, 35, 32, 33, 36, 37, 39, 38, 26, 27, 24, 25, 28, 29, 31, 30, 42, 43, 40, 41, 44, 45, 47, 46, 50, 51, 48, 49, 52, 53, 55, 54, 58, 59, 56, 57, 60, 61, 63, 62, 66, 67, 64, 65, 68, 69, 71, 70, 74, 75, 72, 73, 76, 77, 79, 78, 82, 83, 80, 81, 84, 85, 87, 86, 90, 91, 88, 89, 92, 93, 95, 94, 106, 107, 104, 105, 108, 109, 111, 110, 98, 99, 96, 97, 100, 101, 103, 102, 114, 115, 112, 113, 116, 117, 119, 118, 122, 123, 120, 121, 124, 125, 127, 126, 130, 131, 128, 129, 132, 133, 135, 134, 138, 139, 136, 137, 140, 141, 143, 142]
def q1 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (qrows1.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_1 : ∀ j, p1 (q1 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_1 : shuffle p1 goal = goal := by decide +kernel
def prows2 : List Nat := [1, 0, 3, 2, 5, 4, 6, 7, 9, 8, 11, 10, 13, 12, 14, 15, 17, 16, 19, 18, 21, 20, 22, 23, 25, 24, 27, 26, 29, 28, 30, 31, 33, 32, 35, 34, 37, 36, 38, 39, 41, 40, 43, 42, 45, 44, 46, 47, 57, 56, 59, 58, 61, 60, 62, 63, 49, 48, 51, 50, 53, 52, 54, 55, 65, 64, 67, 66, 69, 68, 70, 71, 73, 72, 75, 74, 77, 76, 78, 79, 81, 80, 83, 82, 85, 84, 86, 87, 89, 88, 91, 90, 93, 92, 94, 95, 97, 96, 99, 98, 101, 100, 102, 103, 105, 104, 107, 106, 109, 108, 110, 111, 113, 112, 115, 114, 117, 116, 118, 119, 129, 128, 131, 130, 133, 132, 134, 135, 121, 120, 123, 122, 125, 124, 126, 127, 137, 136, 139, 138, 141, 140, 142, 143]
def p2 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (prows2.getD j.val 0)
def qrows2 : List Nat := [1, 0, 3, 2, 5, 4, 6, 7, 9, 8, 11, 10, 13, 12, 14, 15, 17, 16, 19, 18, 21, 20, 22, 23, 25, 24, 27, 26, 29, 28, 30, 31, 33, 32, 35, 34, 37, 36, 38, 39, 41, 40, 43, 42, 45, 44, 46, 47, 57, 56, 59, 58, 61, 60, 62, 63, 49, 48, 51, 50, 53, 52, 54, 55, 65, 64, 67, 66, 69, 68, 70, 71, 73, 72, 75, 74, 77, 76, 78, 79, 81, 80, 83, 82, 85, 84, 86, 87, 89, 88, 91, 90, 93, 92, 94, 95, 97, 96, 99, 98, 101, 100, 102, 103, 105, 104, 107, 106, 109, 108, 110, 111, 113, 112, 115, 114, 117, 116, 118, 119, 129, 128, 131, 130, 133, 132, 134, 135, 121, 120, 123, 122, 125, 124, 126, 127, 137, 136, 139, 138, 141, 140, 142, 143]
def q2 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (qrows2.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_2 : ∀ j, p2 (q2 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_2 : shuffle p2 goal = goal := by decide +kernel
def prows3 : List Nat := [3, 2, 1, 0, 5, 4, 7, 6, 11, 10, 9, 8, 13, 12, 15, 14, 19, 18, 17, 16, 21, 20, 23, 22, 35, 34, 33, 32, 37, 36, 39, 38, 27, 26, 25, 24, 29, 28, 31, 30, 43, 42, 41, 40, 45, 44, 47, 46, 59, 58, 57, 56, 61, 60, 63, 62, 51, 50, 49, 48, 53, 52, 55, 54, 67, 66, 65, 64, 69, 68, 71, 70, 75, 74, 73, 72, 77, 76, 79, 78, 83, 82, 81, 80, 85, 84, 87, 86, 91, 90, 89, 88, 93, 92, 95, 94, 107, 106, 105, 104, 109, 108, 111, 110, 99, 98, 97, 96, 101, 100, 103, 102, 115, 114, 113, 112, 117, 116, 119, 118, 131, 130, 129, 128, 133, 132, 135, 134, 123, 122, 121, 120, 125, 124, 127, 126, 139, 138, 137, 136, 141, 140, 143, 142]
def p3 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (prows3.getD j.val 0)
def qrows3 : List Nat := [3, 2, 1, 0, 5, 4, 7, 6, 11, 10, 9, 8, 13, 12, 15, 14, 19, 18, 17, 16, 21, 20, 23, 22, 35, 34, 33, 32, 37, 36, 39, 38, 27, 26, 25, 24, 29, 28, 31, 30, 43, 42, 41, 40, 45, 44, 47, 46, 59, 58, 57, 56, 61, 60, 63, 62, 51, 50, 49, 48, 53, 52, 55, 54, 67, 66, 65, 64, 69, 68, 71, 70, 75, 74, 73, 72, 77, 76, 79, 78, 83, 82, 81, 80, 85, 84, 87, 86, 91, 90, 89, 88, 93, 92, 95, 94, 107, 106, 105, 104, 109, 108, 111, 110, 99, 98, 97, 96, 101, 100, 103, 102, 115, 114, 113, 112, 117, 116, 119, 118, 131, 130, 129, 128, 133, 132, 135, 134, 123, 122, 121, 120, 125, 124, 127, 126, 139, 138, 137, 136, 141, 140, 143, 142]
def q3 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (qrows3.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_3 : ∀ j, p3 (q3 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_3 : shuffle p3 goal = goal := by decide +kernel
def prows4 : List Nat := [8, 10, 9, 11, 14, 15, 12, 13, 0, 2, 1, 3, 6, 7, 4, 5, 40, 42, 41, 43, 46, 47, 44, 45, 48, 50, 49, 51, 54, 55, 52, 53, 56, 58, 57, 59, 62, 63, 60, 61, 16, 18, 17, 19, 22, 23, 20, 21, 24, 26, 25, 27, 30, 31, 28, 29, 32, 34, 33, 35, 38, 39, 36, 37, 64, 66, 65, 67, 70, 71, 68, 69, 80, 82, 81, 83, 86, 87, 84, 85, 72, 74, 73, 75, 78, 79, 76, 77, 112, 114, 113, 115, 118, 119, 116, 117, 120, 122, 121, 123, 126, 127, 124, 125, 128, 130, 129, 131, 134, 135, 132, 133, 88, 90, 89, 91, 94, 95, 92, 93, 96, 98, 97, 99, 102, 103, 100, 101, 104, 106, 105, 107, 110, 111, 108, 109, 136, 138, 137, 139, 142, 143, 140, 141]
def p4 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (prows4.getD j.val 0)
def qrows4 : List Nat := [8, 10, 9, 11, 14, 15, 12, 13, 0, 2, 1, 3, 6, 7, 4, 5, 40, 42, 41, 43, 46, 47, 44, 45, 48, 50, 49, 51, 54, 55, 52, 53, 56, 58, 57, 59, 62, 63, 60, 61, 16, 18, 17, 19, 22, 23, 20, 21, 24, 26, 25, 27, 30, 31, 28, 29, 32, 34, 33, 35, 38, 39, 36, 37, 64, 66, 65, 67, 70, 71, 68, 69, 80, 82, 81, 83, 86, 87, 84, 85, 72, 74, 73, 75, 78, 79, 76, 77, 112, 114, 113, 115, 118, 119, 116, 117, 120, 122, 121, 123, 126, 127, 124, 125, 128, 130, 129, 131, 134, 135, 132, 133, 88, 90, 89, 91, 94, 95, 92, 93, 96, 98, 97, 99, 102, 103, 100, 101, 104, 106, 105, 107, 110, 111, 108, 109, 136, 138, 137, 139, 142, 143, 140, 141]
def q4 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (qrows4.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_4 : ∀ j, p4 (q4 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_4 : shuffle p4 goal = goal := by decide +kernel
def prows5 : List Nat := [9, 11, 8, 10, 14, 15, 13, 12, 1, 3, 0, 2, 6, 7, 5, 4, 41, 43, 40, 42, 46, 47, 45, 44, 57, 59, 56, 58, 62, 63, 61, 60, 49, 51, 48, 50, 54, 55, 53, 52, 17, 19, 16, 18, 22, 23, 21, 20, 25, 27, 24, 26, 30, 31, 29, 28, 33, 35, 32, 34, 38, 39, 37, 36, 65, 67, 64, 66, 70, 71, 69, 68, 81, 83, 80, 82, 86, 87, 85, 84, 73, 75, 72, 74, 78, 79, 77, 76, 113, 115, 112, 114, 118, 119, 117, 116, 129, 131, 128, 130, 134, 135, 133, 132, 121, 123, 120, 122, 126, 127, 125, 124, 89, 91, 88, 90, 94, 95, 93, 92, 97, 99, 96, 98, 102, 103, 101, 100, 105, 107, 104, 106, 110, 111, 109, 108, 137, 139, 136, 138, 142, 143, 141, 140]
def p5 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (prows5.getD j.val 0)
def qrows5 : List Nat := [10, 8, 11, 9, 15, 14, 12, 13, 2, 0, 3, 1, 7, 6, 4, 5, 42, 40, 43, 41, 47, 46, 44, 45, 50, 48, 51, 49, 55, 54, 52, 53, 58, 56, 59, 57, 63, 62, 60, 61, 18, 16, 19, 17, 23, 22, 20, 21, 34, 32, 35, 33, 39, 38, 36, 37, 26, 24, 27, 25, 31, 30, 28, 29, 66, 64, 67, 65, 71, 70, 68, 69, 82, 80, 83, 81, 87, 86, 84, 85, 74, 72, 75, 73, 79, 78, 76, 77, 114, 112, 115, 113, 119, 118, 116, 117, 122, 120, 123, 121, 127, 126, 124, 125, 130, 128, 131, 129, 135, 134, 132, 133, 90, 88, 91, 89, 95, 94, 92, 93, 106, 104, 107, 105, 111, 110, 108, 109, 98, 96, 99, 97, 103, 102, 100, 101, 138, 136, 139, 137, 143, 142, 140, 141]
def q5 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (qrows5.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_5 : ∀ j, p5 (q5 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_5 : shuffle p5 goal = goal := by decide +kernel
def prows6 : List Nat := [10, 8, 11, 9, 15, 14, 12, 13, 2, 0, 3, 1, 7, 6, 4, 5, 42, 40, 43, 41, 47, 46, 44, 45, 50, 48, 51, 49, 55, 54, 52, 53, 58, 56, 59, 57, 63, 62, 60, 61, 18, 16, 19, 17, 23, 22, 20, 21, 34, 32, 35, 33, 39, 38, 36, 37, 26, 24, 27, 25, 31, 30, 28, 29, 66, 64, 67, 65, 71, 70, 68, 69, 82, 80, 83, 81, 87, 86, 84, 85, 74, 72, 75, 73, 79, 78, 76, 77, 114, 112, 115, 113, 119, 118, 116, 117, 122, 120, 123, 121, 127, 126, 124, 125, 130, 128, 131, 129, 135, 134, 132, 133, 90, 88, 91, 89, 95, 94, 92, 93, 106, 104, 107, 105, 111, 110, 108, 109, 98, 96, 99, 97, 103, 102, 100, 101, 138, 136, 139, 137, 143, 142, 140, 141]
def p6 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (prows6.getD j.val 0)
def qrows6 : List Nat := [9, 11, 8, 10, 14, 15, 13, 12, 1, 3, 0, 2, 6, 7, 5, 4, 41, 43, 40, 42, 46, 47, 45, 44, 57, 59, 56, 58, 62, 63, 61, 60, 49, 51, 48, 50, 54, 55, 53, 52, 17, 19, 16, 18, 22, 23, 21, 20, 25, 27, 24, 26, 30, 31, 29, 28, 33, 35, 32, 34, 38, 39, 37, 36, 65, 67, 64, 66, 70, 71, 69, 68, 81, 83, 80, 82, 86, 87, 85, 84, 73, 75, 72, 74, 78, 79, 77, 76, 113, 115, 112, 114, 118, 119, 117, 116, 129, 131, 128, 130, 134, 135, 133, 132, 121, 123, 120, 122, 126, 127, 125, 124, 89, 91, 88, 90, 94, 95, 93, 92, 97, 99, 96, 98, 102, 103, 101, 100, 105, 107, 104, 106, 110, 111, 109, 108, 137, 139, 136, 138, 142, 143, 141, 140]
def q6 (j : Fin 144) : Fin 144 := Fin.ofNat 144 (qrows6.getD j.val 0)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem inv_6 : ∀ j, p6 (q6 j) = j := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem fixed_6 : shuffle p6 goal = goal := by decide +kernel
def bank0 : List W := [0x10101010101010101, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank1 : List W := [0x20202020202020202, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank2 : List W := [0x30303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank3 : List W := [0x40404040404040404, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank4 : List W := [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank5 : List W := [0x80808080808080808, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank6 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank7 : List W := [0xc0c0c0c0c0c0c0c0c, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank8 : List W := [0x101010101010101010, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank9 : List W := [0x202020202020202020, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank10 : List W := [0x404040404040404040, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank11 : List W := [0x808080808080808080, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank12 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank13 : List W := [0xff00000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank14 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank15 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank16 : List W := [0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank17 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank18 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank19 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank20 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank21 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank22 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank23 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank24 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank25 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank26 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff00ffff6b6b6b6b6b6b6b6b6b, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank27 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ff0000ffffaeaeaeaeaeaeaeaeae, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank28 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank29 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank30 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank31 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank32 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank33 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank34 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank35 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def bank36 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5]
def bank37 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffeaeaeaeaeaeaeaeaea]
def bank38 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf]
def bank39 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def bank40 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc]
def bank41 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0]
theorem block_by_children (k : ℕ) (ws : List W) (hn : ws.Nodup)
    (base : ∀ g, goalKind g → ws ≠ [g])
    (kids : ∀ c, c ∈ kidsL k (ws.map BitVec.toNat) → (unpack c).Nodup → blocked k (unpack c).toFinset) :
    blocked (k+1) ws.toFinset := by
  intro g hg hl
  rcases child_exists hg hn hl with eq | ⟨c,hcn,size,next,mem⟩
  · exact base _ hg eq
  · have nd : (unpack (c.map BitVec.toNat)).Nodup := by
      rw [unpack_eq]
      exact (isortW_perm c).nodup_iff.mpr hcn
    have ok := kids _ mem nd
    rw [unpack_eq] at ok
    have sw : (isortW c).toFinset = c.toFinset := List.toFinset_eq_of_perm _ _ (isortW_perm c)
    rw [sw] at ok
    exact ok g hg next
def children_0 : List W := [0x0, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_1 : List W := [0x0, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_2 : List W := [0x0, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_3 : List W := [0x0, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_4 : List W := [0x10101010101010101, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_5 : List W := [0x10101010101010101, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_6 : List W := [0x10101010101010101, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_7 : List W := [0x10101010101010101, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_8 : List W := [0x10101010101010101, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_9 : List W := [0x20202020202020202, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_10 : List W := [0x20202020202020202, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_11 : List W := [0x20202020202020202, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_12 : List W := [0x20202020202020202, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_13 : List W := [0x20202020202020202, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_14 : List W := [0x30303030303030303, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_15 : List W := [0x30303030303030303, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_16 : List W := [0x30303030303030303, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_17 : List W := [0x30303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_18 : List W := [0x30303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_19 : List W := [0x40404040404040404, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_20 : List W := [0x40404040404040404, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_21 : List W := [0x40404040404040404, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_22 : List W := [0x40404040404040404, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_23 : List W := [0x40404040404040404, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_24 : List W := [0x50505050505050505, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_25 : List W := [0x50505050505050505, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_26 : List W := [0x50505050505050505, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_27 : List W := [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_28 : List W := [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_29 : List W := [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_30 : List W := [0x80808080808080808, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_31 : List W := [0x80808080808080808, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_32 : List W := [0x80808080808080808, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_33 : List W := [0x80808080808080808, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_34 : List W := [0x80808080808080808, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_35 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_36 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_37 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_38 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_39 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_40 : List W := [0xa0a0a0a0a0a0a0a0a, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_41 : List W := [0xc0c0c0c0c0c0c0c0c, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_42 : List W := [0xc0c0c0c0c0c0c0c0c, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_43 : List W := [0xc0c0c0c0c0c0c0c0c, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_44 : List W := [0xc0c0c0c0c0c0c0c0c, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_45 : List W := [0xc0c0c0c0c0c0c0c0c, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_46 : List W := [0xf0f0f0f0f0f0f0f0f, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_47 : List W := [0xf0f0f0f0f0f0f0f0f, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_48 : List W := [0x101010101010101010, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_49 : List W := [0x101010101010101010, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_50 : List W := [0x101010101010101010, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_51 : List W := [0x101010101010101010, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_52 : List W := [0x101010101010101010, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_53 : List W := [0x111111111111111111, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_54 : List W := [0x111111111111111111, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_55 : List W := [0x202020202020202020, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_56 : List W := [0x202020202020202020, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_57 : List W := [0x202020202020202020, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_58 : List W := [0x202020202020202020, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_59 : List W := [0x202020202020202020, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_60 : List W := [0x222222222222222222, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_61 : List W := [0x222222222222222222, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_62 : List W := [0x404040404040404040, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_63 : List W := [0x404040404040404040, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_64 : List W := [0x404040404040404040, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_65 : List W := [0x404040404040404040, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_66 : List W := [0x404040404040404040, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_67 : List W := [0x808080808080808080, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_68 : List W := [0x808080808080808080, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_69 : List W := [0x808080808080808080, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_70 : List W := [0x808080808080808080, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_71 : List W := [0x808080808080808080, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_72 : List W := [0xc0c0c0c0c0c0c0c0c0, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_73 : List W := [0xc0c0c0c0c0c0c0c0c0, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_74 : List W := [0xff000000000000000000, 0xff00000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_75 : List W := [0xff000000000000000000, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_76 : List W := [0xff000000000000000000, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_77 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff00ffff434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_78 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_79 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ffff8c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_80 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_81 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_82 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_83 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_84 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_85 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_86 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_87 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_88 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_89 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_90 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_91 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_92 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff00ffff6b6b6b6b6b6b6b6b6b, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_93 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ff0000ffffaeaeaeaeaeaeaeaeae, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_94 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_95 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_96 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_97 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_98 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_99 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_100 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_101 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_102 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_103 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0]
def children_104 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5]
def children_105 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffeaeaeaeaeaeaeaeaea]
def children_106 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf]
def children_107 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def children_108 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc]
def children_109 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0]
def children_110 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0]
def children_111 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_112 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_113 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_114 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_115 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_116 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_117 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_118 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_119 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_120 : List W := [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ffff8c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_121 : List W := [0xff000000000000000000, 0xff00ffff434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_122 : List W := [0xff00000000000000000000, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_123 : List W := [0xff00000000000000000000, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_124 : List W := [0xff00000000000000000000, 0xff000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_125 : List W := [0xff00000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_126 : List W := [0xff00000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_127 : List W := [0xff00000000000000000000, 0xff00ff00434343434343434343, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_128 : List W := [0xff00000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_129 : List W := [0xff00000000000000000000, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_130 : List W := [0xff0000000000000000000000, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_131 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xffffff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_132 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_133 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff00ffff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_134 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_135 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_136 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_137 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_138 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_139 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_140 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff00ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_141 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_142 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_143 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_144 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_145 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00000000ff00ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_146 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff00ffff6b6b6b6b6b6b6b6b6b, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_147 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ff0000ffffaeaeaeaeaeaeaeaeae, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_148 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_149 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_150 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_151 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_152 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_153 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_154 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_155 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_156 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5]
def children_157 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffeaeaeaeaeaeaeaeaea]
def children_158 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0]
def children_159 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf]
def children_160 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def children_161 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc]
def children_162 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0]
def children_163 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0]
def children_164 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000ff00ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_165 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000ff00ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_166 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_167 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_168 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_169 : List W := [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff00ffff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_170 : List W := [0xff0000000000000000000000, 0xffffff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_171 : List W := [0xff0000030303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_172 : List W := [0xff0000030303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_173 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_174 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_175 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_176 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_177 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_178 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_179 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_180 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_181 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff0000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_182 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_183 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_184 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_185 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_186 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff0000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_187 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff00ffff6b6b6b6b6b6b6b6b6b, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_188 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ff0000ffffaeaeaeaeaeaeaeaeae, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_189 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_190 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_191 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_192 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_193 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_194 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_195 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_196 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_197 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5]
def children_198 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffeaeaeaeaeaeaeaeaea]
def children_199 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf]
def children_200 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0]
def children_201 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def children_202 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc]
def children_203 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0]
def children_204 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0]
def children_205 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff0000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_206 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000ff0000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_207 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_208 : List W := [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_209 : List W := [0xff000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_210 : List W := [0xff00ff00434343434343434343, 0xff00ffff434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_211 : List W := [0xff00ff00434343434343434343, 0xffffff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_212 : List W := [0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_213 : List W := [0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_214 : List W := [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_215 : List W := [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_216 : List W := [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_217 : List W := [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_218 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ffff8c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_219 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff00ffff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_220 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff000000000000000000000000, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_221 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_222 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_223 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_224 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_225 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_226 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffffffffff00cfcfcfcfcfcfcfcfcf, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_227 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_228 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_229 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_230 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ffff00ffffdfdfdfdfdfdfdfdfdf, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_231 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_232 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_233 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff00ffff6b6b6b6b6b6b6b6b6b, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_234 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ff0000ffffaeaeaeaeaeaeaeaeae, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_235 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ffff00ffffefefefefefefefefef, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_236 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_237 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_238 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_239 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_240 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_241 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00ffffffffffffffffff, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_242 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_243 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_244 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_245 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5]
def children_246 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffeaeaeaeaeaeaeaeaea]
def children_247 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf]
def children_248 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def children_249 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc]
def children_250 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffff00ff00cfcfcfcfcfcfcfcfcf]
def children_251 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0]
def children_252 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_253 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_254 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_255 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_256 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_257 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffffffffff00cfcfcfcfcfcfcfcfcf, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_258 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_259 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff00ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_260 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff0000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_261 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_262 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_263 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ffff00ffffdfdfdfdfdfdfdfdfdf, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_264 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_265 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_266 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00000000ff00ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_267 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff0000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_268 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ff00ffff6b6b6b6b6b6b6b6b6b, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_269 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ff0000ffffaeaeaeaeaeaeaeaeae, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_270 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000ffff00ffffefefefefefefefefef, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_271 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_272 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_273 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_274 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000404040404040404040, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_275 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000404040404040404040, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_276 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_277 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_278 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff000000ffffffff00ffffffffffffffffff, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_279 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_280 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff0000ffffffffff007f7f7f7f7f7f7f7f7f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_281 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_282 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff00ff00ffffffffff777777777777777777, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_283 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_284 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffff0000ffffffffff7b7b7b7b7b7b7b7b7b, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_285 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5]
def children_286 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffeaeaeaeaeaeaeaeaea]
def children_287 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf]
def children_288 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def children_289 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc]
def children_290 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0]
def children_291 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffffff00f3f3f3f3f3f3f3f3f3]
def children_292 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00ffffffffffffffffff, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_293 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffffff007f7f7f7f7f7f7f7f7f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_294 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffffffff777777777777777777, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_295 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffffffff7b7b7b7b7b7b7b7b7b, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_296 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0]
def children_297 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0]
def children_298 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0]
def children_299 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffff00ff00cfcfcfcfcfcfcfcfcf]
def children_300 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffffff00f3f3f3f3f3f3f3f3f3]
def children_301 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0]
def children_302 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0]
def children_303 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0]
def children_304 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_305 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffffff00737373737373737373, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_306 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000ff00ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_307 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff0000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_308 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000ff00ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_309 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000ff0000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_310 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_311 : List W := [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_312 : List W := [0xff00ff00434343434343434343, 0xff0000ffff8c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_313 : List W := [0xff00ff00434343434343434343, 0xff00ffff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_314 : List W := [0xff00ff00434343434343434343, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_315 : List W := [0xff00ff00434343434343434343, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_316 : List W := [0xff00ffff434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_317 : List W := [0xffffff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_318 : List W := [0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_319 : List W := [0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0]
def children_320 : List W := [0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3]
def children_12Atlas : List (List W) := [children_0, children_3, children_4, children_9, children_14, children_19, children_24, children_30, children_35, children_41, children_48, children_55, children_62, children_67, children_74, children_75, children_76, children_77, children_78, children_79, children_80, children_81, children_82, children_83, children_84, children_85, children_86, children_87, children_88, children_89, children_90, children_91, children_92, children_93, children_94, children_95, children_96, children_97, children_98, children_99, children_100, children_101, children_102, children_103, children_104, children_105, children_106, children_107, children_108, children_109, children_110, children_111, children_112, children_113, children_114, children_115, children_116, children_117, children_118, children_119, children_120, children_121, children_210, children_218, children_253, children_276, children_296, children_301, children_304, children_310, children_312, children_316]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_12Atlascovers : (kidsL 9 (bank12.map BitVec.toNat)).all (fun c => !decide (unpack c).Nodup || children_12Atlas.contains (unpack c)) = true := by decide +kernel
def children_14Atlas : List (List W) := [children_1, children_3, children_5, children_10, children_15, children_20, children_25, children_31, children_36, children_42, children_49, children_56, children_63, children_68, children_75, children_122, children_130, children_131, children_132, children_133, children_134, children_135, children_136, children_137, children_138, children_139, children_140, children_141, children_142, children_143, children_144, children_145, children_146, children_147, children_148, children_149, children_150, children_151, children_152, children_153, children_154, children_155, children_156, children_157, children_158, children_159, children_160, children_161, children_162, children_163, children_164, children_165, children_166, children_167, children_168, children_169, children_170, children_211, children_219, children_259, children_266, children_297, children_302, children_306, children_308, children_313, children_317]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_14Atlascovers : (kidsL 9 (bank14.map BitVec.toNat)).all (fun c => !decide (unpack c).Nodup || children_14Atlas.contains (unpack c)) = true := by decide +kernel
def children_15Atlas : List (List W) := [children_2, children_3, children_6, children_11, children_16, children_21, children_26, children_32, children_37, children_43, children_50, children_57, children_64, children_69, children_76, children_123, children_124, children_130, children_173, children_174, children_175, children_176, children_177, children_178, children_179, children_180, children_181, children_182, children_183, children_184, children_185, children_186, children_187, children_188, children_189, children_190, children_191, children_192, children_193, children_194, children_195, children_196, children_197, children_198, children_199, children_200, children_201, children_202, children_203, children_204, children_205, children_206, children_207, children_208, children_209, children_222, children_254, children_260, children_267, children_298, children_303, children_307, children_309, children_311, children_314]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_15Atlascovers : (kidsL 9 (bank15.map BitVec.toNat)).all (fun c => !decide (unpack c).Nodup || children_15Atlas.contains (unpack c)) = true := by decide +kernel
def children_17Atlas : List (List W) := [children_7, children_12, children_17, children_22, children_27, children_29, children_33, children_38, children_40, children_44, children_46, children_47, children_51, children_58, children_65, children_70, children_72, children_73, children_80, children_125, children_127, children_128, children_129, children_134, children_175, children_212, children_220, children_221, children_223, children_224, children_225, children_226, children_227, children_228, children_229, children_230, children_231, children_232, children_233, children_234, children_235, children_236, children_237, children_238, children_239, children_240, children_241, children_242, children_243, children_244, children_245, children_246, children_247, children_248, children_249, children_250, children_251, children_257, children_263, children_270, children_292, children_299, children_315, children_318]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_17Atlascovers : (kidsL 9 (bank17.map BitVec.toNat)).all (fun c => !decide (unpack c).Nodup || children_17Atlas.contains (unpack c)) = true := by decide +kernel
def children_31Atlas : List (List W) := [children_8, children_13, children_18, children_23, children_28, children_34, children_39, children_45, children_52, children_53, children_54, children_59, children_60, children_61, children_66, children_71, children_98, children_126, children_151, children_171, children_172, children_192, children_209, children_213, children_214, children_215, children_216, children_217, children_239, children_252, children_255, children_256, children_258, children_261, children_262, children_264, children_265, children_268, children_269, children_271, children_272, children_273, children_274, children_275, children_277, children_278, children_279, children_280, children_281, children_282, children_283, children_284, children_285, children_286, children_287, children_288, children_289, children_290, children_291, children_292, children_293, children_294, children_295, children_300, children_305, children_318, children_319, children_320]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_31Atlascovers : (kidsL 9 (bank31.map BitVec.toNat)).all (fun c => !decide (unpack c).Nodup || children_31Atlas.contains (unpack c)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_0ok : blocked 9 children_0.toFinset := literal_block 9 children_0 [0x0, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_1ok : blocked 9 children_1.toFinset := literal_block 9 children_1 [0x0, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_2ok : blocked 9 children_2.toFinset := literal_block 9 children_2 [0x0, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_3ok : blocked 9 children_3.toFinset := literal_block 9 children_3 [0x0, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_4ok : blocked 9 children_4.toFinset := literal_block 9 children_4 [0x10101010101010101, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_5ok : blocked 9 children_5.toFinset := literal_block 9 children_5 [0x10101010101010101, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_6ok : blocked 9 children_6.toFinset := literal_block 9 children_6 [0x10101010101010101, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_7ok : blocked 9 children_7.toFinset := literal_block 9 children_7 [0x10101010101010101, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_8ok : blocked 9 children_8.toFinset := literal_block 9 children_8 [0x10101010101010101, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_9go : children_9.toFinset.image (shuffle p2) = children_4.toFinset := by decide +kernel
theorem children_9ok : blocked 9 children_9.toFinset := move_block inv_2 fixed_2 children_9go children_4ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_10go : children_10.toFinset.image (shuffle p2) = children_5.toFinset := by decide +kernel
theorem children_10ok : blocked 9 children_10.toFinset := move_block inv_2 fixed_2 children_10go children_5ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_11go : children_11.toFinset.image (shuffle p2) = children_6.toFinset := by decide +kernel
theorem children_11ok : blocked 9 children_11.toFinset := move_block inv_2 fixed_2 children_11go children_6ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_12go : children_12.toFinset.image (shuffle p2) = children_7.toFinset := by decide +kernel
theorem children_12ok : blocked 9 children_12.toFinset := move_block inv_2 fixed_2 children_12go children_7ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_13go : children_13.toFinset.image (shuffle p2) = children_8.toFinset := by decide +kernel
theorem children_13ok : blocked 9 children_13.toFinset := move_block inv_2 fixed_2 children_13go children_8ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_14ok : blocked 9 children_14.toFinset := literal_block 9 children_14 [0x30303030303030303, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_15ok : blocked 9 children_15.toFinset := literal_block 9 children_15 [0x30303030303030303, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_16ok : blocked 9 children_16.toFinset := literal_block 9 children_16 [0x30303030303030303, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_17ok : blocked 9 children_17.toFinset := literal_block 9 children_17 [0x30303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_18ok : blocked 9 children_18.toFinset := literal_block 9 children_18 [0x30303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_19go : children_19.toFinset.image (shuffle p1) = children_4.toFinset := by decide +kernel
theorem children_19ok : blocked 9 children_19.toFinset := move_block inv_1 fixed_1 children_19go children_4ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_20go : children_20.toFinset.image (shuffle p1) = children_5.toFinset := by decide +kernel
theorem children_20ok : blocked 9 children_20.toFinset := move_block inv_1 fixed_1 children_20go children_5ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_21ok : blocked 9 children_21.toFinset := literal_block 9 children_21 [0x40404040404040404, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_22go : children_22.toFinset.image (shuffle p1) = children_7.toFinset := by decide +kernel
theorem children_22ok : blocked 9 children_22.toFinset := move_block inv_1 fixed_1 children_22go children_7ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_23ok : blocked 9 children_23.toFinset := literal_block 9 children_23 [0x40404040404040404, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_24ok : blocked 9 children_24.toFinset := literal_block 9 children_24 [0x50505050505050505, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_25ok : blocked 9 children_25.toFinset := literal_block 9 children_25 [0x50505050505050505, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_26ok : blocked 9 children_26.toFinset := literal_block 9 children_26 [0x50505050505050505, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_27ok : blocked 9 children_27.toFinset := literal_block 9 children_27 [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_28ok : blocked 9 children_28.toFinset := literal_block 9 children_28 [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_29ok : blocked 9 children_29.toFinset := literal_block 9 children_29 [0x50505050505050505, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_30go : children_30.toFinset.image (shuffle p3) = children_4.toFinset := by decide +kernel
theorem children_30ok : blocked 9 children_30.toFinset := move_block inv_3 fixed_3 children_30go children_4ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_31go : children_31.toFinset.image (shuffle p3) = children_5.toFinset := by decide +kernel
theorem children_31ok : blocked 9 children_31.toFinset := move_block inv_3 fixed_3 children_31go children_5ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_32go : children_32.toFinset.image (shuffle p2) = children_21.toFinset := by decide +kernel
theorem children_32ok : blocked 9 children_32.toFinset := move_block inv_2 fixed_2 children_32go children_21ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_33go : children_33.toFinset.image (shuffle p3) = children_7.toFinset := by decide +kernel
theorem children_33ok : blocked 9 children_33.toFinset := move_block inv_3 fixed_3 children_33go children_7ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_34go : children_34.toFinset.image (shuffle p2) = children_23.toFinset := by decide +kernel
theorem children_34ok : blocked 9 children_34.toFinset := move_block inv_2 fixed_2 children_34go children_23ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_35go : children_35.toFinset.image (shuffle p2) = children_24.toFinset := by decide +kernel
theorem children_35ok : blocked 9 children_35.toFinset := move_block inv_2 fixed_2 children_35go children_24ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_36go : children_36.toFinset.image (shuffle p2) = children_25.toFinset := by decide +kernel
theorem children_36ok : blocked 9 children_36.toFinset := move_block inv_2 fixed_2 children_36go children_25ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_37go : children_37.toFinset.image (shuffle p2) = children_26.toFinset := by decide +kernel
theorem children_37ok : blocked 9 children_37.toFinset := move_block inv_2 fixed_2 children_37go children_26ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_38go : children_38.toFinset.image (shuffle p2) = children_27.toFinset := by decide +kernel
theorem children_38ok : blocked 9 children_38.toFinset := move_block inv_2 fixed_2 children_38go children_27ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_39go : children_39.toFinset.image (shuffle p2) = children_28.toFinset := by decide +kernel
theorem children_39ok : blocked 9 children_39.toFinset := move_block inv_2 fixed_2 children_39go children_28ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_40go : children_40.toFinset.image (shuffle p2) = children_29.toFinset := by decide +kernel
theorem children_40ok : blocked 9 children_40.toFinset := move_block inv_2 fixed_2 children_40go children_29ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_41go : children_41.toFinset.image (shuffle p1) = children_14.toFinset := by decide +kernel
theorem children_41ok : blocked 9 children_41.toFinset := move_block inv_1 fixed_1 children_41go children_14ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_42go : children_42.toFinset.image (shuffle p1) = children_15.toFinset := by decide +kernel
theorem children_42ok : blocked 9 children_42.toFinset := move_block inv_1 fixed_1 children_42go children_15ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_43ok : blocked 9 children_43.toFinset := literal_block 9 children_43 [0xc0c0c0c0c0c0c0c0c, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_44go : children_44.toFinset.image (shuffle p1) = children_17.toFinset := by decide +kernel
theorem children_44ok : blocked 9 children_44.toFinset := move_block inv_1 fixed_1 children_44go children_17ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_45ok : blocked 9 children_45.toFinset := literal_block 9 children_45 [0xc0c0c0c0c0c0c0c0c, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_46ok : blocked 9 children_46.toFinset := literal_block 9 children_46 [0xf0f0f0f0f0f0f0f0f, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_47ok : blocked 9 children_47.toFinset := literal_block 9 children_47 [0xf0f0f0f0f0f0f0f0f, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_48ok : blocked 9 children_48.toFinset := literal_block 9 children_48 [0x101010101010101010, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_49ok : blocked 9 children_49.toFinset := literal_block 9 children_49 [0x101010101010101010, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_50ok : blocked 9 children_50.toFinset := literal_block 9 children_50 [0x101010101010101010, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_51ok : blocked 9 children_51.toFinset := literal_block 9 children_51 [0x101010101010101010, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_52ok : blocked 9 children_52.toFinset := literal_block 9 children_52 [0x101010101010101010, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_53ok : blocked 9 children_53.toFinset := literal_block 9 children_53 [0x111111111111111111, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_54ok : blocked 9 children_54.toFinset := literal_block 9 children_54 [0x111111111111111111, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_55go : children_55.toFinset.image (shuffle p2) = children_48.toFinset := by decide +kernel
theorem children_55ok : blocked 9 children_55.toFinset := move_block inv_2 fixed_2 children_55go children_48ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_56go : children_56.toFinset.image (shuffle p2) = children_49.toFinset := by decide +kernel
theorem children_56ok : blocked 9 children_56.toFinset := move_block inv_2 fixed_2 children_56go children_49ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_57go : children_57.toFinset.image (shuffle p2) = children_50.toFinset := by decide +kernel
theorem children_57ok : blocked 9 children_57.toFinset := move_block inv_2 fixed_2 children_57go children_50ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_58go : children_58.toFinset.image (shuffle p2) = children_51.toFinset := by decide +kernel
theorem children_58ok : blocked 9 children_58.toFinset := move_block inv_2 fixed_2 children_58go children_51ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_59go : children_59.toFinset.image (shuffle p2) = children_52.toFinset := by decide +kernel
theorem children_59ok : blocked 9 children_59.toFinset := move_block inv_2 fixed_2 children_59go children_52ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_60go : children_60.toFinset.image (shuffle p2) = children_53.toFinset := by decide +kernel
theorem children_60ok : blocked 9 children_60.toFinset := move_block inv_2 fixed_2 children_60go children_53ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_61go : children_61.toFinset.image (shuffle p2) = children_54.toFinset := by decide +kernel
theorem children_61ok : blocked 9 children_61.toFinset := move_block inv_2 fixed_2 children_61go children_54ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_62ok : blocked 9 children_62.toFinset := literal_block 9 children_62 [0x404040404040404040, 0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_63ok : blocked 9 children_63.toFinset := literal_block 9 children_63 [0x404040404040404040, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_64ok : blocked 9 children_64.toFinset := literal_block 9 children_64 [0x404040404040404040, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_65ok : blocked 9 children_65.toFinset := literal_block 9 children_65 [0x404040404040404040, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_66ok : blocked 9 children_66.toFinset := literal_block 9 children_66 [0x404040404040404040, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_67go : children_67.toFinset.image (shuffle p1) = children_62.toFinset := by decide +kernel
theorem children_67ok : blocked 9 children_67.toFinset := move_block inv_1 fixed_1 children_67go children_62ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_68go : children_68.toFinset.image (shuffle p1) = children_63.toFinset := by decide +kernel
theorem children_68ok : blocked 9 children_68.toFinset := move_block inv_1 fixed_1 children_68go children_63ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_69ok : blocked 9 children_69.toFinset := literal_block 9 children_69 [0x808080808080808080, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_70go : children_70.toFinset.image (shuffle p1) = children_65.toFinset := by decide +kernel
theorem children_70ok : blocked 9 children_70.toFinset := move_block inv_1 fixed_1 children_70go children_65ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_71ok : blocked 9 children_71.toFinset := literal_block 9 children_71 [0x808080808080808080, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_72ok : blocked 9 children_72.toFinset := literal_block 9 children_72 [0xc0c0c0c0c0c0c0c0c0, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_73ok : blocked 9 children_73.toFinset := literal_block 9 children_73 [0xc0c0c0c0c0c0c0c0c0, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_74ok : blocked 9 children_74.toFinset := literal_block 9 children_74 [0xff000000000000000000, 0xff00000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_75ok : blocked 9 children_75.toFinset := literal_block 9 children_75 [0xff000000000000000000, 0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_76ok : blocked 9 children_76.toFinset := literal_block 9 children_76 [0xff000000000000000000, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_77ok : blocked 9 children_77.toFinset := literal_block 9 children_77 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff00ffff434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_78go : children_78.toFinset.image (shuffle p1) = children_76.toFinset := by decide +kernel
theorem children_78ok : blocked 9 children_78.toFinset := move_block inv_1 fixed_1 children_78go children_76ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_79go : children_79.toFinset.image (shuffle p1) = children_77.toFinset := by decide +kernel
theorem children_79ok : blocked 9 children_79.toFinset := move_block inv_1 fixed_1 children_79go children_77ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_80ok : blocked 9 children_80.toFinset := literal_block 9 children_80 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_81ok : blocked 9 children_81.toFinset := literal_block 9 children_81 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_82ok : blocked 9 children_82.toFinset := literal_block 9 children_82 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_83ok : blocked 9 children_83.toFinset := literal_block 9 children_83 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_84go : children_84.toFinset.image (shuffle p1) = children_83.toFinset := by decide +kernel
theorem children_84ok : blocked 9 children_84.toFinset := move_block inv_1 fixed_1 children_84go children_83ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_85ok : blocked 9 children_85.toFinset := literal_block 9 children_85 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_86ok : blocked 9 children_86.toFinset := literal_block 9 children_86 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_87ok : blocked 9 children_87.toFinset := literal_block 9 children_87 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_88go : children_88.toFinset.image (shuffle p1) = children_87.toFinset := by decide +kernel
theorem children_88ok : blocked 9 children_88.toFinset := move_block inv_1 fixed_1 children_88go children_87ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_89ok : blocked 9 children_89.toFinset := literal_block 9 children_89 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_90go : children_90.toFinset.image (shuffle p2) = children_85.toFinset := by decide +kernel
theorem children_90ok : blocked 9 children_90.toFinset := move_block inv_2 fixed_2 children_90go children_85ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_91go : children_91.toFinset.image (shuffle p2) = children_86.toFinset := by decide +kernel
theorem children_91ok : blocked 9 children_91.toFinset := move_block inv_2 fixed_2 children_91go children_86ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_92go : children_92.toFinset.image (shuffle p2) = children_87.toFinset := by decide +kernel
theorem children_92ok : blocked 9 children_92.toFinset := move_block inv_2 fixed_2 children_92go children_87ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_93go : children_93.toFinset.image (shuffle p3) = children_87.toFinset := by decide +kernel
theorem children_93ok : blocked 9 children_93.toFinset := move_block inv_3 fixed_3 children_93go children_87ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_94go : children_94.toFinset.image (shuffle p2) = children_89.toFinset := by decide +kernel
theorem children_94ok : blocked 9 children_94.toFinset := move_block inv_2 fixed_2 children_94go children_89ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_95ok : blocked 9 children_95.toFinset := literal_block 9 children_95 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_96ok : blocked 9 children_96.toFinset := literal_block 9 children_96 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_97ok : blocked 9 children_97.toFinset := literal_block 9 children_97 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_98ok : blocked 9 children_98.toFinset := literal_block 9 children_98 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_99go : children_99.toFinset.image (shuffle p1) = children_98.toFinset := by decide +kernel
theorem children_99ok : blocked 9 children_99.toFinset := move_block inv_1 fixed_1 children_99go children_98ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_100ok : blocked 9 children_100.toFinset := literal_block 9 children_100 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_101ok : blocked 9 children_101.toFinset := literal_block 9 children_101 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_102go : children_102.toFinset.image (shuffle p2) = children_101.toFinset := by decide +kernel
theorem children_102ok : blocked 9 children_102.toFinset := move_block inv_2 fixed_2 children_102go children_101ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_103ok : blocked 9 children_103.toFinset := literal_block 9 children_103 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_104ok : blocked 9 children_104.toFinset := literal_block 9 children_104 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_105go : children_105.toFinset.image (shuffle p2) = children_104.toFinset := by decide +kernel
theorem children_105ok : blocked 9 children_105.toFinset := move_block inv_2 fixed_2 children_105go children_104ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_106ok : blocked 9 children_106.toFinset := literal_block 9 children_106 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_107ok : blocked 9 children_107.toFinset := literal_block 9 children_107 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_108go : children_108.toFinset.image (shuffle p1) = children_107.toFinset := by decide +kernel
theorem children_108ok : blocked 9 children_108.toFinset := move_block inv_1 fixed_1 children_108go children_107ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_109ok : blocked 9 children_109.toFinset := literal_block 9 children_109 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_110ok : blocked 9 children_110.toFinset := literal_block 9 children_110 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_111ok : blocked 9 children_111.toFinset := literal_block 9 children_111 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_112ok : blocked 9 children_112.toFinset := literal_block 9 children_112 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ff00ff2f2f2f2f2f2f2f2f2f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_113ok : blocked 9 children_113.toFinset := literal_block 9 children_113 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_114ok : blocked 9 children_114.toFinset := literal_block 9 children_114 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ffffff0000303030303030303030, 0xffff0000ffffff00ff3a3a3a3a3a3a3a3a3a, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_115go : children_115.toFinset.image (shuffle p2) = children_112.toFinset := by decide +kernel
theorem children_115ok : blocked 9 children_115.toFinset := move_block inv_2 fixed_2 children_115go children_112ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_116go : children_116.toFinset.image (shuffle p2) = children_113.toFinset := by decide +kernel
theorem children_116ok : blocked 9 children_116.toFinset := move_block inv_2 fixed_2 children_116go children_113ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_117go : children_117.toFinset.image (shuffle p2) = children_114.toFinset := by decide +kernel
theorem children_117ok : blocked 9 children_117.toFinset := move_block inv_2 fixed_2 children_117go children_114ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_118ok : blocked 9 children_118.toFinset := literal_block 9 children_118 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_119ok : blocked 9 children_119.toFinset := literal_block 9 children_119 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_120ok : blocked 9 children_120.toFinset := literal_block 9 children_120 [0xff000000000000000000, 0xff00ff00434343434343434343, 0xff0000ffff8c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_121go : children_121.toFinset.image (shuffle p1) = children_120.toFinset := by decide +kernel
theorem children_121ok : blocked 9 children_121.toFinset := move_block inv_1 fixed_1 children_121go children_120ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_122go : children_122.toFinset.image (shuffle p4) = children_81.toFinset := by decide +kernel
theorem children_122ok : blocked 9 children_122.toFinset := move_block inv_4 fixed_4 children_122go children_81ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_123go : children_123.toFinset.image (shuffle p4) = children_85.toFinset := by decide +kernel
theorem children_123ok : blocked 9 children_123.toFinset := move_block inv_4 fixed_4 children_123go children_85ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_124go : children_124.toFinset.image (shuffle p4) = children_86.toFinset := by decide +kernel
theorem children_124ok : blocked 9 children_124.toFinset := move_block inv_4 fixed_4 children_124go children_86ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_125go : children_125.toFinset.image (shuffle p4) = children_95.toFinset := by decide +kernel
theorem children_125ok : blocked 9 children_125.toFinset := move_block inv_4 fixed_4 children_125go children_95ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_126go : children_126.toFinset.image (shuffle p4) = children_104.toFinset := by decide +kernel
theorem children_126ok : blocked 9 children_126.toFinset := move_block inv_4 fixed_4 children_126go children_104ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_127go : children_127.toFinset.image (shuffle p4) = children_113.toFinset := by decide +kernel
theorem children_127ok : blocked 9 children_127.toFinset := move_block inv_4 fixed_4 children_127go children_113ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_128go : children_128.toFinset.image (shuffle p6) = children_113.toFinset := by decide +kernel
theorem children_128ok : blocked 9 children_128.toFinset := move_block inv_6 fixed_6 children_128go children_113ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_129go : children_129.toFinset.image (shuffle p4) = children_118.toFinset := by decide +kernel
theorem children_129ok : blocked 9 children_129.toFinset := move_block inv_4 fixed_4 children_129go children_118ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_130ok : blocked 9 children_130.toFinset := literal_block 9 children_130 [0xff0000000000000000000000, 0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_131ok : blocked 9 children_131.toFinset := literal_block 9 children_131 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xffffff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_132go : children_132.toFinset.image (shuffle p1) = children_130.toFinset := by decide +kernel
theorem children_132ok : blocked 9 children_132.toFinset := move_block inv_1 fixed_1 children_132go children_130ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_133go : children_133.toFinset.image (shuffle p1) = children_131.toFinset := by decide +kernel
theorem children_133ok : blocked 9 children_133.toFinset := move_block inv_1 fixed_1 children_133go children_131ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_134ok : blocked 9 children_134.toFinset := literal_block 9 children_134 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_135ok : blocked 9 children_135.toFinset := literal_block 9 children_135 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_136ok : blocked 9 children_136.toFinset := literal_block 9 children_136 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_137ok : blocked 9 children_137.toFinset := literal_block 9 children_137 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_138go : children_138.toFinset.image (shuffle p1) = children_137.toFinset := by decide +kernel
theorem children_138ok : blocked 9 children_138.toFinset := move_block inv_1 fixed_1 children_138go children_137ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_139ok : blocked 9 children_139.toFinset := literal_block 9 children_139 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_140ok : blocked 9 children_140.toFinset := literal_block 9 children_140 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff00ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_141ok : blocked 9 children_141.toFinset := literal_block 9 children_141 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_142go : children_142.toFinset.image (shuffle p1) = children_141.toFinset := by decide +kernel
theorem children_142ok : blocked 9 children_142.toFinset := move_block inv_1 fixed_1 children_142go children_141ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_143ok : blocked 9 children_143.toFinset := literal_block 9 children_143 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_144go : children_144.toFinset.image (shuffle p2) = children_139.toFinset := by decide +kernel
theorem children_144ok : blocked 9 children_144.toFinset := move_block inv_2 fixed_2 children_144go children_139ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_145go : children_145.toFinset.image (shuffle p2) = children_140.toFinset := by decide +kernel
theorem children_145ok : blocked 9 children_145.toFinset := move_block inv_2 fixed_2 children_145go children_140ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_146go : children_146.toFinset.image (shuffle p2) = children_141.toFinset := by decide +kernel
theorem children_146ok : blocked 9 children_146.toFinset := move_block inv_2 fixed_2 children_146go children_141ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_147go : children_147.toFinset.image (shuffle p3) = children_141.toFinset := by decide +kernel
theorem children_147ok : blocked 9 children_147.toFinset := move_block inv_3 fixed_3 children_147go children_141ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_148go : children_148.toFinset.image (shuffle p2) = children_143.toFinset := by decide +kernel
theorem children_148ok : blocked 9 children_148.toFinset := move_block inv_2 fixed_2 children_148go children_143ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_149ok : blocked 9 children_149.toFinset := literal_block 9 children_149 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_150ok : blocked 9 children_150.toFinset := literal_block 9 children_150 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_151ok : blocked 9 children_151.toFinset := literal_block 9 children_151 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_152go : children_152.toFinset.image (shuffle p1) = children_151.toFinset := by decide +kernel
theorem children_152ok : blocked 9 children_152.toFinset := move_block inv_1 fixed_1 children_152go children_151ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_153ok : blocked 9 children_153.toFinset := literal_block 9 children_153 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_154ok : blocked 9 children_154.toFinset := literal_block 9 children_154 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_155go : children_155.toFinset.image (shuffle p2) = children_154.toFinset := by decide +kernel
theorem children_155ok : blocked 9 children_155.toFinset := move_block inv_2 fixed_2 children_155go children_154ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_156ok : blocked 9 children_156.toFinset := literal_block 9 children_156 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_157go : children_157.toFinset.image (shuffle p2) = children_156.toFinset := by decide +kernel
theorem children_157ok : blocked 9 children_157.toFinset := move_block inv_2 fixed_2 children_157go children_156ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_158ok : blocked 9 children_158.toFinset := literal_block 9 children_158 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_159ok : blocked 9 children_159.toFinset := literal_block 9 children_159 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_160ok : blocked 9 children_160.toFinset := literal_block 9 children_160 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_161go : children_161.toFinset.image (shuffle p1) = children_160.toFinset := by decide +kernel
theorem children_161ok : blocked 9 children_161.toFinset := move_block inv_1 fixed_1 children_161go children_160ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_162ok : blocked 9 children_162.toFinset := literal_block 9 children_162 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_163ok : blocked 9 children_163.toFinset := literal_block 9 children_163 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_164ok : blocked 9 children_164.toFinset := literal_block 9 children_164 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000ff00ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_165go : children_165.toFinset.image (shuffle p2) = children_164.toFinset := by decide +kernel
theorem children_165ok : blocked 9 children_165.toFinset := move_block inv_2 fixed_2 children_165go children_164ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_166ok : blocked 9 children_166.toFinset := literal_block 9 children_166 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_167go : children_167.toFinset.image (shuffle p2) = children_166.toFinset := by decide +kernel
theorem children_167ok : blocked 9 children_167.toFinset := move_block inv_2 fixed_2 children_167go children_166ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_168ok : blocked 9 children_168.toFinset := literal_block 9 children_168 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_169ok : blocked 9 children_169.toFinset := literal_block 9 children_169 [0xff0000000000000000000000, 0xff00ff00434343434343434343, 0xff00ffff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_170go : children_170.toFinset.image (shuffle p1) = children_169.toFinset := by decide +kernel
theorem children_170ok : blocked 9 children_170.toFinset := move_block inv_1 fixed_1 children_170go children_169ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_171ok : blocked 9 children_171.toFinset := literal_block 9 children_171 [0xff0000030303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_172ok : blocked 9 children_172.toFinset := literal_block 9 children_172 [0xff0000030303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_173ok : blocked 9 children_173.toFinset := literal_block 9 children_173 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff00000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_174ok : blocked 9 children_174.toFinset := literal_block 9 children_174 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_175ok : blocked 9 children_175.toFinset := literal_block 9 children_175 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_176go : children_176.toFinset.image (shuffle p4) = children_139.toFinset := by decide +kernel
theorem children_176ok : blocked 9 children_176.toFinset := move_block inv_4 fixed_4 children_176go children_139ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_177ok : blocked 9 children_177.toFinset := literal_block 9 children_177 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_178ok : blocked 9 children_178.toFinset := literal_block 9 children_178 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_179ok : blocked 9 children_179.toFinset := literal_block 9 children_179 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_180ok : blocked 9 children_180.toFinset := literal_block 9 children_180 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff000000000000000000000000000000, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_181ok : blocked 9 children_181.toFinset := literal_block 9 children_181 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff0000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_182ok : blocked 9 children_182.toFinset := literal_block 9 children_182 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_183ok : blocked 9 children_183.toFinset := literal_block 9 children_183 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_184ok : blocked 9 children_184.toFinset := literal_block 9 children_184 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_185go : children_185.toFinset.image (shuffle p2) = children_180.toFinset := by decide +kernel
theorem children_185ok : blocked 9 children_185.toFinset := move_block inv_2 fixed_2 children_185go children_180ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_186go : children_186.toFinset.image (shuffle p2) = children_181.toFinset := by decide +kernel
theorem children_186ok : blocked 9 children_186.toFinset := move_block inv_2 fixed_2 children_186go children_181ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_187go : children_187.toFinset.image (shuffle p2) = children_182.toFinset := by decide +kernel
theorem children_187ok : blocked 9 children_187.toFinset := move_block inv_2 fixed_2 children_187go children_182ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_188go : children_188.toFinset.image (shuffle p2) = children_183.toFinset := by decide +kernel
theorem children_188ok : blocked 9 children_188.toFinset := move_block inv_2 fixed_2 children_188go children_183ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_189go : children_189.toFinset.image (shuffle p2) = children_184.toFinset := by decide +kernel
theorem children_189ok : blocked 9 children_189.toFinset := move_block inv_2 fixed_2 children_189go children_184ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_190ok : blocked 9 children_190.toFinset := literal_block 9 children_190 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_191ok : blocked 9 children_191.toFinset := literal_block 9 children_191 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_192ok : blocked 9 children_192.toFinset := literal_block 9 children_192 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_193ok : blocked 9 children_193.toFinset := literal_block 9 children_193 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_194ok : blocked 9 children_194.toFinset := literal_block 9 children_194 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_195ok : blocked 9 children_195.toFinset := literal_block 9 children_195 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_196go : children_196.toFinset.image (shuffle p2) = children_195.toFinset := by decide +kernel
theorem children_196ok : blocked 9 children_196.toFinset := move_block inv_2 fixed_2 children_196go children_195ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_197ok : blocked 9 children_197.toFinset := literal_block 9 children_197 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_198go : children_198.toFinset.image (shuffle p2) = children_197.toFinset := by decide +kernel
theorem children_198ok : blocked 9 children_198.toFinset := move_block inv_2 fixed_2 children_198go children_197ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_199ok : blocked 9 children_199.toFinset := literal_block 9 children_199 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_200ok : blocked 9 children_200.toFinset := literal_block 9 children_200 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_201ok : blocked 9 children_201.toFinset := literal_block 9 children_201 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_202ok : blocked 9 children_202.toFinset := literal_block 9 children_202 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_203ok : blocked 9 children_203.toFinset := literal_block 9 children_203 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_204ok : blocked 9 children_204.toFinset := literal_block 9 children_204 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_205ok : blocked 9 children_205.toFinset := literal_block 9 children_205 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff0000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_206go : children_206.toFinset.image (shuffle p2) = children_205.toFinset := by decide +kernel
theorem children_206ok : blocked 9 children_206.toFinset := move_block inv_2 fixed_2 children_206go children_205ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_207ok : blocked 9 children_207.toFinset := literal_block 9 children_207 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_208ok : blocked 9 children_208.toFinset := literal_block 9 children_208 [0xff000000000000000000000000, 0xff00ff00434343434343434343, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_209ok : blocked 9 children_209.toFinset := literal_block 9 children_209 [0xff000000000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_210ok : blocked 9 children_210.toFinset := literal_block 9 children_210 [0xff00ff00434343434343434343, 0xff00ffff434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_211ok : blocked 9 children_211.toFinset := literal_block 9 children_211 [0xff00ff00434343434343434343, 0xffffff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_212go : children_212.toFinset.image (shuffle p1) = children_175.toFinset := by decide +kernel
theorem children_212ok : blocked 9 children_212.toFinset := move_block inv_1 fixed_1 children_212go children_175ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_213go : children_213.toFinset.image (shuffle p1) = children_193.toFinset := by decide +kernel
theorem children_213ok : blocked 9 children_213.toFinset := move_block inv_1 fixed_1 children_213go children_193ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_214ok : blocked 9 children_214.toFinset := literal_block 9 children_214 [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_215ok : blocked 9 children_215.toFinset := literal_block 9 children_215 [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_216ok : blocked 9 children_216.toFinset := literal_block 9 children_216 [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_217ok : blocked 9 children_217.toFinset := literal_block 9 children_217 [0xff00ff00434343434343434343, 0xff0000ff00000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_218go : children_218.toFinset.image (shuffle p1) = children_210.toFinset := by decide +kernel
theorem children_218ok : blocked 9 children_218.toFinset := move_block inv_1 fixed_1 children_218go children_210ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_219go : children_219.toFinset.image (shuffle p1) = children_211.toFinset := by decide +kernel
theorem children_219ok : blocked 9 children_219.toFinset := move_block inv_1 fixed_1 children_219go children_211ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_220ok : blocked 9 children_220.toFinset := literal_block 9 children_220 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff000000000000000000000000, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_221ok : blocked 9 children_221.toFinset := literal_block 9 children_221 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff000000000000000000000000, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_222ok : blocked 9 children_222.toFinset := literal_block 9 children_222 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_223go : children_223.toFinset.image (shuffle p4) = children_149.toFinset := by decide +kernel
theorem children_223ok : blocked 9 children_223.toFinset := move_block inv_4 fixed_4 children_223go children_149ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_224ok : blocked 9 children_224.toFinset := literal_block 9 children_224 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_225go : children_225.toFinset.image (shuffle p1) = children_224.toFinset := by decide +kernel
theorem children_225ok : blocked 9 children_225.toFinset := move_block inv_1 fixed_1 children_225go children_224ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_226ok : blocked 9 children_226.toFinset := literal_block 9 children_226 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffffffffff00cfcfcfcfcfcfcfcfcf, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_227go : children_227.toFinset.image (shuffle p4) = children_190.toFinset := by decide +kernel
theorem children_227ok : blocked 9 children_227.toFinset := move_block inv_4 fixed_4 children_227go children_190ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_228ok : blocked 9 children_228.toFinset := literal_block 9 children_228 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_229go : children_229.toFinset.image (shuffle p1) = children_228.toFinset := by decide +kernel
theorem children_229ok : blocked 9 children_229.toFinset := move_block inv_1 fixed_1 children_229go children_228ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_230ok : blocked 9 children_230.toFinset := literal_block 9 children_230 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ffff00ffffdfdfdfdfdfdfdfdfdf, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_231ok : blocked 9 children_231.toFinset := literal_block 9 children_231 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_232go : children_232.toFinset.image (shuffle p5) = children_190.toFinset := by decide +kernel
theorem children_232ok : blocked 9 children_232.toFinset := move_block inv_5 fixed_5 children_232go children_190ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_233go : children_233.toFinset.image (shuffle p2) = children_228.toFinset := by decide +kernel
theorem children_233ok : blocked 9 children_233.toFinset := move_block inv_2 fixed_2 children_233go children_228ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_234go : children_234.toFinset.image (shuffle p3) = children_228.toFinset := by decide +kernel
theorem children_234ok : blocked 9 children_234.toFinset := move_block inv_3 fixed_3 children_234go children_228ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_235go : children_235.toFinset.image (shuffle p2) = children_230.toFinset := by decide +kernel
theorem children_235ok : blocked 9 children_235.toFinset := move_block inv_2 fixed_2 children_235go children_230ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_236go : children_236.toFinset.image (shuffle p2) = children_231.toFinset := by decide +kernel
theorem children_236ok : blocked 9 children_236.toFinset := move_block inv_2 fixed_2 children_236go children_231ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_237ok : blocked 9 children_237.toFinset := literal_block 9 children_237 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xffff0000000000ff3f3f3f3f3f3f3f3f3f, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_238ok : blocked 9 children_238.toFinset := literal_block 9 children_238 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_239ok : blocked 9 children_239.toFinset := literal_block 9 children_239 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_240go : children_240.toFinset.image (shuffle p1) = children_239.toFinset := by decide +kernel
theorem children_240ok : blocked 9 children_240.toFinset := move_block inv_1 fixed_1 children_240go children_239ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_241ok : blocked 9 children_241.toFinset := literal_block 9 children_241 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00ffffffffffffffffff, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_242ok : blocked 9 children_242.toFinset := literal_block 9 children_242 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_243ok : blocked 9 children_243.toFinset := literal_block 9 children_243 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_244go : children_244.toFinset.image (shuffle p2) = children_243.toFinset := by decide +kernel
theorem children_244ok : blocked 9 children_244.toFinset := move_block inv_2 fixed_2 children_244go children_243ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_245ok : blocked 9 children_245.toFinset := literal_block 9 children_245 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_246go : children_246.toFinset.image (shuffle p2) = children_245.toFinset := by decide +kernel
theorem children_246ok : blocked 9 children_246.toFinset := move_block inv_2 fixed_2 children_246go children_245ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_247ok : blocked 9 children_247.toFinset := literal_block 9 children_247 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_248ok : blocked 9 children_248.toFinset := literal_block 9 children_248 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_249go : children_249.toFinset.image (shuffle p1) = children_248.toFinset := by decide +kernel
theorem children_249ok : blocked 9 children_249.toFinset := move_block inv_1 fixed_1 children_249go children_248ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_250ok : blocked 9 children_250.toFinset := literal_block 9 children_250 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffff00ff00cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_251ok : blocked 9 children_251.toFinset := literal_block 9 children_251 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_252go : children_252.toFinset.image (shuffle p4) = children_156.toFinset := by decide +kernel
theorem children_252ok : blocked 9 children_252.toFinset := move_block inv_4 fixed_4 children_252go children_156ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_253ok : blocked 9 children_253.toFinset := literal_block 9 children_253 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_254ok : blocked 9 children_254.toFinset := literal_block 9 children_254 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_255ok : blocked 9 children_255.toFinset := literal_block 9 children_255 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_256ok : blocked 9 children_256.toFinset := literal_block 9 children_256 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffff00ffff008f8f8f8f8f8f8f8f8f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_257ok : blocked 9 children_257.toFinset := literal_block 9 children_257 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xffffffffff00cfcfcfcfcfcfcfcfcf, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_258go : children_258.toFinset.image (shuffle p4) = children_197.toFinset := by decide +kernel
theorem children_258ok : blocked 9 children_258.toFinset := move_block inv_4 fixed_4 children_258go children_197ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_259ok : blocked 9 children_259.toFinset := literal_block 9 children_259 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff00ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_260ok : blocked 9 children_260.toFinset := literal_block 9 children_260 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff0000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_261ok : blocked 9 children_261.toFinset := literal_block 9 children_261 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_262ok : blocked 9 children_262.toFinset := literal_block 9 children_262 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ff0000ffff9d9d9d9d9d9d9d9d9d, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_263ok : blocked 9 children_263.toFinset := literal_block 9 children_263 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00ffff00ffffdfdfdfdfdfdfdfdfdf, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_264ok : blocked 9 children_264.toFinset := literal_block 9 children_264 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xffff0000ff00ff1f1f1f1f1f1f1f1f1f, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_265go : children_265.toFinset.image (shuffle p5) = children_197.toFinset := by decide +kernel
theorem children_265ok : blocked 9 children_265.toFinset := move_block inv_5 fixed_5 children_265go children_197ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_266go : children_266.toFinset.image (shuffle p2) = children_259.toFinset := by decide +kernel
theorem children_266ok : blocked 9 children_266.toFinset := move_block inv_2 fixed_2 children_266go children_259ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_267go : children_267.toFinset.image (shuffle p2) = children_260.toFinset := by decide +kernel
theorem children_267ok : blocked 9 children_267.toFinset := move_block inv_2 fixed_2 children_267go children_260ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_268go : children_268.toFinset.image (shuffle p2) = children_261.toFinset := by decide +kernel
theorem children_268ok : blocked 9 children_268.toFinset := move_block inv_2 fixed_2 children_268go children_261ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_269go : children_269.toFinset.image (shuffle p2) = children_262.toFinset := by decide +kernel
theorem children_269ok : blocked 9 children_269.toFinset := move_block inv_2 fixed_2 children_269go children_262ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_270go : children_270.toFinset.image (shuffle p2) = children_263.toFinset := by decide +kernel
theorem children_270ok : blocked 9 children_270.toFinset := move_block inv_2 fixed_2 children_270go children_263ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_271go : children_271.toFinset.image (shuffle p2) = children_264.toFinset := by decide +kernel
theorem children_271ok : blocked 9 children_271.toFinset := move_block inv_2 fixed_2 children_271go children_264ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_272go : children_272.toFinset.image (shuffle p4) = children_245.toFinset := by decide +kernel
theorem children_272ok : blocked 9 children_272.toFinset := move_block inv_4 fixed_4 children_272go children_245ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_273ok : blocked 9 children_273.toFinset := literal_block 9 children_273 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_274ok : blocked 9 children_274.toFinset := literal_block 9 children_274 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000404040404040404040, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_275ok : blocked 9 children_275.toFinset := literal_block 9 children_275 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000404040404040404040, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_276ok : blocked 9 children_276.toFinset := literal_block 9 children_276 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_277ok : blocked 9 children_277.toFinset := literal_block 9 children_277 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_278ok : blocked 9 children_278.toFinset := literal_block 9 children_278 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff000000ffffffff00ffffffffffffffffff, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_279ok : blocked 9 children_279.toFinset := literal_block 9 children_279 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_280ok : blocked 9 children_280.toFinset := literal_block 9 children_280 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff0000ffffffffff007f7f7f7f7f7f7f7f7f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_281ok : blocked 9 children_281.toFinset := literal_block 9 children_281 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_282ok : blocked 9 children_282.toFinset := literal_block 9 children_282 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xff00ff00ffffffffff777777777777777777, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_283go : children_283.toFinset.image (shuffle p2) = children_281.toFinset := by decide +kernel
theorem children_283ok : blocked 9 children_283.toFinset := move_block inv_2 fixed_2 children_283go children_281ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_284go : children_284.toFinset.image (shuffle p2) = children_282.toFinset := by decide +kernel
theorem children_284ok : blocked 9 children_284.toFinset := move_block inv_2 fixed_2 children_284go children_282ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_285ok : blocked 9 children_285.toFinset := literal_block 9 children_285 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffd5d5d5d5d5d5d5d5d5] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_286go : children_286.toFinset.image (shuffle p2) = children_285.toFinset := by decide +kernel
theorem children_286ok : blocked 9 children_286.toFinset := move_block inv_2 fixed_2 children_286go children_285ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_287ok : blocked 9 children_287.toFinset := literal_block 9 children_287 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_288ok : blocked 9 children_288.toFinset := literal_block 9 children_288 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_289ok : blocked 9 children_289.toFinset := literal_block 9 children_289 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffff0000ff00cccccccccccccccccc] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_290ok : blocked 9 children_290.toFinset := literal_block 9 children_290 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_291ok : blocked 9 children_291.toFinset := literal_block 9 children_291 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffffff00f3f3f3f3f3f3f3f3f3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_292ok : blocked 9 children_292.toFinset := literal_block 9 children_292 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00ffffffffffffffffff, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_293ok : blocked 9 children_293.toFinset := literal_block 9 children_293 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffffff007f7f7f7f7f7f7f7f7f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_294ok : blocked 9 children_294.toFinset := literal_block 9 children_294 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffffffff777777777777777777, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_295go : children_295.toFinset.image (shuffle p2) = children_294.toFinset := by decide +kernel
theorem children_295ok : blocked 9 children_295.toFinset := move_block inv_2 fixed_2 children_295go children_294ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_296ok : blocked 9 children_296.toFinset := literal_block 9 children_296 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_297ok : blocked 9 children_297.toFinset := literal_block 9 children_297 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_298ok : blocked 9 children_298.toFinset := literal_block 9 children_298 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_299ok : blocked 9 children_299.toFinset := literal_block 9 children_299 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffff00ff00cfcfcfcfcfcfcfcfcf] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_300ok : blocked 9 children_300.toFinset := literal_block 9 children_300 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffffff00f3f3f3f3f3f3f3f3f3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_301ok : blocked 9 children_301.toFinset := literal_block 9 children_301 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00000000ffc0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_302ok : blocked 9 children_302.toFinset := literal_block 9 children_302 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000ff0000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_303ok : blocked 9 children_303.toFinset := literal_block 9 children_303 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff00ff000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_304ok : blocked 9 children_304.toFinset := literal_block 9 children_304 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff00ff303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_305ok : blocked 9 children_305.toFinset := literal_block 9 children_305 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffffff00737373737373737373, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_306ok : blocked 9 children_306.toFinset := literal_block 9 children_306 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff00000000ff00ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_307ok : blocked 9 children_307.toFinset := literal_block 9 children_307 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000ff0000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_308go : children_308.toFinset.image (shuffle p2) = children_306.toFinset := by decide +kernel
theorem children_308ok : blocked 9 children_308.toFinset := move_block inv_2 fixed_2 children_308go children_306ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_309go : children_309.toFinset.image (shuffle p2) = children_307.toFinset := by decide +kernel
theorem children_309ok : blocked 9 children_309.toFinset := move_block inv_2 fixed_2 children_309go children_307ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_310ok : blocked 9 children_310.toFinset := literal_block 9 children_310 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00ff0f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_311ok : blocked 9 children_311.toFinset := literal_block 9 children_311 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff00ffff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_312ok : blocked 9 children_312.toFinset := literal_block 9 children_312 [0xff00ff00434343434343434343, 0xff0000ffff8c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_313ok : blocked 9 children_313.toFinset := literal_block 9 children_313 [0xff00ff00434343434343434343, 0xff00ffff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_314ok : blocked 9 children_314.toFinset := literal_block 9 children_314 [0xff00ff00434343434343434343, 0xffff00ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_315ok : blocked 9 children_315.toFinset := literal_block 9 children_315 [0xff00ff00434343434343434343, 0xffff00ff00cfcfcfcfcfcfcfcfcf, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00bcbcbcbcbcbcbcbcbc, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_316go : children_316.toFinset.image (shuffle p1) = children_312.toFinset := by decide +kernel
theorem children_316ok : blocked 9 children_316.toFinset := move_block inv_1 fixed_1 children_316go children_312ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_317go : children_317.toFinset.image (shuffle p1) = children_313.toFinset := by decide +kernel
theorem children_317ok : blocked 9 children_317.toFinset := move_block inv_1 fixed_1 children_317go children_313ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_318go : children_318.toFinset.image (shuffle p1) = children_315.toFinset := by decide +kernel
theorem children_318ok : blocked 9 children_318.toFinset := move_block inv_1 fixed_1 children_318go children_315ok
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_319ok : blocked 9 children_319.toFinset := literal_block 9 children_319 [0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem children_320ok : blocked 9 children_320.toFinset := literal_block 9 children_320 [0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff000000ffffffff00737373737373737373, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffff00ff00ff00c3c3c3c3c3c3c3c3c3] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b0 : blocked 10 bank0.toFinset := literal_block 10 bank0 [0x10101010101010101, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b2 : blocked 10 bank2.toFinset := literal_block 10 bank2 [0x30303030303030303, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b8 : blocked 10 bank8.toFinset := literal_block 10 bank8 [0x101010101010101010, 0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b12 : blocked 10 bank12.toFinset := by
  apply block_by_children 9 bank12 (by decide +kernel)
  · intro g _ e
    have bad := congrArg List.length e
    simp [bank12] at bad
  · intro c hc hn
    have mem := List.all_eq_true.mp children_12Atlascovers _ hc
    simp only [decide_eq_true hn,Bool.not_true,Bool.false_or,List.contains_iff_mem] at mem
    simp only [children_12Atlas,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]
      exact children_0ok
    · rw [h]
      exact children_3ok
    · rw [h]
      exact children_4ok
    · rw [h]
      exact children_9ok
    · rw [h]
      exact children_14ok
    · rw [h]
      exact children_19ok
    · rw [h]
      exact children_24ok
    · rw [h]
      exact children_30ok
    · rw [h]
      exact children_35ok
    · rw [h]
      exact children_41ok
    · rw [h]
      exact children_48ok
    · rw [h]
      exact children_55ok
    · rw [h]
      exact children_62ok
    · rw [h]
      exact children_67ok
    · rw [h]
      exact children_74ok
    · rw [h]
      exact children_75ok
    · rw [h]
      exact children_76ok
    · rw [h]
      exact children_77ok
    · rw [h]
      exact children_78ok
    · rw [h]
      exact children_79ok
    · rw [h]
      exact children_80ok
    · rw [h]
      exact children_81ok
    · rw [h]
      exact children_82ok
    · rw [h]
      exact children_83ok
    · rw [h]
      exact children_84ok
    · rw [h]
      exact children_85ok
    · rw [h]
      exact children_86ok
    · rw [h]
      exact children_87ok
    · rw [h]
      exact children_88ok
    · rw [h]
      exact children_89ok
    · rw [h]
      exact children_90ok
    · rw [h]
      exact children_91ok
    · rw [h]
      exact children_92ok
    · rw [h]
      exact children_93ok
    · rw [h]
      exact children_94ok
    · rw [h]
      exact children_95ok
    · rw [h]
      exact children_96ok
    · rw [h]
      exact children_97ok
    · rw [h]
      exact children_98ok
    · rw [h]
      exact children_99ok
    · rw [h]
      exact children_100ok
    · rw [h]
      exact children_101ok
    · rw [h]
      exact children_102ok
    · rw [h]
      exact children_103ok
    · rw [h]
      exact children_104ok
    · rw [h]
      exact children_105ok
    · rw [h]
      exact children_106ok
    · rw [h]
      exact children_107ok
    · rw [h]
      exact children_108ok
    · rw [h]
      exact children_109ok
    · rw [h]
      exact children_110ok
    · rw [h]
      exact children_111ok
    · rw [h]
      exact children_112ok
    · rw [h]
      exact children_113ok
    · rw [h]
      exact children_114ok
    · rw [h]
      exact children_115ok
    · rw [h]
      exact children_116ok
    · rw [h]
      exact children_117ok
    · rw [h]
      exact children_118ok
    · rw [h]
      exact children_119ok
    · rw [h]
      exact children_120ok
    · rw [h]
      exact children_121ok
    · rw [h]
      exact children_210ok
    · rw [h]
      exact children_218ok
    · rw [h]
      exact children_253ok
    · rw [h]
      exact children_276ok
    · rw [h]
      exact children_296ok
    · rw [h]
      exact children_301ok
    · rw [h]
      exact children_304ok
    · rw [h]
      exact children_310ok
    · rw [h]
      exact children_312ok
    · rw [h]
      exact children_316ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b14 : blocked 10 bank14.toFinset := by
  apply block_by_children 9 bank14 (by decide +kernel)
  · intro g _ e
    have bad := congrArg List.length e
    simp [bank14] at bad
  · intro c hc hn
    have mem := List.all_eq_true.mp children_14Atlascovers _ hc
    simp only [decide_eq_true hn,Bool.not_true,Bool.false_or,List.contains_iff_mem] at mem
    simp only [children_14Atlas,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]
      exact children_1ok
    · rw [h]
      exact children_3ok
    · rw [h]
      exact children_5ok
    · rw [h]
      exact children_10ok
    · rw [h]
      exact children_15ok
    · rw [h]
      exact children_20ok
    · rw [h]
      exact children_25ok
    · rw [h]
      exact children_31ok
    · rw [h]
      exact children_36ok
    · rw [h]
      exact children_42ok
    · rw [h]
      exact children_49ok
    · rw [h]
      exact children_56ok
    · rw [h]
      exact children_63ok
    · rw [h]
      exact children_68ok
    · rw [h]
      exact children_75ok
    · rw [h]
      exact children_122ok
    · rw [h]
      exact children_130ok
    · rw [h]
      exact children_131ok
    · rw [h]
      exact children_132ok
    · rw [h]
      exact children_133ok
    · rw [h]
      exact children_134ok
    · rw [h]
      exact children_135ok
    · rw [h]
      exact children_136ok
    · rw [h]
      exact children_137ok
    · rw [h]
      exact children_138ok
    · rw [h]
      exact children_139ok
    · rw [h]
      exact children_140ok
    · rw [h]
      exact children_141ok
    · rw [h]
      exact children_142ok
    · rw [h]
      exact children_143ok
    · rw [h]
      exact children_144ok
    · rw [h]
      exact children_145ok
    · rw [h]
      exact children_146ok
    · rw [h]
      exact children_147ok
    · rw [h]
      exact children_148ok
    · rw [h]
      exact children_149ok
    · rw [h]
      exact children_150ok
    · rw [h]
      exact children_151ok
    · rw [h]
      exact children_152ok
    · rw [h]
      exact children_153ok
    · rw [h]
      exact children_154ok
    · rw [h]
      exact children_155ok
    · rw [h]
      exact children_156ok
    · rw [h]
      exact children_157ok
    · rw [h]
      exact children_158ok
    · rw [h]
      exact children_159ok
    · rw [h]
      exact children_160ok
    · rw [h]
      exact children_161ok
    · rw [h]
      exact children_162ok
    · rw [h]
      exact children_163ok
    · rw [h]
      exact children_164ok
    · rw [h]
      exact children_165ok
    · rw [h]
      exact children_166ok
    · rw [h]
      exact children_167ok
    · rw [h]
      exact children_168ok
    · rw [h]
      exact children_169ok
    · rw [h]
      exact children_170ok
    · rw [h]
      exact children_211ok
    · rw [h]
      exact children_219ok
    · rw [h]
      exact children_259ok
    · rw [h]
      exact children_266ok
    · rw [h]
      exact children_297ok
    · rw [h]
      exact children_302ok
    · rw [h]
      exact children_306ok
    · rw [h]
      exact children_308ok
    · rw [h]
      exact children_313ok
    · rw [h]
      exact children_317ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b15 : blocked 10 bank15.toFinset := by
  apply block_by_children 9 bank15 (by decide +kernel)
  · intro g _ e
    have bad := congrArg List.length e
    simp [bank15] at bad
  · intro c hc hn
    have mem := List.all_eq_true.mp children_15Atlascovers _ hc
    simp only [decide_eq_true hn,Bool.not_true,Bool.false_or,List.contains_iff_mem] at mem
    simp only [children_15Atlas,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]
      exact children_2ok
    · rw [h]
      exact children_3ok
    · rw [h]
      exact children_6ok
    · rw [h]
      exact children_11ok
    · rw [h]
      exact children_16ok
    · rw [h]
      exact children_21ok
    · rw [h]
      exact children_26ok
    · rw [h]
      exact children_32ok
    · rw [h]
      exact children_37ok
    · rw [h]
      exact children_43ok
    · rw [h]
      exact children_50ok
    · rw [h]
      exact children_57ok
    · rw [h]
      exact children_64ok
    · rw [h]
      exact children_69ok
    · rw [h]
      exact children_76ok
    · rw [h]
      exact children_123ok
    · rw [h]
      exact children_124ok
    · rw [h]
      exact children_130ok
    · rw [h]
      exact children_173ok
    · rw [h]
      exact children_174ok
    · rw [h]
      exact children_175ok
    · rw [h]
      exact children_176ok
    · rw [h]
      exact children_177ok
    · rw [h]
      exact children_178ok
    · rw [h]
      exact children_179ok
    · rw [h]
      exact children_180ok
    · rw [h]
      exact children_181ok
    · rw [h]
      exact children_182ok
    · rw [h]
      exact children_183ok
    · rw [h]
      exact children_184ok
    · rw [h]
      exact children_185ok
    · rw [h]
      exact children_186ok
    · rw [h]
      exact children_187ok
    · rw [h]
      exact children_188ok
    · rw [h]
      exact children_189ok
    · rw [h]
      exact children_190ok
    · rw [h]
      exact children_191ok
    · rw [h]
      exact children_192ok
    · rw [h]
      exact children_193ok
    · rw [h]
      exact children_194ok
    · rw [h]
      exact children_195ok
    · rw [h]
      exact children_196ok
    · rw [h]
      exact children_197ok
    · rw [h]
      exact children_198ok
    · rw [h]
      exact children_199ok
    · rw [h]
      exact children_200ok
    · rw [h]
      exact children_201ok
    · rw [h]
      exact children_202ok
    · rw [h]
      exact children_203ok
    · rw [h]
      exact children_204ok
    · rw [h]
      exact children_205ok
    · rw [h]
      exact children_206ok
    · rw [h]
      exact children_207ok
    · rw [h]
      exact children_208ok
    · rw [h]
      exact children_209ok
    · rw [h]
      exact children_222ok
    · rw [h]
      exact children_254ok
    · rw [h]
      exact children_260ok
    · rw [h]
      exact children_267ok
    · rw [h]
      exact children_298ok
    · rw [h]
      exact children_303ok
    · rw [h]
      exact children_307ok
    · rw [h]
      exact children_309ok
    · rw [h]
      exact children_311ok
    · rw [h]
      exact children_314ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b17 : blocked 10 bank17.toFinset := by
  apply block_by_children 9 bank17 (by decide +kernel)
  · intro g _ e
    have bad := congrArg List.length e
    simp [bank17] at bad
  · intro c hc hn
    have mem := List.all_eq_true.mp children_17Atlascovers _ hc
    simp only [decide_eq_true hn,Bool.not_true,Bool.false_or,List.contains_iff_mem] at mem
    simp only [children_17Atlas,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]
      exact children_7ok
    · rw [h]
      exact children_12ok
    · rw [h]
      exact children_17ok
    · rw [h]
      exact children_22ok
    · rw [h]
      exact children_27ok
    · rw [h]
      exact children_29ok
    · rw [h]
      exact children_33ok
    · rw [h]
      exact children_38ok
    · rw [h]
      exact children_40ok
    · rw [h]
      exact children_44ok
    · rw [h]
      exact children_46ok
    · rw [h]
      exact children_47ok
    · rw [h]
      exact children_51ok
    · rw [h]
      exact children_58ok
    · rw [h]
      exact children_65ok
    · rw [h]
      exact children_70ok
    · rw [h]
      exact children_72ok
    · rw [h]
      exact children_73ok
    · rw [h]
      exact children_80ok
    · rw [h]
      exact children_125ok
    · rw [h]
      exact children_127ok
    · rw [h]
      exact children_128ok
    · rw [h]
      exact children_129ok
    · rw [h]
      exact children_134ok
    · rw [h]
      exact children_175ok
    · rw [h]
      exact children_212ok
    · rw [h]
      exact children_220ok
    · rw [h]
      exact children_221ok
    · rw [h]
      exact children_223ok
    · rw [h]
      exact children_224ok
    · rw [h]
      exact children_225ok
    · rw [h]
      exact children_226ok
    · rw [h]
      exact children_227ok
    · rw [h]
      exact children_228ok
    · rw [h]
      exact children_229ok
    · rw [h]
      exact children_230ok
    · rw [h]
      exact children_231ok
    · rw [h]
      exact children_232ok
    · rw [h]
      exact children_233ok
    · rw [h]
      exact children_234ok
    · rw [h]
      exact children_235ok
    · rw [h]
      exact children_236ok
    · rw [h]
      exact children_237ok
    · rw [h]
      exact children_238ok
    · rw [h]
      exact children_239ok
    · rw [h]
      exact children_240ok
    · rw [h]
      exact children_241ok
    · rw [h]
      exact children_242ok
    · rw [h]
      exact children_243ok
    · rw [h]
      exact children_244ok
    · rw [h]
      exact children_245ok
    · rw [h]
      exact children_246ok
    · rw [h]
      exact children_247ok
    · rw [h]
      exact children_248ok
    · rw [h]
      exact children_249ok
    · rw [h]
      exact children_250ok
    · rw [h]
      exact children_251ok
    · rw [h]
      exact children_257ok
    · rw [h]
      exact children_263ok
    · rw [h]
      exact children_270ok
    · rw [h]
      exact children_292ok
    · rw [h]
      exact children_299ok
    · rw [h]
      exact children_315ok
    · rw [h]
      exact children_318ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b19 : blocked 10 bank19.toFinset := literal_block 10 bank19 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff00ffffff004f4f4f4f4f4f4f4f4f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b22 : blocked 10 bank22.toFinset := literal_block 10 bank22 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff0000ff00ffff575757575757575757, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b30 : blocked 10 bank30.toFinset := literal_block 10 bank30 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff0000000000000000000000000000000000, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b31 : blocked 10 bank31.toFinset := by
  apply block_by_children 9 bank31 (by decide +kernel)
  · intro g _ e
    have bad := congrArg List.length e
    simp [bank31] at bad
  · intro c hc hn
    have mem := List.all_eq_true.mp children_31Atlascovers _ hc
    simp only [decide_eq_true hn,Bool.not_true,Bool.false_or,List.contains_iff_mem] at mem
    simp only [children_31Atlas,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · rw [h]
      exact children_8ok
    · rw [h]
      exact children_13ok
    · rw [h]
      exact children_18ok
    · rw [h]
      exact children_23ok
    · rw [h]
      exact children_28ok
    · rw [h]
      exact children_34ok
    · rw [h]
      exact children_39ok
    · rw [h]
      exact children_45ok
    · rw [h]
      exact children_52ok
    · rw [h]
      exact children_53ok
    · rw [h]
      exact children_54ok
    · rw [h]
      exact children_59ok
    · rw [h]
      exact children_60ok
    · rw [h]
      exact children_61ok
    · rw [h]
      exact children_66ok
    · rw [h]
      exact children_71ok
    · rw [h]
      exact children_98ok
    · rw [h]
      exact children_126ok
    · rw [h]
      exact children_151ok
    · rw [h]
      exact children_171ok
    · rw [h]
      exact children_172ok
    · rw [h]
      exact children_192ok
    · rw [h]
      exact children_209ok
    · rw [h]
      exact children_213ok
    · rw [h]
      exact children_214ok
    · rw [h]
      exact children_215ok
    · rw [h]
      exact children_216ok
    · rw [h]
      exact children_217ok
    · rw [h]
      exact children_239ok
    · rw [h]
      exact children_252ok
    · rw [h]
      exact children_255ok
    · rw [h]
      exact children_256ok
    · rw [h]
      exact children_258ok
    · rw [h]
      exact children_261ok
    · rw [h]
      exact children_262ok
    · rw [h]
      exact children_264ok
    · rw [h]
      exact children_265ok
    · rw [h]
      exact children_268ok
    · rw [h]
      exact children_269ok
    · rw [h]
      exact children_271ok
    · rw [h]
      exact children_272ok
    · rw [h]
      exact children_273ok
    · rw [h]
      exact children_274ok
    · rw [h]
      exact children_275ok
    · rw [h]
      exact children_277ok
    · rw [h]
      exact children_278ok
    · rw [h]
      exact children_279ok
    · rw [h]
      exact children_280ok
    · rw [h]
      exact children_281ok
    · rw [h]
      exact children_282ok
    · rw [h]
      exact children_283ok
    · rw [h]
      exact children_284ok
    · rw [h]
      exact children_285ok
    · rw [h]
      exact children_286ok
    · rw [h]
      exact children_287ok
    · rw [h]
      exact children_288ok
    · rw [h]
      exact children_289ok
    · rw [h]
      exact children_290ok
    · rw [h]
      exact children_291ok
    · rw [h]
      exact children_292ok
    · rw [h]
      exact children_293ok
    · rw [h]
      exact children_294ok
    · rw [h]
      exact children_295ok
    · rw [h]
      exact children_300ok
    · rw [h]
      exact children_305ok
    · rw [h]
      exact children_318ok
    · rw [h]
      exact children_319ok
    · rw [h]
      exact children_320ok

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b33 : blocked 10 bank33.toFinset := literal_block 10 bank33 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff0000ffffffff00003f3f3f3f3f3f3f3f3f, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b34 : blocked 10 bank34.toFinset := literal_block 10 bank34 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xff00ff00ffffff00ff353535353535353535, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem b41 : blocked 10 bank41.toFinset := literal_block 10 bank41 [0xff00ff00434343434343434343, 0xff0000ff008c8c8c8c8c8c8c8c8c, 0xff0000ff00000f0f0f0f0f0f0f0f0f, 0xff0000000000ff151515151515151515, 0xff000000000000ff2a2a2a2a2a2a2a2a2a, 0xff000000ffffff0000303030303030303030, 0xffffffff0000000000c0c0c0c0c0c0c0c0c0, 0xffffffffffffff0000f0f0f0f0f0f0f0f0f0] (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_1 : bank1.toFinset.image (shuffle p2) = bank0.toFinset := by decide +kernel
theorem b1 : blocked 10 bank1.toFinset := move_block inv_2 fixed_2 transfer_1 b0
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_3 : bank3.toFinset.image (shuffle p1) = bank0.toFinset := by decide +kernel
theorem b3 : blocked 10 bank3.toFinset := move_block inv_1 fixed_1 transfer_3 b0
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_4 : bank4.toFinset.image (shuffle p4) = bank2.toFinset := by decide +kernel
theorem b4 : blocked 10 bank4.toFinset := move_block inv_4 fixed_4 transfer_4 b2
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_5 : bank5.toFinset.image (shuffle p3) = bank0.toFinset := by decide +kernel
theorem b5 : blocked 10 bank5.toFinset := move_block inv_3 fixed_3 transfer_5 b0
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_6 : bank6.toFinset.image (shuffle p5) = bank2.toFinset := by decide +kernel
theorem b6 : blocked 10 bank6.toFinset := move_block inv_5 fixed_5 transfer_6 b2
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_7 : bank7.toFinset.image (shuffle p1) = bank2.toFinset := by decide +kernel
theorem b7 : blocked 10 bank7.toFinset := move_block inv_1 fixed_1 transfer_7 b2
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_9 : bank9.toFinset.image (shuffle p2) = bank8.toFinset := by decide +kernel
theorem b9 : blocked 10 bank9.toFinset := move_block inv_2 fixed_2 transfer_9 b8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_10 : bank10.toFinset.image (shuffle p4) = bank8.toFinset := by decide +kernel
theorem b10 : blocked 10 bank10.toFinset := move_block inv_4 fixed_4 transfer_10 b8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_11 : bank11.toFinset.image (shuffle p6) = bank8.toFinset := by decide +kernel
theorem b11 : blocked 10 bank11.toFinset := move_block inv_6 fixed_6 transfer_11 b8
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_13 : bank13.toFinset.image (shuffle p4) = bank12.toFinset := by decide +kernel
theorem b13 : blocked 10 bank13.toFinset := move_block inv_4 fixed_4 transfer_13 b12
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_16 : bank16.toFinset.image (shuffle p1) = bank15.toFinset := by decide +kernel
theorem b16 : blocked 10 bank16.toFinset := move_block inv_1 fixed_1 transfer_16 b15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_18 : bank18.toFinset.image (shuffle p4) = bank14.toFinset := by decide +kernel
theorem b18 : blocked 10 bank18.toFinset := move_block inv_4 fixed_4 transfer_18 b14
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_20 : bank20.toFinset.image (shuffle p1) = bank19.toFinset := by decide +kernel
theorem b20 : blocked 10 bank20.toFinset := move_block inv_1 fixed_1 transfer_20 b19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_21 : bank21.toFinset.image (shuffle p4) = bank15.toFinset := by decide +kernel
theorem b21 : blocked 10 bank21.toFinset := move_block inv_4 fixed_4 transfer_21 b15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_23 : bank23.toFinset.image (shuffle p1) = bank22.toFinset := by decide +kernel
theorem b23 : blocked 10 bank23.toFinset := move_block inv_1 fixed_1 transfer_23 b22
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_24 : bank24.toFinset.image (shuffle p4) = bank19.toFinset := by decide +kernel
theorem b24 : blocked 10 bank24.toFinset := move_block inv_4 fixed_4 transfer_24 b19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_25 : bank25.toFinset.image (shuffle p5) = bank15.toFinset := by decide +kernel
theorem b25 : blocked 10 bank25.toFinset := move_block inv_5 fixed_5 transfer_25 b15
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_26 : bank26.toFinset.image (shuffle p2) = bank22.toFinset := by decide +kernel
theorem b26 : blocked 10 bank26.toFinset := move_block inv_2 fixed_2 transfer_26 b22
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_27 : bank27.toFinset.image (shuffle p3) = bank22.toFinset := by decide +kernel
theorem b27 : blocked 10 bank27.toFinset := move_block inv_3 fixed_3 transfer_27 b22
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_28 : bank28.toFinset.image (shuffle p5) = bank19.toFinset := by decide +kernel
theorem b28 : blocked 10 bank28.toFinset := move_block inv_5 fixed_5 transfer_28 b19
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_29 : bank29.toFinset.image (shuffle p4) = bank17.toFinset := by decide +kernel
theorem b29 : blocked 10 bank29.toFinset := move_block inv_4 fixed_4 transfer_29 b17
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_32 : bank32.toFinset.image (shuffle p1) = bank31.toFinset := by decide +kernel
theorem b32 : blocked 10 bank32.toFinset := move_block inv_1 fixed_1 transfer_32 b31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_35 : bank35.toFinset.image (shuffle p2) = bank34.toFinset := by decide +kernel
theorem b35 : blocked 10 bank35.toFinset := move_block inv_2 fixed_2 transfer_35 b34
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_36 : bank36.toFinset.image (shuffle p4) = bank31.toFinset := by decide +kernel
theorem b36 : blocked 10 bank36.toFinset := move_block inv_4 fixed_4 transfer_36 b31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_37 : bank37.toFinset.image (shuffle p5) = bank31.toFinset := by decide +kernel
theorem b37 : blocked 10 bank37.toFinset := move_block inv_5 fixed_5 transfer_37 b31
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_38 : bank38.toFinset.image (shuffle p4) = bank33.toFinset := by decide +kernel
theorem b38 : blocked 10 bank38.toFinset := move_block inv_4 fixed_4 transfer_38 b33
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_39 : bank39.toFinset.image (shuffle p4) = bank34.toFinset := by decide +kernel
theorem b39 : blocked 10 bank39.toFinset := move_block inv_4 fixed_4 transfer_39 b34
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem transfer_40 : bank40.toFinset.image (shuffle p6) = bank34.toFinset := by decide +kernel
theorem b40 : blocked 10 bank40.toFinset := move_block inv_6 fixed_6 transfer_40 b34
def atlas : List (List W) := [bank0, bank1, bank2, bank3, bank4, bank5, bank6, bank7, bank8, bank9, bank10, bank11, bank12, bank13, bank14, bank15, bank16, bank17, bank18, bank19, bank20, bank21, bank22, bank23, bank24, bank25, bank26, bank27, bank28, bank29, bank30, bank31, bank32, bank33, bank34, bank35, bank36, bank37, bank38, bank39, bank40, bank41]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cover : (allKids 10 (inputs.map BitVec.toNat)).all (fun c => atlas.contains (unpack c)) = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem atlas_block (c : List W) (hc : c ∈ atlas) : blocked 10 c.toFinset := by
  simp only [atlas,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41
theorem orbit_refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : ∀ c, c ∈ allKids m (inputs.map BitVec.toNat) → blocked m (unpack c).toFinset) :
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
  · have hh := hk _ (List.mem_flatMap.mpr ⟨_,hroot,hmem⟩)
    rw [unpack_eq] at hh
    have eq : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ (isortW_perm cW)
    rw [eq] at hh
    exact hh _ hg hcl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem rootZero : (rootsN 11 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide +kernel
theorem allBlocked (c : List Nat) (hc : c ∈ allKids 10 (inputs.map BitVec.toNat)) : blocked 10 (unpack c).toFinset := by
  apply atlas_block
  simpa using List.all_eq_true.mp cover _ hc
theorem monoLower (C : Circuit) (hm : Monotone2 C)
   (hr : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = full x) : 12 ≤ C.size := by
  by_contra! small
  have b := get_build C hm hr
  have lift {a b : ℕ} (le : a ≤ b) (h0 : build basicOps goal a inputs.toFinset) :
      build basicOps goal b inputs.toFinset := by
    induction le with
    | refl => exact h0
    | step _ ih => exact Or.inl ih
  have le : C.gates.length ≤ 11 := by change C.size ≤ 11; omega
  exact orbit_refute 10 inputs inputs_nodup rootZero allBlocked goal rfl (lift le b)
end PEqualNP.Outside.V_meta_103323__k12.Positive
namespace PEqualNP.Outside.V_meta_103323__k12
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wit : Circuit := ⟨[⟨.or,[2,6]⟩, ⟨.and,[7,1]⟩, ⟨.or,[4,5]⟩, ⟨.and,[9,3]⟩, ⟨.or,[4,6]⟩, ⟨.or,[11,0]⟩, ⟨.and,[12,5]⟩, ⟨.or,[0,2]⟩, ⟨.and,[14,6]⟩, ⟨.or,[13,15]⟩, ⟨.or,[10,16]⟩, ⟨.or,[8,17]⟩],18⟩
theorem upper : HasCircuitSize 7 Signs.targetFun 12 := by
  refine ⟨wit,?_,by decide +kernel,by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [wit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
theorem lower (s : ℕ) (h : HasCircuitSize 7 Signs.targetFun s) : 12 ≤ s := by
  obtain ⟨C,fit,sz,rep⟩ := h
  by_cases hn : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g,hg,op⟩ := hn
    have lo := Signs.bound_from_impossible 10 Signs.no_short C.gates C.output fit rep
    have small : Signs.binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := Signs.isBinary) (l := C.gates)).mpr
        ⟨g,hg,by simp [Signs.isBinary,op]⟩
    omega
  · have hm : Monotone2 C := by
      intro g hg
      refine ⟨?_,(fit g hg).2⟩
      rcases (fit g hg).1 with a|b|c
      · exact Or.inl a
      · exact Or.inr b
      · exact (hn ⟨g,hg,c⟩).elim
    have eq : ∀ x : Fin 7 → Bool, Signs.targetFun x = Positive.full x := by decide +kernel
    exact (Positive.monoLower C hm (fun x => (rep x).trans (eq x))).trans sz
end PEqualNP.Outside.V_meta_103323__k12
open PEqualNP.Outside.V_meta_103323__k12 in
theorem PEqualNP.Outside.V_meta_103323__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937249796741765769040281792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937249796741765769040281792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  exact ⟨upper,lower⟩
