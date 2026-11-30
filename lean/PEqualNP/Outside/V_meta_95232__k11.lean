import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95232__k11
namespace Small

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

abbrev W := BitVec 220

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 110 := ((x >>> 110) ^^^ x).setWidth 110
def cuts (ws : List W) : BitVec 110 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 110) ++ (0 : BitVec 110)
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

def differs (i : Fin 110) (w : W) : Prop :=
  w.getLsbD (110+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 110) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 110+i.val < 220 := by omega
  have hi' : i.val < 220 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 110) :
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
  change (cuts ws)[j] = (BitVec.allOnes 110)[j]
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

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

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
  · change reachable av (BitVec.allOnes 220 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 220)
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

private def bit (k : Fin 220) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 220) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 220) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#220)[k.val] = false; simp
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
def inputs : List W := [0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff, 0xfffff7edfbfdfdc0000000000003ffffffffffffff]

def complementInputs : List W := inputs.map (fun w => ~~~w)

def targetFun (x : Fin 7 → Bool) : Bool :=
  Nat.testBit 0x3570757035757570357077733777777 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 8000 in
theorem sample_rows : ∀ j : Fin 220,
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
  have evaluate (k : Fin 220) :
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

def rootTest (next : ℕ → List W → Bool) := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 10) && (cuts ws == -1) && next (10-ws.length) ws

set_option maxRecDepth 32000 in
theorem rootOnly (next : ℕ → List W → Bool) : rootTest next = next 3 inputs := by
  change (next 3 inputs || false) = next 3 inputs
  exact Bool.or_false _

def job (i : Nat) : Bool :=
  match (pairs inputs)[i]? with
  | some (a,b,r) => dispatch 3 (optimized 8) a b r
  | none => false

def oneOp (a b : W) (r : List W) (w : W) : Bool :=
  let ex := 3
  let cov := sep w ||| cuts r
  ((cov == -1) && optimized 8 ex (w :: r)) ||
    ((ex != 0) && (((cov ||| sep a == -1) && optimized 8 (ex-1) (w :: a :: r)) ||
                    ((cov ||| sep b == -1) && optimized 8 (ex-1) (w :: b :: r)))) ||
    ((ex ≥ 2) && (cov ||| sep a ||| sep b == -1) && optimized 8 (ex-2) (w :: a :: b :: r))

def subJob (i j : Nat) : Bool :=
  match (pairs inputs)[i]? with
  | some (a,b,r) => match (ops a b)[j]? with
    | some w => oneOp a b r w
    | none => false
  | none => false

theorem joinJobs (i : Nat) (ok : ∀ j : Fin 4, subJob i j = false) : job i = false := by
  unfold job
  cases hp : (pairs inputs)[i]? with
  | none => rfl
  | some e =>
    obtain ⟨a,b,r⟩ := e
    change (ops a b).any (oneOp a b r) = false
    apply List.any_eq_false.mpr
    intro w hw
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hw
    have hj' : j < 4 := hj
    have h := ok ⟨j,hj'⟩
    change subJob i j = false at h
    unfold subJob at h
    rw [hp] at h
    change (match (ops a b)[j]? with | some u => oneOp a b r u | none => false) = false at h
    rw [List.getElem?_eq_getElem hj,eq] at h
    exact fun ht => Bool.noConfusion (h.symm.trans ht)

def bankJob (ws : List W) (k ex i : Nat) : Bool :=
  match (pairs ws)[i]? with
  | some (a,b,r) => dispatch ex (optimized k) a b r
  | none => false

theorem bankDone (ws : List W) (k ex count : Nat)
    (stop : ((ws == [goal]) || (ws == [~~~goal])) = false)
    (length : (pairs ws).length = count)
    (parts : ∀ i : Fin count, bankJob ws k ex i.val = false) :
    optimized (k+1) ex ws = false := by
  change (((ws == [goal]) || (ws == [~~~goal])) || _) = false
  rw [stop, Bool.false_or]
  apply List.any_eq_false.mpr
  intro e he
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem he
  have h := parts ⟨i,by omega⟩
  change bankJob ws k ex i = false at h
  unfold bankJob at h
  rw [List.getElem?_eq_getElem hi,eq] at h
  rcases e with ⟨a,b,r⟩
  exact fun ht => Bool.noConfusion (h.symm.trans ht)
def oneWith (next : Nat → List W → Bool) (a b : W) (r : List W) (w : W) : Bool :=
  let ex := 3
  let cov := sep w ||| cuts r
  ((cov == -1) && next ex (w :: r)) ||
    ((ex != 0) && (((cov ||| sep a == -1) && next (ex-1) (w :: a :: r)) ||
                    ((cov ||| sep b == -1) && next (ex-1) (w :: b :: r)))) ||
    ((ex ≥ 2) && (cov ||| sep a ||| sep b == -1) && next (ex-2) (w :: a :: b :: r))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub0_0 : subJob 0 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub0_1 : subJob 0 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub0_2 : subJob 0 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub0_3 : subJob 0 3 = false := by decide +kernel

theorem done0 : job 0 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub0_0
  · exact sub0_1
  · exact sub0_2
  · exact sub0_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub1_0 : subJob 1 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub1_1 : subJob 1 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub1_2 : subJob 1 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub1_3 : subJob 1 3 = false := by decide +kernel

theorem done1 : job 1 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub1_0
  · exact sub1_1
  · exact sub1_2
  · exact sub1_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub2_0 : subJob 2 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub2_1 : subJob 2 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub2_2 : subJob 2 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub2_3 : subJob 2 3 = false := by decide +kernel

theorem done2 : job 2 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub2_0
  · exact sub2_1
  · exact sub2_2
  · exact sub2_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub3_0 : subJob 3 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub3_1 : subJob 3 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub3_2 : subJob 3 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub3_3 : subJob 3 3 = false := by decide +kernel

theorem done3 : job 3 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub3_0
  · exact sub3_1
  · exact sub3_2
  · exact sub3_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub4_0 : subJob 4 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub4_1 : subJob 4 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub4_2 : subJob 4 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub4_3 : subJob 4 3 = false := by decide +kernel

theorem done4 : job 4 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub4_0
  · exact sub4_1
  · exact sub4_2
  · exact sub4_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub5_0 : subJob 5 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub5_1 : subJob 5 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub5_2 : subJob 5 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub5_3 : subJob 5 3 = false := by decide +kernel

theorem done5 : job 5 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub5_0
  · exact sub5_1
  · exact sub5_2
  · exact sub5_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub6_0 : subJob 6 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub6_1 : subJob 6 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub6_2 : subJob 6 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub6_3 : subJob 6 3 = false := by decide +kernel

theorem done6 : job 6 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub6_0
  · exact sub6_1
  · exact sub6_2
  · exact sub6_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub7_0 : subJob 7 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub7_1 : subJob 7 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub7_2 : subJob 7 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub7_3 : subJob 7 3 = false := by decide +kernel

theorem done7 : job 7 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub7_0
  · exact sub7_1
  · exact sub7_2
  · exact sub7_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub8_0 : subJob 8 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub8_1 : subJob 8 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub8_2 : subJob 8 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub8_3 : subJob 8 3 = false := by decide +kernel

theorem done8 : job 8 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub8_0
  · exact sub8_1
  · exact sub8_2
  · exact sub8_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub9_0 : subJob 9 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub9_1 : subJob 9 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub9_2 : subJob 9 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub9_3 : subJob 9 3 = false := by decide +kernel

theorem done9 : job 9 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub9_0
  · exact sub9_1
  · exact sub9_2
  · exact sub9_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub10_0 : subJob 10 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub10_1 : subJob 10 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub10_2 : subJob 10 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub10_3 : subJob 10 3 = false := by decide +kernel

theorem done10 : job 10 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub10_0
  · exact sub10_1
  · exact sub10_2
  · exact sub10_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub11_0 : subJob 11 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub11_1 : subJob 11 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub11_2 : subJob 11 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub11_3 : subJob 11 3 = false := by decide +kernel

theorem done11 : job 11 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub11_0
  · exact sub11_1
  · exact sub11_2
  · exact sub11_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub12_0 : subJob 12 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub12_1 : subJob 12 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub12_2 : subJob 12 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub12_3 : subJob 12 3 = false := by decide +kernel

theorem done12 : job 12 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub12_0
  · exact sub12_1
  · exact sub12_2
  · exact sub12_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub13_0 : subJob 13 0 = false := by decide +kernel

def bank13_1_1 : List W := [0x50da82fffb7ff50da8076fdeebffc3ff0ffffffffc3ff01ffffffff, 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3, 0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0xfffff7edfbfdfdc0000000000003ffffffffffffff]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p0 : bankJob bank13_1_1 7 2 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p1 : bankJob bank13_1_1 7 2 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p2 : bankJob bank13_1_1 7 2 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p3 : bankJob bank13_1_1 7 2 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p4 : bankJob bank13_1_1 7 2 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p5 : bankJob bank13_1_1 7 2 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p6 : bankJob bank13_1_1 7 2 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p7 : bankJob bank13_1_1 7 2 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p8 : bankJob bank13_1_1 7 2 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p9 : bankJob bank13_1_1 7 2 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p10 : bankJob bank13_1_1 7 2 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p11 : bankJob bank13_1_1 7 2 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p12 : bankJob bank13_1_1 7 2 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p13 : bankJob bank13_1_1 7 2 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p14 : bankJob bank13_1_1 7 2 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p15 : bankJob bank13_1_1 7 2 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p16 : bankJob bank13_1_1 7 2 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p17 : bankJob bank13_1_1 7 2 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p18 : bankJob bank13_1_1 7 2 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p19 : bankJob bank13_1_1 7 2 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1p20 : bankJob bank13_1_1 7 2 20 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_1ok : optimized 8 2 bank13_1_1 = false := by
  apply bankDone bank13_1_1 7 2 21 (by decide +kernel) (by decide +kernel)
  intro h
  fin_cases h
  · exact bank13_1_1p0
  · exact bank13_1_1p1
  · exact bank13_1_1p2
  · exact bank13_1_1p3
  · exact bank13_1_1p4
  · exact bank13_1_1p5
  · exact bank13_1_1p6
  · exact bank13_1_1p7
  · exact bank13_1_1p8
  · exact bank13_1_1p9
  · exact bank13_1_1p10
  · exact bank13_1_1p11
  · exact bank13_1_1p12
  · exact bank13_1_1p13
  · exact bank13_1_1p14
  · exact bank13_1_1p15
  · exact bank13_1_1p16
  · exact bank13_1_1p17
  · exact bank13_1_1p18
  · exact bank13_1_1p19
  · exact bank13_1_1p20
def bank13_1_3 : List W := [0x50da82fffb7ff50da8076fdeebffc3ff0ffffffffc3ff01ffffffff, 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3, 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff, 0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0xfffff7edfbfdfdc0000000000003ffffffffffffff]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p0 : bankJob bank13_1_3 7 1 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p1 : bankJob bank13_1_3 7 1 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p2 : bankJob bank13_1_3 7 1 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p3 : bankJob bank13_1_3 7 1 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p4 : bankJob bank13_1_3 7 1 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p5 : bankJob bank13_1_3 7 1 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p6 : bankJob bank13_1_3 7 1 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p7 : bankJob bank13_1_3 7 1 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p8 : bankJob bank13_1_3 7 1 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p9 : bankJob bank13_1_3 7 1 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p10 : bankJob bank13_1_3 7 1 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p11 : bankJob bank13_1_3 7 1 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p12 : bankJob bank13_1_3 7 1 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p13 : bankJob bank13_1_3 7 1 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p14 : bankJob bank13_1_3 7 1 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p15 : bankJob bank13_1_3 7 1 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p16 : bankJob bank13_1_3 7 1 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p17 : bankJob bank13_1_3 7 1 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p18 : bankJob bank13_1_3 7 1 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p19 : bankJob bank13_1_3 7 1 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p20 : bankJob bank13_1_3 7 1 20 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p21 : bankJob bank13_1_3 7 1 21 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p22 : bankJob bank13_1_3 7 1 22 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p23 : bankJob bank13_1_3 7 1 23 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p24 : bankJob bank13_1_3 7 1 24 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p25 : bankJob bank13_1_3 7 1 25 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p26 : bankJob bank13_1_3 7 1 26 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3p27 : bankJob bank13_1_3 7 1 27 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank13_1_3ok : optimized 8 1 bank13_1_3 = false := by
  apply bankDone bank13_1_3 7 1 28 (by decide +kernel) (by decide +kernel)
  intro h
  fin_cases h
  · exact bank13_1_3p0
  · exact bank13_1_3p1
  · exact bank13_1_3p2
  · exact bank13_1_3p3
  · exact bank13_1_3p4
  · exact bank13_1_3p5
  · exact bank13_1_3p6
  · exact bank13_1_3p7
  · exact bank13_1_3p8
  · exact bank13_1_3p9
  · exact bank13_1_3p10
  · exact bank13_1_3p11
  · exact bank13_1_3p12
  · exact bank13_1_3p13
  · exact bank13_1_3p14
  · exact bank13_1_3p15
  · exact bank13_1_3p16
  · exact bank13_1_3p17
  · exact bank13_1_3p18
  · exact bank13_1_3p19
  · exact bank13_1_3p20
  · exact bank13_1_3p21
  · exact bank13_1_3p22
  · exact bank13_1_3p23
  · exact bank13_1_3p24
  · exact bank13_1_3p25
  · exact bank13_1_3p26
  · exact bank13_1_3p27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem layout13_1 (next : Nat → List W → Bool) : oneWith next 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff [0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0xfffff7edfbfdfdc0000000000003ffffffffffffff] 0x50da82fffb7ff50da8076fdeebffc3ff0ffffffffc3ff01ffffffff = ((false || (next 2 bank13_1_1 || false)) || next 1 bank13_1_3) := by rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub13_1 : subJob 13 1 = false := by
  change oneWith (optimized 8) 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff [0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0xfffff7edfbfdfdc0000000000003ffffffffffffff] 0x50da82fffb7ff50da8076fdeebffc3ff0ffffffffc3ff01ffffffff = false
  rw [layout13_1]
  rw [bank13_1_1ok]
  rw [bank13_1_3ok]
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub13_2 : subJob 13 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub13_3 : subJob 13 3 = false := by decide +kernel

theorem done13 : job 13 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub13_0
  · exact sub13_1
  · exact sub13_2
  · exact sub13_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub14_0 : subJob 14 0 = false := by decide +kernel

def bank14_1_1 : List W := [0x50da82a8681a5fffff7edfbfdfdfc3ff0fe1e079fffffffffffffff, 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3, 0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p0 : bankJob bank14_1_1 7 2 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p1 : bankJob bank14_1_1 7 2 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p2 : bankJob bank14_1_1 7 2 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p3 : bankJob bank14_1_1 7 2 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p4 : bankJob bank14_1_1 7 2 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p5 : bankJob bank14_1_1 7 2 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p6 : bankJob bank14_1_1 7 2 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p7 : bankJob bank14_1_1 7 2 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p8 : bankJob bank14_1_1 7 2 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p9 : bankJob bank14_1_1 7 2 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p10 : bankJob bank14_1_1 7 2 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p11 : bankJob bank14_1_1 7 2 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p12 : bankJob bank14_1_1 7 2 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p13 : bankJob bank14_1_1 7 2 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p14 : bankJob bank14_1_1 7 2 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p15 : bankJob bank14_1_1 7 2 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p16 : bankJob bank14_1_1 7 2 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p17 : bankJob bank14_1_1 7 2 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p18 : bankJob bank14_1_1 7 2 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p19 : bankJob bank14_1_1 7 2 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1p20 : bankJob bank14_1_1 7 2 20 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_1ok : optimized 8 2 bank14_1_1 = false := by
  apply bankDone bank14_1_1 7 2 21 (by decide +kernel) (by decide +kernel)
  intro h
  fin_cases h
  · exact bank14_1_1p0
  · exact bank14_1_1p1
  · exact bank14_1_1p2
  · exact bank14_1_1p3
  · exact bank14_1_1p4
  · exact bank14_1_1p5
  · exact bank14_1_1p6
  · exact bank14_1_1p7
  · exact bank14_1_1p8
  · exact bank14_1_1p9
  · exact bank14_1_1p10
  · exact bank14_1_1p11
  · exact bank14_1_1p12
  · exact bank14_1_1p13
  · exact bank14_1_1p14
  · exact bank14_1_1p15
  · exact bank14_1_1p16
  · exact bank14_1_1p17
  · exact bank14_1_1p18
  · exact bank14_1_1p19
  · exact bank14_1_1p20
def bank14_1_3 : List W := [0x50da82a8681a5fffff7edfbfdfdfc3ff0fe1e079fffffffffffffff, 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3, 0xfffff7edfbfdfdc0000000000003ffffffffffffff, 0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p0 : bankJob bank14_1_3 7 1 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p1 : bankJob bank14_1_3 7 1 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p2 : bankJob bank14_1_3 7 1 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p3 : bankJob bank14_1_3 7 1 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p4 : bankJob bank14_1_3 7 1 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p5 : bankJob bank14_1_3 7 1 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p6 : bankJob bank14_1_3 7 1 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p7 : bankJob bank14_1_3 7 1 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p8 : bankJob bank14_1_3 7 1 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p9 : bankJob bank14_1_3 7 1 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p10 : bankJob bank14_1_3 7 1 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p11 : bankJob bank14_1_3 7 1 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p12 : bankJob bank14_1_3 7 1 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p13 : bankJob bank14_1_3 7 1 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p14 : bankJob bank14_1_3 7 1 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p15 : bankJob bank14_1_3 7 1 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p16 : bankJob bank14_1_3 7 1 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p17 : bankJob bank14_1_3 7 1 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p18 : bankJob bank14_1_3 7 1 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p19 : bankJob bank14_1_3 7 1 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p20 : bankJob bank14_1_3 7 1 20 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p21 : bankJob bank14_1_3 7 1 21 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p22 : bankJob bank14_1_3 7 1 22 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p23 : bankJob bank14_1_3 7 1 23 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p24 : bankJob bank14_1_3 7 1 24 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p25 : bankJob bank14_1_3 7 1 25 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p26 : bankJob bank14_1_3 7 1 26 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3p27 : bankJob bank14_1_3 7 1 27 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem bank14_1_3ok : optimized 8 1 bank14_1_3 = false := by
  apply bankDone bank14_1_3 7 1 28 (by decide +kernel) (by decide +kernel)
  intro h
  fin_cases h
  · exact bank14_1_3p0
  · exact bank14_1_3p1
  · exact bank14_1_3p2
  · exact bank14_1_3p3
  · exact bank14_1_3p4
  · exact bank14_1_3p5
  · exact bank14_1_3p6
  · exact bank14_1_3p7
  · exact bank14_1_3p8
  · exact bank14_1_3p9
  · exact bank14_1_3p10
  · exact bank14_1_3p11
  · exact bank14_1_3p12
  · exact bank14_1_3p13
  · exact bank14_1_3p14
  · exact bank14_1_3p15
  · exact bank14_1_3p16
  · exact bank14_1_3p17
  · exact bank14_1_3p18
  · exact bank14_1_3p19
  · exact bank14_1_3p20
  · exact bank14_1_3p21
  · exact bank14_1_3p22
  · exact bank14_1_3p23
  · exact bank14_1_3p24
  · exact bank14_1_3p25
  · exact bank14_1_3p26
  · exact bank14_1_3p27
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem layout14_1 (next : Nat → List W → Bool) : oneWith next 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3 0xfffff7edfbfdfdc0000000000003ffffffffffffff [0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff] 0x50da82a8681a5fffff7edfbfdfdfc3ff0fe1e079fffffffffffffff = ((false || (next 2 bank14_1_1 || false)) || next 1 bank14_1_3) := by rfl
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub14_1 : subJob 14 1 = false := by
  change oneWith (optimized 8) 0x50da82a8681a550da806060e038fc3ff0fe1e079fc3ff01818380e3 0xfffff7edfbfdfdc0000000000003ffffffffffffff [0x3a8c681d46d003a8c6083b098600ff39f87f9fe70ff39c30ee371d2, 0xa3214d5190e4aa3214e9b0603423ccc737e6639afccc73eff9c8f2d, 0x5701782b801f05701d600f6007c3fc0fe1fe007c3fc0ff807f801f, 0x7ff8005aff0007fbe00017dfc003ffe001fffc003fff80007fff, 0x7ffb7ff00000016fdeebfc000001ffffffc0000007fffffff] 0x50da82a8681a5fffff7edfbfdfdfc3ff0fe1e079fffffffffffffff = false
  rw [layout14_1]
  rw [bank14_1_1ok]
  rw [bank14_1_3ok]
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub14_2 : subJob 14 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub14_3 : subJob 14 3 = false := by decide +kernel

theorem done14 : job 14 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub14_0
  · exact sub14_1
  · exact sub14_2
  · exact sub14_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub15_0 : subJob 15 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub15_1 : subJob 15 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub15_2 : subJob 15 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub15_3 : subJob 15 3 = false := by decide +kernel

theorem done15 : job 15 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub15_0
  · exact sub15_1
  · exact sub15_2
  · exact sub15_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub16_0 : subJob 16 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub16_1 : subJob 16 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub16_2 : subJob 16 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub16_3 : subJob 16 3 = false := by decide +kernel

theorem done16 : job 16 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub16_0
  · exact sub16_1
  · exact sub16_2
  · exact sub16_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub17_0 : subJob 17 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub17_1 : subJob 17 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub17_2 : subJob 17 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub17_3 : subJob 17 3 = false := by decide +kernel

theorem done17 : job 17 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub17_0
  · exact sub17_1
  · exact sub17_2
  · exact sub17_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub18_0 : subJob 18 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub18_1 : subJob 18 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub18_2 : subJob 18 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub18_3 : subJob 18 3 = false := by decide +kernel

theorem done18 : job 18 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub18_0
  · exact sub18_1
  · exact sub18_2
  · exact sub18_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub19_0 : subJob 19 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub19_1 : subJob 19 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub19_2 : subJob 19 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub19_3 : subJob 19 3 = false := by decide +kernel

theorem done19 : job 19 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub19_0
  · exact sub19_1
  · exact sub19_2
  · exact sub19_3

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub20_0 : subJob 20 0 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub20_1 : subJob 20 1 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub20_2 : subJob 20 2 = false := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem sub20_3 : subJob 20 3 = false := by decide +kernel

theorem done20 : job 20 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub20_0
  · exact sub20_1
  · exact sub20_2
  · exact sub20_3

set_option maxRecDepth 32000 in
theorem jobDone (i : Fin 21) : job i = false := by
  fin_cases i
  · exact done0
  · exact done1
  · exact done2
  · exact done3
  · exact done4
  · exact done5
  · exact done6
  · exact done7
  · exact done8
  · exact done9
  · exact done10
  · exact done11
  · exact done12
  · exact done13
  · exact done14
  · exact done15
  · exact done16
  · exact done17
  · exact done18
  · exact done19
  · exact done20

set_option maxRecDepth 32000 in
theorem full_search : search 9 inputs = false := by
  change rootTest (optimized 9) = false
  rw [rootOnly]
  change (false || (pairs inputs).any (fun (a,b,r) => dispatch 3 (optimized 8) a b r)) = false
  simp only [Bool.false_or]
  apply List.any_eq_false.mpr
  intro e he
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem he
  have hi' : i < 21 := hi
  have h := jobDone ⟨i,hi'⟩
  change job i = false at h
  unfold job at h
  rw [List.getElem?_eq_getElem hi,eq] at h
  rcases e with ⟨a,b,r⟩
  exact fun ht => Bool.noConfusion (h.symm.trans ht)

theorem no_eight_binary (t : W) (ht : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 9 inputs.toFinset) : False := by
  have nd : inputs.Nodup := by decide +kernel
  exact Bool.noConfusion (full_search.symm.trans (search_complete ht 9 inputs nd run))

end Small
namespace Mono
open PEqualNP.CircuitLowerBounds
def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem len (gs : List Gate) (x : List Bool) : (gs.foldl stp x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih => simp [List.foldl_append, stp, ih]; omega

theorem getD_snoc (l : List Bool) (b : Bool) (w : ℕ) :
    (l ++ [b]).getD w false = if w < l.length then l.getD w false else if w = l.length then b else false := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (gs.foldl stp x).getD i false = true → (gs.foldl stp y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa using hxy
  | append_singleton gs g ih =>
    have ih := ih fun g' h => hg g' (by simp [h])
    intro i
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, stp]
    rw [getD_snoc, getD_snoc, len, len, hl]
    split_ifs
    · exact ih i
    · rcases hg g (by simp) with h | h
      · simp only [h, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
        exact fun hh a ha => ih a (hh a ha)
      · simp only [h, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
        exact fun ⟨a, ha, hh⟩ => ⟨a, ha, ih a hh⟩
    · simp

end Mono
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem lower (s : Nat) (hs : HasCircuitSize 7 Small.targetFun s) : 11 ≤ s := by
  obtain ⟨C,hops,hsz,hev⟩ := hs
  have fit : ∀g∈C.gates, Small.legal g := hops
  have bound := Small.bound_from_impossible 9 Small.no_eight_binary C.gates C.output fit hev
  by_cases hin : ∃ g∈C.gates, g.op=GateOp.not
  · obtain ⟨g,hg,op⟩ := hin
    have small : Small.binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p:=Small.isBinary) (l:=C.gates)).mpr
        ⟨g,hg,by simp [Small.isBinary,op]⟩
    omega
  · have ops (g) (hg : g∈C.gates) : g.op=.and ∨ g.op=.or := by
      rcases (fit g hg).1 with a|b|c
      · exact Or.inl a
      · exact Or.inr b
      · exact (hin ⟨g,hg,c⟩).elim
    let X : Fin 7 → Bool := fun _ => false
    let Y : Fin 7 → Bool := fun _ => true
    have start : ∀ i, (List.ofFn X).getD i false=true → (List.ofFn Y).getD i false=true := by
      intro i hi
      simp [X,List.getD_eq_getElem?_getD,List.getElem?_ofFn] at hi
      by_cases small : i<7
      · interval_cases i <;> contradiction
      · rw [List.getElem?_eq_none (by simp; omega)] at hi
        contradiction
    have monot := Mono.mono C.gates ops (List.ofFn X) (List.ofFn Y) (by simp) start C.output
    have hx : C.eval (List.ofFn X) = true := (hev X).trans (by decide +kernel)
    have hy : C.eval (List.ofFn Y) = false := (hev Y).trans (by decide +kernel)
    have contradiction : C.eval (List.ofFn Y)=true := monot hx
    exact Bool.noConfusion (hy.symm.trans contradiction)

def wit : Circuit := ⟨[⟨.or,[3,4]⟩, ⟨.and,[7,5]⟩, ⟨.or,[8,6]⟩, ⟨.and,[9,2]⟩, ⟨.or,[10,1]⟩, ⟨.and,[2,5]⟩, ⟨.or,[12,4]⟩, ⟨.and,[13,3]⟩, ⟨.or,[14,0]⟩, ⟨.and,[11,15]⟩, ⟨.not,[16]⟩],17⟩
theorem upper : HasCircuitSize 7 Small.targetFun 11 := by
  refine ⟨wit,?_,by decide +kernel,by intro x; revert x; decide +kernel⟩
  intro g hg
  simp only [wit,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
end PEqualNP.Outside.V_meta_95232__k11

open PEqualNP.Outside.V_meta_95232__k11 in
theorem PEqualNP.Outside.V_meta_95232__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439562684798685951845833960437806967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439562684798685951845833960437806967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨upper,lower⟩
