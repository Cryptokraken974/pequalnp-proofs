import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_77006__k10.Certificate
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256:Nat:=2 ^ 256 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem avail_mono {d:Nat} {bank:List Nat} {w:Nat} (h : Avail false d bank w) :
    Avail true d bank w:=by
  rcases h with h | h | ⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · contradiction
theorem reach_up {d:Nat} {roots:List Nat} {p bank} (h:NatReach false d roots p bank) :
    NatReach true d roots p bank:=by
  induction p generalizing bank with
  | zero=>exact h
  | succ p ih =>
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=h
    have hop' : allowedB true op = true:=by
      rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩ <;> first | decide | contradiction
    exact ⟨b,a,c,op,hop',rfl,ih hrb,avail_mono ha,avail_mono hc⟩
theorem lower_down {d:Nat} {roots:List Nat} {T L:Nat} (h : Lower true d roots T L) :
    Lower false d roots T L:=fun p bank hr ha=>h p bank (reach_up hr) (avail_mono ha)
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b <;> simp [kept,List.countP_cons] <;> split <;> omega
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
    rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
        simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · contradiction
    · contradiction
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)):=by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept,mem_kept,(hrest_nd.erase a').mem_erase_iff,hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka,kb]
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem lower_base {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} (h : availB u d roots T = false) :
    Lower u d roots T 1:=by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht:=(availB_iff u d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p=>omega
def moveBits (tag d w:Nat):Nat :=
  ((w&&&tag) <<< d)|||((w >>> d)&&&tag) |||
    (w^^^((w&&&tag)|||(w&&&(tag <<< d))))
theorem moved (tag d i w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i):=by
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  simp only [moveBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) (a b:Nat) :
    moveBits tag d (a&&&b) = (moveBits tag d a&&&moveBits tag d b) ∧
    moveBits tag d (a|||b) = (moveBits tag d a|||moveBits tag d b) ∧
    moveBits tag d (a^^^b) = (moveBits tag d a^^^moveBits tag d b):=by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) : moveBits tag d 0 = 0:=by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def applyMoves (ms:List (Nat × Nat)) (w:Nat):Nat :=
  ms.foldl (fun acc p=>moveBits p.1 p.2 acc) w
def moveOK256 (p:Nat × Nat):Bool :=
  (p.1&&&(p.1 <<< p.2)==0)&&(moveBits p.1 p.2 mask256==mask256)
theorem applyMoves_hom (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b,applyMoves ms (a&&&b) = applyMoves ms a&&&applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a|||b) = applyMoves ms a|||applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a^^^b) = applyMoves ms a^^^applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256:=by
  induction ms with
  | nil=>exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    obtain ⟨⟨hz,hm⟩,hps⟩:=hok
    obtain ⟨hand,hor,hxor,h0,h256⟩:=ih hps
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves,List.foldl_cons,move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves,List.foldl_cons,hm]; exact h256
theorem move_invol (tag d w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1,ite_true,moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false:=by
      have htd:=congrArg (fun v:Nat=>v.testBit (d + i)) h
      simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at htd
      have hge : d ≤ d + i:=Nat.le_add_right d i
      have hsub : d + i - d = i:=Nat.add_sub_cancel_left d i
      simp [hge,hsub,h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true:=by
      simp [Nat.testBit_shiftLeft,Nat.le_add_right,Nat.add_sub_cancel_left,h1]
    simp [h2,h3,Nat.add_sub_cancel_left]
  · simp only [h1,ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2,ite_true,moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
      simp [h2.2,Nat.add_sub_of_le h2.1]
    · simp [h1,h2,moved tag d i w h]
theorem applyMoves_inj (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms):=by
  induction ms with
  | nil=>intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves,List.foldl_cons] at h
    have h1:=ih hok.2 h
    have:=congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1,move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_opD (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd : applyMoves ms d2 = d1) (op a b:Nat) :
    applyMoves ms (opD d2 op a b) = opD d1 op (applyMoves ms a) (applyMoves ms b):=by
  obtain ⟨hand,hor,hxor,_,h256⟩:=applyMoves_hom ms hok
  unfold opD; split_ifs <;> simp only [andD,orD,negD,hand,hor,hxor,h256,hd]
theorem applyMoves_runD {u d Y s} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD u d Y s ws) :
    RunD u d Y s (ws.map (applyMoves ms)):=by
  obtain ⟨_,_,_,h0,_⟩:=applyMoves_hom ms hok
  have hinj:=applyMoves_inj ms hok
  rw [← hY]
  induction h using Run.fold with
  | done=>exact Run.done
  | perm hp _ ih=>exact Run.perm (hp.map _) ih
  | @two s a b r op ka kb hop hne0 hned hnm _ ih =>
    have eop:=applyMoves_opD ms hok hd op a b
    have e1 : (opD d op a b :: kept ka a (kept kb b r)).map (applyMoves ms) =
        opD d op (applyMoves ms a) (applyMoves ms b) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))):=by
      simp [kept_map,eop]
    rw [e1] at ih
    refine Run.two op ka kb hop ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop,← List.map_cons,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves {u:Bool} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1)
    {roots1 roots2:List Nat} (hroots : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r)) :
    ∀ {p bank},NatReach u d2 roots2 p bank →
      ∃ bank',NatReach u d1 roots1 p bank' ∧ ∀ v ∈ bank,Avail u d1 bank' (applyMoves ms v):=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hav : ∀ {b b' w},(∀ v ∈ b,Avail u d1 b' (applyMoves ms v)) →
      Avail u d2 b w → Avail u d1 b' (applyMoves ms w):=by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
    · exact Or.inl (Or.inl (by rw [← hd,← hand,hz,h0]))
    · exact Or.inl (Or.inr (by rw [← hd,← hand,h1]))
    · have hve : applyMoves ms v&&&d1 = applyMoves ms w&&&d1:=by rw [← hd,← hand,← hand,he]
      exact avail_of_eq hve (hbb v hv)
    · have hve : applyMoves ms v&&&d1 = negD d1 (applyMoves ms w)&&&d1:=by
        rw [← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
      have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
      exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1,rfl,hroots⟩
  | succ p ih =>
    intro bank hr
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    obtain ⟨b',hrb',hbb⟩:=ih hrb
    have ha':=hav hbb ha; have hc':=hav hbb hc
    refine ⟨opD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
      ⟨b',applyMoves ms a,applyMoves ms c,op,hop,rfl,hrb',ha',hc'⟩,?_⟩
    intro v hv; rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr (Or.inl ⟨opD d1 op (applyMoves ms a) (applyMoves ms c),List.mem_cons_self,by
        rw [applyMoves_opD ms hok hd]⟩)
    · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {u:Bool} {d1 d2 T1 T2 L:Nat} {roots1 roots2:List Nat}
    (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r=>availB u d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower u d1 roots1 T1 L) : Lower u d2 roots2 T2 L:=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r):=fun r hr =>
    (availB_iff u _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank',hrb',hbb⟩:=reach_map_moves ms hok hd1 hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl (Or.inl (by rw [← hT,← hd,← hand,hz,h0]))
  · exact Or.inl (Or.inr (by rw [← hT,← hd,← hand,ho]))
  · have hve : applyMoves ms v&&&d1 = T1&&&d1:=by rw [← hT,← hd,← hand,← hand,he]
    exact avail_of_eq hve (hbb v hv)
  · have hve : applyMoves ms v&&&d1 = negD d1 T1&&&d1:=by
      rw [← hT,← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
    have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
    exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
def pairOK (d T:Nat) (p:Nat × Nat):Bool :=
  d.testBit p.1&&d.testBit p.2&&(T.testBit p.1 != T.testBit p.2)
def essOK (d T:Nat) (roots:List Nat) (a:Nat) (p:Nat × Nat):Bool :=
  pairOK d T p&&roots.all (fun v=>(v==a)||(v.testBit p.1==v.testBit p.2))
theorem countP_ge_sublist (p:Nat → Bool) {xs ys:List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs,a ∈ ys) (hall : ∀ a ∈ xs,p a = true) :
    xs.length ≤ ys.countP p:=by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih =>
    have ⟨hna,hnd'⟩:=List.nodup_cons.1 hnd
    have ham : a ∈ ys:=hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a):=List.perm_cons_erase ham
    rw [hperm.countP_eq,List.countP_cons,hall a List.mem_cons_self]
    have ih':=ih hnd' (fun x hx=>by
      have hne : x ≠ a:=fun e=>hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx=>hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true,List.length_cons]
    omega
theorem lower_slice {u:Bool} {d dSub T TSub L:Nat} {roots rootsSub:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB u dSub rootsSub) = true)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>isConstB dSub e.1&&essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true)
    (hprior : Lower u dSub rootsSub TSub L) :
    Lower u d roots T (L + singles.length):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T&&&d):=by
    intro h
    have e : (T&&&d)&&&dSub = TSub&&&dSub:=by
      rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hws_av : ∀ w ∈ ws,Avail u dSub rootsSub w:=by
    intro w hw
    obtain ⟨r,hr_m,rfl⟩:=List.mem_map.1 (hws_sub w hw)
    have hav:=(availB_iff u _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub]) hav
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hncSub' hrun (p:=0) (bank:=rootsSub) rfl hws_av
  have hTSub_av : Avail u dSub next TSub:=avail_of_eq (by
    rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht
  have hL : L ≤ q:=hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [Bool.and_eq_true,essOK,pairOK,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨_,⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst,isConstB dSub a = true:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt:=countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega
theorem lower_ess_count {u:Bool} {d T:Nat} {roots:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : isConstB d T = false)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true) :
    Lower u d roots T (singles.length - 1):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,_,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [essOK,pairOK,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hcnt:=countP_ge_sublist (fun _=>true) hs_nd hsin_mem (fun _ _=>rfl)
  simp only [List.length_map,List.countP_true] at hcnt
  have hlen:=run_len hrun
  omega
def stepOp (u:Bool) (d:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat):Nat × List Nat :=
  if allowedB u g.1 then
    let om:=opD d g.1 g.2.1 g.2.2
    if availB u d st.2 om then st
    else if availB u d st.2 g.2.1&&availB u d st.2 g.2.2 then (st.1 + 1,om :: st.2)
    else st
  else st
def runOps (u:Bool) (d:Nat) (st:Nat × List Nat) (ops:List (Nat × Nat × Nat)):Nat × List Nat :=
  ops.foldl (stepOp u d) st
theorem getD_mem {xs:List Nat} {i:Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem avail_of_availB_pool {u:Bool} {d:Nat} (hd : d&&&mask256 = d)
    {bank pool:List Nat} (hsup : ∀ v ∈ pool,Avail u d bank v) {w:Nat}
    (hb : availB u d pool w = true) : Avail u d bank w:=by
  rcases (availB_iff u d pool w).1 hb with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl hc
  · exact avail_of_eq he (hsup v hv)
  · have hneg:=avail_neg hd (hsup v hv)
    have he' : negD d v&&&d = w&&&d:=by
      rw [← negD_mask,he,negD_invol hd,Nat.and_assoc,Nat.and_self]
    exact avail_of_eq he' hneg
theorem stepOp_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots bank:List Nat}
    (st:Nat × List Nat) (g:Nat × Nat × Nat)
    (hr:NatReach u d roots st.1 bank) (hsup : ∀ v ∈ st.2,Avail u d bank v) :
    ∃ bank',NatReach u d roots (stepOp u d st g).1 bank' ∧ ∀ v ∈ (stepOp u d st g).2,Avail u d bank' v:=by
  unfold stepOp; dsimp only
  split
  · rename_i hop
    split
    · exact ⟨bank,hr,hsup⟩
    · split
      · rename_i hab
        simp only [Bool.and_eq_true] at hab
        have ha:=avail_of_availB_pool hd hsup hab.1
        have hb:=avail_of_availB_pool hd hsup hab.2
        refine ⟨opD d g.1 g.2.1 g.2.2 :: bank,⟨bank,g.2.1,g.2.2,g.1,hop,rfl,hr,ha,hb⟩,?_⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr (Or.inl ⟨_,List.mem_cons_self,rfl⟩)
        · exact avail_cons _ _ (hsup v hv)
      · exact ⟨bank,hr,hsup⟩
  · exact ⟨bank,hr,hsup⟩
theorem runOps_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots:List Nat}
    (ops:List (Nat × Nat × Nat)) :
    ∀ (st:Nat × List Nat) (bank:List Nat),
      NatReach u d roots st.1 bank → (∀ v ∈ st.2,Avail u d bank v) →
      ∃ bank',NatReach u d roots (runOps u d st ops).1 bank' ∧ ∀ v ∈ (runOps u d st ops).2,Avail u d bank' v:=by
  induction ops with
  | nil=>intro st bank hr hsup; exact ⟨bank,hr,hsup⟩
  | cons g ops ih =>
    intro st bank hr hsup
    obtain ⟨bank1,hr1,hsup1⟩:=stepOp_sound hd st g hr hsup
    exact ih (stepOp u d st g) bank1 hr1 hsup1
def checkPool (u:Bool) (dSub LSub s:Nat) (st:Nat × List Nat) (ws:List Nat):Bool :=
  decide (s + st.1 < LSub + ws.countP (isConstB dSub))&&ws.all (availB u dSub st.2)
theorem checkPool_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (st:Nat × List Nat) (bank:List Nat)
    (hrb:NatReach u dSub rootsSub st.1 bank) (hsb : ∀ v ∈ st.2,Avail u dSub bank v)
    (hchk : checkPool u dSub LSub s st ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  intro hrun
  simp only [checkPool,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hall⟩:=hchk
  have hws_av : ∀ w ∈ ws,Avail u dSub bank w:=fun w hw =>
    avail_of_availB_pool hdSub hsb (List.all_eq_true.1 hall w hw)
  have hnc' : ¬ IsConst dSub (T&&&d):=by
    intro h; have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hnc' hrun hrb hws_av
  have hL:=hprior q next hq (avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht)
  omega
def subValidB (d dSub T TSub:Nat):Bool :=
  (dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub)&&!(isConstB dSub TSub)
theorem cpcs {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (ops:List (Nat × Nat × Nat)) (g:Nat × Nat × Nat)
    (hchk : checkPool u dSub LSub s (stepOp u dSub (runOps u dSub (0,rootsSub) ops) g) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  have hsup0 : ∀ v ∈ rootsSub,Avail u dSub rootsSub v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
  obtain ⟨bank1,hr1,hsup1⟩:=runOps_sound hv.1.1.1 ops (0,rootsSub) rootsSub rfl hsup0
  obtain ⟨bank2,hr2,hsup2⟩:=stepOp_sound hv.1.1.1 _ g hr1 hsup1
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior _ bank2 hr2 hsup2 hchk
theorem checkRootSub_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (hchk : checkPool u dSub LSub s (0,rootsSub) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior (0,rootsSub) rootsSub rfl (fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)) hchk
def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def unorientedCov (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem unorientedCov_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : unorientedCov pairs ws = true:=by
  simp only [unorientedCov,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u1,v1⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  by_contra! hall
  have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2,hp.2] at heq; contradiction
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def value6 (a b c d e f:Bool):Nat :=
  let x:=b.toNat + c.toNat
  let y:=(!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)
theorem value6_and : ∀ a b c d e f g h i j l m:Bool,
    value6 (a&&g) (b&&h) (c&&i) (d&&j) (e&&l) (f&&m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem value6_or : ∀ a b c d e f g h i j l m:Bool,
    value6 (a||g) (b||h) (c||i) (d||j) (e||l) (f||m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem score_bound {d y s ws} (h : RunD false d y s ws) (hl : ws.length = s + 1)
    (v:Nat → Nat) (hand : ∀ a b,v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b,v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | two op ka kb hop _ _ _ h ih =>
    have hh:=run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih':=ih (by simp [kept]; omega)
    rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩
    · simp only [opD,beq_self_eq_true,ite_true,kept,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hand]; exact ih'
    · simp only [opD,beq_self_eq_true,ite_true,ite_false,kept,Bool.false_eq_true,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hor]; exact ih'
    · contradiction
    · contradiction
def eval6 (a b c d e f v:Nat):=value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)
theorem eval6_bound {dm y s ws} (h : RunD false dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f:Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum:=by
  apply score_bound h hl
  · intro v w
    simpa only [eval6,andD,Nat.testBit_and,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6,orD,Nat.testBit_and,Nat.testBit_or,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
def sumBelow (v:Nat → Nat):List Nat → Nat → Bool
  | [],n=>n != 0
  | w :: ws,n=>decide (v w < n)&&sumBelow v ws (n - v w)
theorem sumBelow_iff (v:Nat → Nat) (ws:List Nat) (n:Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n:=by
  induction ws generalizing n with
  | nil=>simp [sumBelow]
  | cons w ws ih=>rw [sumBelow,Bool.and_eq_true,decide_eq_true_eq,ih,List.map_cons,List.sum_cons]; omega
def scoreCheck (dm y s:Nat) (ws:List Nat) (code:Nat):Bool :=
  let a:=code&&&255
  let b:=(code >>> 8)&&&255
  let c:=(code >>> 16)&&&255
  let d:=(code >>> 24)&&&255
  let e:=(code >>> 32)&&&255
  let f:=(code >>> 40)&&&255
  dm.testBit a&&dm.testBit b&&dm.testBit c&&dm.testBit d&&dm.testBit e&&dm.testBit f &&
    ws.length==s + 1&&sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)
theorem scoreCheck_no {dm y s ws} (h : RunD false dm y s ws) (code:Nat) :
    scoreCheck dm y s ws code = false:=by
  unfold scoreCheck
  by_cases hok : dm.testBit (code&&&255) = true ∧ dm.testBit ((code >>> 8)&&&255) = true ∧
      dm.testBit ((code >>> 16)&&&255) = true ∧ dm.testBit ((code >>> 24)&&&255) = true ∧
      dm.testBit ((code >>> 32)&&&255) = true ∧ dm.testBit ((code >>> 40)&&&255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha,hb,hc,hd,he,hf,hl⟩:=hok
    simp only [ha,hb,hc,hd,he,hf,hl,beq_self_eq_true,Bool.true_and]
    by_contra hbad
    have hsum:=(sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht:=Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1,ht.1.1.1.1.1.1.2,ht.1.1.1.1.1.2,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,ht.1.2⟩
def scr (u:Bool) (dm y s:Nat) (pool:List Nat) (zs:List Nat):Bool :=
  !u&&zs.length==s + 1&&pool.any (scoreCheck dm y s zs)
theorem scr_no {u:Bool} {dm y s:Nat} (pool:List Nat) {zs:List Nat}
    (h : RunD u dm y s zs) : scr u dm y s pool zs = false:=by
  cases u with
  | true=>simp [scr]
  | false =>
    unfold scr; simp only [Bool.not_false,Bool.true_and]
    rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
    intro x _; rw [scoreCheck_no h x]; simp
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i:Nat):Nat :=
  (T >>> (w * i))&&&(if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read:Nat → Nat) (h:Nat):Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w:Nat):Nat :=
  let x:=(((w&&&4294967295)^^^seed) * 2654435761 +
            (((w >>> 32)&&&4294967295)^^^seed) * 2246822519 +
            (((w >>> 64)&&&4294967295)^^^seed) * 3266489917 +
            (((w >>> 96)&&&4294967295)^^^seed) * 668265263 +
            (((w >>> 128)&&&4294967295)^^^seed) * 374761393 +
            (((w >>> 160)&&&4294967295)^^^seed) * 1274126177 +
            (((w >>> 192)&&&4294967295)^^^seed) * 2869860233 +
            (((w >>> 224)&&&4294967295)^^^seed) * 1640531527)&&&4294967295
  let y:=((x^^^(x >>> 16)) * 2246822519)&&&4294967295
  ((y^^^(y >>> 13)) * 3266489917)&&&4294967295
def hz (seed:Nat):List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + hz seed t
def hk (seed:Nat) (zs:List Nat):Nat:=hz seed zs&&&4294967295
def found (S:Nat → Nat → List Nat) (N:Nat → Nat) (idx:Nat → List Nat → Nat)
    (s:Nat) (zs:List Nat):Bool :=
  decide (idx s zs < N s)&&zs.isPerm (S s (idx s zs))
def foundH (S:Nat → Nat → List Nat) (N:Nat → Nat) (htAt:Nat → Nat → Nat)
    (idxH:Nat → Nat → Nat) (s h:Nat) (zs:List Nat):Bool :=
  let i:=idxH s h
  decide (i < N s)&&(htAt s i==h)&&zs.isPerm (S s i)
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def bar (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkCut:Nat → Nat → (Nat × Nat × Nat) → List Nat → Bool):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
        let zs:=dzs.map Prod.fst
        !(scr u dm Y s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz)))
def barP (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkPools:Nat → Nat → List (Nat × Nat × (Nat × List Nat))):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    match mkPools (s + 1) i with
    | [] =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun _ dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
    | p :: ps =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          !((p :: ps).any fun e=>checkPool u e.1 e.2.1 s (stepOp u e.1 e.2.2 g) zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
theorem lower_of_search {u:Bool} {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&roots.all (fun r=>!r.testBit 0) &&
             !(isConstB d T)&&(roots.map (·&&&d)).Nodup &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    (hpf : ∀ zs ∈ (roots.map (·&&&d)).sublists,zs ≠ roots.map (·&&&d) → unorientedCov pairs zs = false)
    (hno : ∀ s ≤ L - 1,RunD u d (T&&&d) s (roots.map (·&&&d)) → False) :
    Lower u d roots T L:=by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hinit
  obtain ⟨⟨⟨⟨⟨⟨hd,hd0⟩,hT0⟩,hR0⟩,hncb⟩,hnd_xs⟩,hpairs⟩:=hinit
  have hnd_xs' : (roots.map (·&&&d)).Nodup:=by simpa using hnd_xs
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&d)
  · subst heq; exact hno s (by omega) hrun'
  · have hcov:=unorientedCov_ok hd pairs hpairs hrun'
    rw [hpf zs (List.mem_sublists.2 hsub) heq] at hcov; contradiction
theorem barP_eq (u:Bool) (dm Y mp:Nat) (SD S N htAt idxH ori seed pool mkPools s i) :
    barP u dm Y mp SD S N htAt idxH ori seed pool mkPools s i =
      bar u dm Y mp SD S N htAt idxH ori seed pool
        (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool u e.1 e.2.1 (s' - 1) (stepOp u e.1 e.2.2 g) zs) s i:=by
  cases s with
  | zero=>rfl
  | succ s =>
    unfold barP bar; dsimp only
    cases mkPools (s + 1) i with
    | nil=>simp
    | cons p ps=>rfl
theorem bar_all {u:Bool} {dm T:Nat} {pairs:List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH ori seed pool mkCut cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,projBit r1s w,projBit r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1&&dm.testBit p.2&&!(T&&&dm).testBit p.1&&(T&&&dm).testBit p.2) = true)
    (hr : ∀ {v ys},RunD u dm (T&&&dm) v ys → RunD u dm (T&&&dm) v (ori ys))
    (hcut : ∀ {s i g ys},mkCut (s + 1) i g ys = true → ¬ RunD u dm (T&&&dm) s ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar u dm (T&&&dm) mp SD S N htAt idxH ori seed pool mkCut s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD u dm (T&&&dm) s (S s i):=by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb:=hc s hs i hi
    cases s with
    | zero=>simp [bar,zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (g:Nat × Nat × Nat) (zs:List Nat) :=
        coversP u pairs zs&&!(scr u dm (T&&&dm) s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz))
      have hF (g zs) (hz : RunD u dm (T&&&dm) s zs) : F g zs = true:=by
        have hcz:=hr hz
        have hcutf : mkCut (s + 1) i g zs = false:=by
          cases h : mkCut (s + 1) i g zs with
          | false=>rfl
          | true=>exact absurd hz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,scr_no pool hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nextD_cov_eq,nextD_decor_eq u hd pairs hr1 hr2] at hb
      have hFeq : (fun g zs=>coversD u (maskP pairs.length) (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr u dm (T&&&dm) s pool zs')&&!(mkCut (s + 1) i g zs') &&
           (let cz:=ori zs'
            let h:=hk seed cz
            !(foundH S N htAt idxH s h cz)))) = F:=by
        funext g zs
        have hfst : (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst = zs:=by
          simp [List.map_map,Function.comp_def]
        rw [coversD_eq,hfst]
        simp only [F,Bool.and_assoc]
      rw [hFeq,hN] at hb
      contradiction
def pickMin (seed:Nat) (orig:List Nat):List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [],best,_=>best
  | ms :: rest,best,bestH =>
    let img:=orig.map (applyMoves ms)
    let h:=hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH
theorem pickMin_runD {u:Bool} {dm Y v} (seed:Nat) (orig:List Nat) (h0 : RunD u dm Y v orig) :
    ∀ (syms:List (List (Nat × Nat))) (best:List Nat) (bestH:Nat),
      syms.all (fun ms=>ms.all moveOK256&&(applyMoves ms dm==dm)&&(applyMoves ms Y==Y)) = true →
      RunD u dm Y v best →
      RunD u dm Y v (pickMin seed orig syms best bestH)
  | [],_,_,_,hb=>hb
  | ms :: rest,best,bestH,hok,hb=>by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb
def gvN (w:List Nat) (g : Gate):Nat :=
  match g.op with
  | .and=>g.inputs.foldr (fun i acc=>andD mask256 (w.getD i 0) acc) mask256
  | .or =>g.inputs.foldr (fun i acc=>orD mask256 (w.getD i 0) acc) 0
  | .not=>match g.inputs with | []=>mask256 | i :: _=>negD mask256 (w.getD i 0)
  | _=>0
def execN (gs:List Gate) (w:List Nat):List Nat :=
  gs.foldl (fun l g=>l ++ [gvN l g]) w
theorem gvN_bit (w:List Nat) (g : Gate) (r:Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i=>(w.map (·.testBit r)).getD i false):=by
  have hm : mask256.testBit r = true:=by simp [mask256_bit,hr]
  have hgd : ∀ i,(w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r:=by
    intro i; simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases w[i]? with | none=>simp | some v=>rfl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.all_cons,id_eq,andD,Nat.testBit_and,Nat.testBit_and,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.any_cons,id_eq,orD,Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    cases g.inputs with
    | nil=>simp [hm]
    | cons i l=>simp only [List.map_cons,List.headD_cons,negD,Nat.testBit_and,Nat.testBit_xor,hm,Bool.and_true,Bool.xor_true,hgd]
theorem execN_bit (gs:List Gate) (w:List Nat) (r:Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g=>l ++ [g.op.eval (g.inputs.map fun i=>l.getD i false)]) (w.map (·.testBit r)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    simp only [execN,List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
def isNotGate (g : Gate):Bool:=match g.op with | .not=>true | _=>false
theorem execN_reach (u:Bool) (gs:List Gate) (roots:List Nat)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hmono : u = false → ∀ g ∈ gs,isNotGate g = false) :
    ∀ (p:Nat) (w bank:List Nat),NatReach u mask256 roots p bank →
      (∀ v ∈ w,Avail u mask256 bank v) →
      ∃ p' bank',p' ≤ p + gs.countP (fun g=>!isNotGate g) ∧ NatReach u mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w,Avail u mask256 bank' v:=by
  have hm256 : mask256&&&mask256 = mask256:=Nat.and_self _
  induction gs with
  | nil=>intro p w bank hr hsup; exact ⟨p,bank,by simp,hr,hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i,Avail u mask256 bank (w.getD i 0):=by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1,p1 ≤ p + (if !isNotGate g then 1 else 0) ∧ NatReach u mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g],Avail u mask256 bank1 v):=by
      have hg:=hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      obtain ⟨hop,hlen⟩:=hg
      have hand_m : ∀ a,andD mask256 a mask256&&&mask256 = a&&&mask256:=fun a=>by
        simp [andD,Nat.and_assoc,Nat.and_self]
      have hor_0 : ∀ a,orD mask256 a 0&&&mask256 = a&&&mask256:=fun a=>by
        simp [orD,Nat.and_assoc,Nat.and_self]
      have lift_w : ∀ z,(∀ v ∈ w,Avail u mask256 (z :: bank) v):=fun z v hv=>avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 0 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,0,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by simp [opD,andD,Nat.and_assoc,Nat.and_self]⟩)
        · rw [hgi] at hlen; simp at hlen
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 1 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,1,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by apply Nat.eq_of_testBit_eq; intro r; simp [opD,orD]; cases mask256.testBit r <;> simp⟩)
        · rw [hgi] at hlen; simp at hlen
      · cases u with
        | false =>
          have hbad:=hmono rfl g List.mem_cons_self
          simp [isNotGate,h] at hbad
        | true =>
          have hn : (!isNotGate g) = false:=by simp [isNotGate,h]
          rw [hn]; simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
          rcases hgi : g.inputs with _ | ⟨i,l⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi]
                exact avail_neg hm256 (hav_gd i)⟩
    obtain ⟨p1,bank1,hp1,hr1,hsup1⟩:=hstep
    obtain ⟨p2,bank2,hp2,hr2,hsup2⟩:=ih (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))
      (fun hu g' hg'=>hmono hu g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    rw [List.countP_cons]
    cases hb : !isNotGate g <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] at hp1 ⊢ <;>
      exact ⟨p2,bank2,by omega,hr2,hsup2⟩
def xs256:List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def pt8 (r:Nat) : Fin 8 → Bool:=fun i=>r.testBit i.val
theorem xs256_bits : ∀ r : Fin 256,xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val):=by
  decide +kernel
theorem countP_not_lt {gs:List Gate} {g : Gate} (hg : g ∈ gs) (hn : isNotGate g = true) :
    gs.countP (fun x=>!isNotGate x) + 1 ≤ gs.length:=by
  induction gs with
  | nil=>simp at hg
  | cons x xs ih =>
    rw [List.countP_cons,List.length_cons]
    rcases List.mem_cons.1 hg with rfl | hxs
    · simp only [hn,Bool.not_true,Bool.false_eq_true,ite_false]
      have:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=xs); omega
    · have:=ih hxs; cases hb : !isNotGate x <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] <;> omega
theorem directSplit_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb:Nat)
    (hT : ∀ r : Fin 256,T.testBit r.val = f (pt8 r.val))
    (hS : Lower true mask256 xs256 T (lb - 1))
    (hM : Lower false mask256 xs256 T lb) :
    ∀ t : ℕ,HasCircuitSize 8 f t → lb ≤ t:=by
  rintro t ⟨C,hfan,hsz,hev⟩
  have hout : (execN C.gates xs256).getD C.output 0&&&mask256 = T&&&mask256:=by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and,Nat.testBit_and,mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt,decide_true,Bool.and_true]
      have h1:=execN_bit C.gates xs256 r hlt (fun g hg=>(hfan g hg).1)
      have h2:=congrArg (fun l=>l.getD C.output false) h1
      rw [xs256_bits ⟨r,hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r:=by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none=>simp | some v=>rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r):=hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r,hlt⟩).symm)
    · simp [hlt]
  by_cases hhas : ∃ g ∈ C.gates,isNotGate g = true
  · obtain ⟨g,hg,hgn⟩:=hhas
    have hsup0 : ∀ v ∈ xs256,Avail true mask256 xs256 v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
    obtain ⟨p,bank,hp,hr,hsup⟩:=execN_reach true C.gates xs256 hfan (fun h=>Bool.noConfusion h) 0 xs256 xs256 rfl hsup0
    have hav_out : Avail true mask256 bank ((execN C.gates xs256).getD C.output 0):=by
      by_cases hi : C.output < (execN C.gates xs256).length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hL:=hS p bank hr (avail_of_eq hout hav_out)
    have hlt:=countP_not_lt hg hgn
    have : C.gates.length ≤ t:=hsz
    omega
  · push_neg at hhas
    have hmono : ∀ g ∈ C.gates,isNotGate g = false:=fun g hg=>Bool.eq_false_iff.2 (hhas g hg)
    have hsup0 : ∀ v ∈ xs256,Avail false mask256 xs256 v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
    obtain ⟨p,bank,hp,hr,hsup⟩:=execN_reach false C.gates xs256 hfan (fun _=>hmono) 0 xs256 xs256 rfl hsup0
    have hav_out : Avail false mask256 bank ((execN C.gates xs256).getD C.output 0):=by
      by_cases hi : C.output < (execN C.gates xs256).length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hL:=hM p bank hr (avail_of_eq hout hav_out)
    have hle:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=C.gates)
    have : C.gates.length ≤ t:=hsz
    omega
def dom_7:=0xff
def roots_7:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0]
def dom_11:=0xf0f
def roots_11:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0]
def dom_13:=0x3333
def roots_13:List Nat:=[xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0]
def dom_14:=0x5555
def roots_14:List Nat:=[xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0]
def dom_15:=0xffff
def roots_15:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0]
def dom_31:=0xffffffff
def roots_31:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_47:=0xffff0000ffff
def roots_47:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 5 0]
def dom_63:=0xffffffffffffffff
def roots_63:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def goal_7_32:=0xe8
def goal_7_48:=0xe8
def goal_11_48:=0xe08
def goal_13_48:=0x3220
def goal_14_48:=0x5440
def goal_15_48:=0xfee8
def goal_31_32:=0xfee8eae8
def goal_47_16:=0xfee80000fcc8
def goal_63_0:=0xfee8eae8fcc8c8c8
namespace S_7_32
def pairsG:List (Nat × Nat):=[(1,3),(1,5),(2,3),(2,6),(4,5),(4,6)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0x3f
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_7.map (· &&& dom_7)
def goalM:Nat:=goal_7_32 &&& dom_7
def NN:Nat → Nat
|2=>1
|3=>1
|_=>0
def HT:Nat → Nat → Nat
|2,0=>0xd4bda944
|3,0=>0xd4bda944
|_,_=>0
def dictB:Nat → Nat → Nat
|0,0=>0xf0ccaa
|_,_=>0
def stPool:Nat → Nat
|0=>0x924
|_=>0
def stOffB:Nat → Nat → Nat
|2,0=>3
|3,0=>0x33
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 3 then fld (dictB (i / 512) (i / 32 % 16)) 8 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 2 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 7 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 2 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|_=>0
def opOffB:Nat → Nat → Nat
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 6 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 3),wireSAt ((code >>> 4) &&& 3))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 5 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0
|_=>0
def pmB:Nat → Nat → Nat
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 1 (j % 128);fld (pmPalB (k / 32)) 1 (k % 32)
def mkPools (_ _:Nat):List (Nat × Nat × (Nat × List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat × Nat × Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_7 goalM s ys:=by simp [mkCut] at h
def cutRoot (_:Nat) (_:List Nat):Bool:=false
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_7 goalM v ys:=by simp [cutRoot] at h
def symsG:List (List (Nat × Nat)):=[[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)],[(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256 && (applyMoves ms dom_7==dom_7) && (applyMoves ms goalM==goalM))=true:=by decide +kernel
def ori (zs:List Nat):List Nat:=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_7 goalM v ys):RunD true dom_7 goalM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP true dom_7 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2:∀ i,0 ≤ i → i < 1 → Z 2 i=true:=span_ok (by decide +kernel:span (Z 2) 1 0=true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3:∀ i,0 ≤ i → i < 1 → Z 3 i=true:=span_ok (by decide +kernel:span (Z 3) 1 0=true)
theorem checked (s:Nat) (hs:s ≤ 3):∀ i < NN s,bar true dom_7 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_7 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked:span RootG 2 2=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 3) (h:RunD true dom_7 goalM s xsM):False:=by
  have hmin:2 ≤ s:=by have hl:=run_len h;change 3 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_7 roots_7 goal_7_32 4:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_7_32
theorem lowS_7_32:Lower true dom_7 roots_7 goal_7_32 4:=S_7_32.noCircuit
def isoMv_11_48:List (Nat × Nat):=[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)]
theorem lowS_11_48:Lower true dom_11 roots_11 goal_11_48 4:=lower_iso isoMv_11_48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_7_32
def isoMv_7_48:List (Nat × Nat):=[]
theorem lowS_7_48:Lower true dom_7 roots_7 goal_7_48 4:=lower_iso isoMv_7_48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_7_32
def isoMv_13_48:List (Nat × Nat):=[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)]
theorem lowS_13_48:Lower true dom_13 roots_13 goal_13_48 4:=lower_iso isoMv_13_48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_7_32
def isoMv_14_48:List (Nat × Nat):=[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)]
theorem lowS_14_48:Lower true dom_14 roots_14 goal_14_48 4:=lower_iso isoMv_14_48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_7_32
namespace S_15_48
def pairsG:List (Nat × Nat):=[(1,3),(1,5),(1,9),(2,3),(2,6),(2,10),(4,5),(4,6),(4,12),(8,9),(8,10),(8,12)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0xfff
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_15.map (· &&& dom_15)
def goalM:Nat:=goal_15_48 &&& dom_15
def NN:Nat → Nat
|3=>2
|4=>8
|5=>3
|6=>1
|_=>0
def HT:Nat → Nat → Nat
|3,0=>0x804d157017d4d0b
|4,0=>0x443fc56f3770bdeb2f2504b62e12f4272b8d2b7e262ad8c118ab9c7114e1c470
|5,0=>0x57e3d3b0129291b907006be5
|6,0=>0x57e3d3b0
|_,_=>0
def dictB:Nat → Nat → Nat
|0,0=>0xffaafefe00fc00f000fa4444ff00fafaf0f000feccccfff0ffccfcfcaaaa
|_,_=>0
def stPool:Nat → Nat
|0=>0x86408640e864081640387408d6408640c8140b8640a38140286098174064053210
|_=>0
def stOffB:Nat → Nat → Nat
|3,0=>0x22004
|4,0=>0x56a9950a9c52ea4946a885
|5,0=>0xe91aab05
|6,0=>0x3e4
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 15 then fld (dictB (i / 512) (i / 32 % 16)) 16 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 4 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 11 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 5 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|0=>0x80501605014050160d01
|_=>0
def opOffB:Nat → Nat → Nat
|3,0=>1
|4,0=>0x5141003100211100
|5,0=>0x7161
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 10 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 15),wireSAt ((code >>> 6) &&& 15))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 8 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0xfcba64210
|_=>0
def pmB:Nat → Nat → Nat
|3,0=>4
|4,0=>0x52010437
|5,0=>0x688
|6,0=>8
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 4 (j % 128);fld (pmPalB (k / 32)) 4 (k % 32)
def mkPools (s i:Nat):List (Nat × Nat × (Nat × List Nat)):=
  let pm:=PM s i
  if pm==0 then [] else
    let ops:=PO s i
    (if pm.testBit 0 then [(dom_11,4,runOps true dom_11 (0,roots_11) ops)] else [])++(if pm.testBit 1 then [(dom_7,4,runOps true dom_7 (0,roots_7) ops)] else [])++(if pm.testBit 2 then [(dom_13,4,runOps true dom_13 (0,roots_13) ops)] else [])++(if pm.testBit 3 then [(dom_14,4,runOps true dom_14 (0,roots_14) ops)] else [])
def mkCut (s i:Nat) (g:Nat × Nat × Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPool true e.1 e.2.1 (s-1) (stepOp true e.1 e.2.2 g) zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_15 goalM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h
  split at h
  · simp at h
  · rw [List.any_eq_true] at h
    obtain ⟨e,he,hchk⟩:=h
    simp only [List.mem_append,List.mem_ite_nil_right,List.mem_singleton,or_assoc] at he
    rcases he with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact cpcs (by decide +kernel) lowS_11_48 _ g hchk
    · exact cpcs (by decide +kernel) lowS_7_48 _ g hchk
    · exact cpcs (by decide +kernel) lowS_13_48 _ g hchk
    · exact cpcs (by decide +kernel) lowS_14_48 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool true dom_11 4 s (0,roots_11) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_15 goalM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_11_48 h
def symsG:List (List (Nat × Nat)):=[[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)],[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)],[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)],[(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)],[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256 && (applyMoves ms dom_15==dom_15) && (applyMoves ms goalM==goalM))=true:=by decide +kernel
def ori (zs:List Nat):List Nat:=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_15 goalM v ys):RunD true dom_15 goalM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP true dom_15 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
private theorem z2:∀ i,0 ≤ i → i < 0 → Z 2 i=true:=by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3:∀ i,0 ≤ i → i < 2 → Z 3 i=true:=span_ok (by decide +kernel:span (Z 3) 2 0=true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4:∀ i,0 ≤ i → i < 8 → Z 4 i=true:=span_ok (by decide +kernel:span (Z 4) 8 0=true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5:∀ i,0 ≤ i → i < 3 → Z 5 i=true:=span_ok (by decide +kernel:span (Z 5) 3 0=true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6:∀ i,0 ≤ i → i < 1 → Z 6 i=true:=span_ok (by decide +kernel:span (Z 6) 1 0=true)
theorem checked (s:Nat) (hs:s ≤ 6):∀ i < NN s,bar true dom_15 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_15 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked:span RootG 4 3=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 6) (h:RunD true dom_15 goalM s xsM):False:=by
  have hmin:3 ≤ s:=by have hl:=run_len h;change 4 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_15 roots_15 goal_15_48 7:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_15_48
theorem lowS_15_48:Lower true dom_15 roots_15 goal_15_48 7:=S_15_48.noCircuit
def dzo_15_16:=0xffff0000
def gzo_15_48_16:=0xfee80000
theorem lowSh_15_48_16:Lower true dzo_15_16 roots_15 gzo_15_48_16 7:=lower_iso (d1:=dom_15) (roots1:=roots_15) (T1:=goal_15_48) [(dom_15,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_15_48
namespace S_31_32
def pairsG:List (Nat × Nat):=[(1,3),(1,5),(1,9),(2,3),(2,6),(4,5),(4,6),(8,9),(10,11),(10,14),(10,26),(12,13),(12,14),(12,28),(17,19),(17,21),(17,25),(18,19),(18,22),(18,26),(20,21),(20,22),(20,28),(24,25),(24,26),(24,28)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0x3ffffff
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_31.map (· &&& dom_31)
def goalM:Nat:=goal_31_32 &&& dom_31
def NN:Nat → Nat
|_=>0
def HT:Nat → Nat → Nat
|_,_=>0
def dictB:Nat → Nat → Nat
|_,_=>0
def stPool:Nat → Nat
|_=>0
def stOffB:Nat → Nat → Nat
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 0 then fld (dictB (i / 512) (i / 32 % 16)) 1 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 1 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 5 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 1 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|_=>0
def opOffB:Nat → Nat → Nat
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 4 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 1),wireSAt ((code >>> 3) &&& 1))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 5 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0
|_=>0
def pmB:Nat → Nat → Nat
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 1 (j % 128);fld (pmPalB (k / 32)) 1 (k % 32)
def mkPools (s i:Nat):List (Nat × Nat × (Nat × List Nat)):=
  let pm:=PM s i
  if pm==0 then [] else
    let ops:=PO s i
    (if pm.testBit 0 then [(dzo_15_16,7,runOps true dzo_15_16 (0,roots_15) ops)] else [])
def mkCut (s i:Nat) (g:Nat × Nat × Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPool true e.1 e.2.1 (s-1) (stepOp true e.1 e.2.2 g) zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_31 goalM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h
  split at h
  · simp at h
  · rw [List.any_eq_true] at h
    obtain ⟨e,he,hchk⟩:=h
    simp only [List.mem_append,List.mem_ite_nil_right,List.mem_singleton,or_assoc] at he
    obtain ⟨_,rfl⟩:=he;exact cpcs (by decide +kernel) lowSh_15_48_16 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool true dzo_15_16 7 s (0,roots_15) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_31 goalM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowSh_15_48_16 h
def symsG:List (List (Nat × Nat)):=[[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256 && (applyMoves ms dom_31==dom_31) && (applyMoves ms goalM==goalM))=true:=by decide +kernel
def ori (zs:List Nat):List Nat:=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_31 goalM v ys):RunD true dom_31 goalM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP true dom_31 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
private theorem z2:∀ i,0 ≤ i → i < 0 → Z 2 i=true:=by omega
private theorem z3:∀ i,0 ≤ i → i < 0 → Z 3 i=true:=by omega
private theorem z4:∀ i,0 ≤ i → i < 0 → Z 4 i=true:=by omega
private theorem z5:∀ i,0 ≤ i → i < 0 → Z 5 i=true:=by omega
private theorem z6:∀ i,0 ≤ i → i < 0 → Z 6 i=true:=by omega
private theorem z7:∀ i,0 ≤ i → i < 0 → Z 7 i=true:=by omega
theorem checked (s:Nat) (hs:s ≤ 7):∀ i < NN s,bar true dom_31 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
  · exact z7 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_31 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked:span RootG 4 4=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 7) (h:RunD true dom_31 goalM s xsM):False:=by
  have hmin:4 ≤ s:=by have hl:=run_len h;change 5 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_31 roots_31 goal_31_32 8:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_31_32
theorem lowS_31_32:Lower true dom_31 roots_31 goal_31_32 8:=S_31_32.noCircuit
def isoMv_47_16:List (Nat × Nat):=[(0xffff000000000000ffff000000000000ffff000000000000ffff0000,16),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4),(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc,6),(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa,7)]
theorem lowS_47_16:Lower true dom_47 roots_47 goal_47_16 8:=lower_iso isoMv_47_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_31_32
def dzo_47_16:=0xffff0000ffff0000
def gzo_47_16_16:=0xfee80000fcc80000
theorem lowSh_47_16_16:Lower true dzo_47_16 roots_47 gzo_47_16_16 8:=lower_iso (d1:=dom_47) (roots1:=roots_47) (T1:=goal_47_16) [(dom_47,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_47_16
namespace S_63_0
def pairsG:List (Nat × Nat):=[(1,3),(2,3),(2,6),(4,6),(5,7),(5,37),(9,11),(9,41),(10,11),(10,14),(10,26),(12,14),(12,28),(13,15),(13,29),(13,45),(17,19),(18,19),(18,22),(18,26),(20,22),(20,28),(21,23),(21,29),(21,53),(24,26),(24,28),(25,27),(25,29),(25,57),(33,35),(33,37),(33,41),(34,35),(34,38),(36,37),(36,38),(40,41),(42,43),(42,46),(42,58),(44,45),(44,46),(44,60),(49,51),(49,53),(49,57),(50,51),(50,54),(50,58),(52,53),(52,54),(52,60),(56,57),(56,58),(56,60)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0xffffffffffffff
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_63.map (· &&& dom_63)
def goalM:Nat:=goal_63_0 &&& dom_63
def NN:Nat → Nat
|_=>0
def HT:Nat → Nat → Nat
|_,_=>0
def dictB:Nat → Nat → Nat
|_,_=>0
def stPool:Nat → Nat
|_=>0
def stOffB:Nat → Nat → Nat
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 0 then fld (dictB (i / 512) (i / 32 % 16)) 1 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 1 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 5 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 1 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|_=>0
def opOffB:Nat → Nat → Nat
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 4 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 1),wireSAt ((code >>> 3) &&& 1))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 5 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0
|_=>0
def pmB:Nat → Nat → Nat
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 1 (j % 128);fld (pmPalB (k / 32)) 1 (k % 32)
def mkPools (s i:Nat):List (Nat × Nat × (Nat × List Nat)):=
  let pm:=PM s i
  if pm==0 then [] else
    let ops:=PO s i
    (if pm.testBit 0 then [(dzo_47_16,8,runOps true dzo_47_16 (0,roots_47) ops)] else [])
def mkCut (s i:Nat) (g:Nat × Nat × Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPool true e.1 e.2.1 (s-1) (stepOp true e.1 e.2.2 g) zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_63 goalM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h
  split at h
  · simp at h
  · rw [List.any_eq_true] at h
    obtain ⟨e,he,hchk⟩:=h
    simp only [List.mem_append,List.mem_ite_nil_right,List.mem_singleton,or_assoc] at he
    obtain ⟨_,rfl⟩:=he;exact cpcs (by decide +kernel) lowSh_47_16_16 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool true dzo_47_16 8 s (0,roots_47) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_63 goalM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowSh_47_16_16 h
def ori (zs:List Nat):List Nat:=zs
theorem ori_ok {v ys} (h:RunD true dom_63 goalM v ys):RunD true dom_63 goalM v (ori ys):=h
def Z (s:Nat):=barP true dom_63 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
private theorem z2:∀ i,0 ≤ i → i < 0 → Z 2 i=true:=by omega
private theorem z3:∀ i,0 ≤ i → i < 0 → Z 3 i=true:=by omega
private theorem z4:∀ i,0 ≤ i → i < 0 → Z 4 i=true:=by omega
private theorem z5:∀ i,0 ≤ i → i < 0 → Z 5 i=true:=by omega
private theorem z6:∀ i,0 ≤ i → i < 0 → Z 6 i=true:=by omega
private theorem z7:∀ i,0 ≤ i → i < 0 → Z 7 i=true:=by omega
private theorem z8:∀ i,0 ≤ i → i < 0 → Z 8 i=true:=by omega
theorem checked (s:Nat) (hs:s ≤ 8):∀ i < NN s,bar true dom_63 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
  · exact z7 i (Nat.zero_le i) hi
  · exact z8 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_63 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked:span RootG 4 5=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 8) (h:RunD true dom_63 goalM s xsM):False:=by
  have hmin:5 ≤ s:=by have hl:=run_len h;change 6 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_63 roots_63 goal_63_0 9:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_63_0
theorem lowS_63_0:Lower true dom_63 roots_63 goal_63_0 9:=S_63_0.noCircuit

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel

theorem signed_to_mono6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (wit : Circuit) (hwm : Monotone2 wit) (hws : wit.size ≤ lb + 1)
    (hwe : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = f x)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hT0 : T.testBit 0 = false)
    (hncT : ¬ IsConst dom_63 T)
    (hS : Lower true dom_63 roots_63 T lb) :
    ∀ s : ℕ, HasCircuitSize 6 f s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x := by
  rintro s ⟨C, hfan, hsz, hev⟩
  by_cases hhas : ∃ g ∈ C.gates, isNotGate g = true
  · obtain ⟨g, hg, hgn⟩ := hhas
    have hsup0 : ∀ v ∈ roots_63, Avail true mask256 roots_63 v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
    obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach true C.gates roots_63 hfan (fun h => Bool.noConfusion h) 0 roots_63 roots_63 rfl hsup0
    set out := (execN C.gates roots_63).getD C.output 0
    have hout : out &&& dom_63 = T &&& dom_63 := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hlt : r < 64
      · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
        have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
        have h2 := congrArg (fun l => l.getD C.output false) h1
        rw [roots_63_bits ⟨r, hlt⟩] at h2
        have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
          simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
        rw [hgd] at h2
        exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
      · have hd : dom_63.testBit r = false := by
          apply Nat.testBit_lt_two_pow
          have h64 : dom_63 < 2 ^ 64 := by decide
          exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
        rw [hd, Bool.and_false, Bool.and_false]
    have hav_out : Avail true mask256 bank out := by
      by_cases hi : C.output < (execN C.gates roots_63).length
      · exact hsup _ (getD_mem hi)
      · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hd63 : dom_63 &&& mask256 = dom_63 := by decide
    have hm256 : mask256 &&& mask256 = mask256 := by decide
    have hm0 : mask256.testBit 0 = true := by decide
    have hR0 : roots_63.all (fun r => !r.testBit 0) = true := by decide
    have hout0 : out.testBit 0 = false := by
      have h0 := congrArg (fun v => v.testBit 0) hout
      have hd0 : dom_63.testBit 0 = true := dom_63_lt ⟨0, by omega⟩
      simp only [Nat.testBit_and, hd0, Bool.and_true, hT0] at h0
      exact h0
    have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
      rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
    have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by
      rcases hc with h0 | h1
      · exact Or.inl (houtm.symm.trans h0)
      · exact Or.inr (houtm.symm.trans h1))
    have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
      rcases hc with h0 | h1
      · exact Or.inl (by rw [h0]; simp)
      · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
    obtain ⟨s0, ws, hs0, _, hws_sub, hrun⟩ := reach_to_run hm256 hm0 hout0 hR0 hnc_256 hr hav_out
    have hws63 : ∀ w ∈ ws, Avail true dom_63 roots_63 w := fun w hw => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws_sub w hw)
      exact Or.inr (Or.inl ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩)
    obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach true dom_63 roots_63 0 roots_63 from rfl) hws63
    have hL := hS q next hq (avail_of_eq houtm hav_q)
    have hlt := countP_not_lt hg hgn
    have hsz' : C.gates.length ≤ s := hsz
    exact ⟨wit, hwm, le_trans hws (by omega), hwe⟩
  · refine ⟨C, ?_, hsz, hev⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨g, hg, by simp [isNotGate, h]⟩ hhas

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩], 15⟩
theorem wit_mono : PEqualNP.MetaComplexity.Monotone2 wit := by simp [wit, PEqualNP.MetaComplexity.Monotone2]
theorem wit_sz : wit.size ≤ 9 + 1 := by decide
theorem wit_ev : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4241017032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) x := by decide +kernel
theorem hT6 : ∀ r : Fin 64, goal_63_0.testBit r.val = (fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4241017032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) (pt6 r.val) := by decide +kernel
theorem main : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4241017032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276677352 * 2 ^ 32 + 4241017032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  signed_to_mono6 (fun x : Fin 6 → Bool => Nat.testBit (4276677352 * 2 ^ 32 + 4241017032) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) goal_63_0 9 wit wit_mono wit_sz wit_ev hT6 (by decide) (by unfold IsConst; decide) lowS_63_0
end PEqualNP.Outside.V_meta_77006__k10.Certificate

namespace PEqualNP.Outside.V_meta_77006__k10.Mono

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

abbrev W := BitVec 108

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 54 := ((x >>> 54) &&& ~~~x).setWidth 54

def cuts (ws : List W) : BitVec 54 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 54) ++ (0 : BitVec 54)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W := [0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]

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

def differs (i : Fin 54) (w : W) : Prop :=
  w.getLsbD (54 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 54) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (54 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (54 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 54, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 54) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 108 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 54)[j]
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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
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
  z == 0 || z == BitVec.allOnes 108 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 108) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 108) :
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
    · exact ⟨BitVec.allOnes 108, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 108 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 108 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 108 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 108 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 108) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 108 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w ∈ (a :: b :: r) then false else
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (fresh : z ∉ (a :: b :: r)) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp only [if_neg fresh]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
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
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have fresh : z ∉ (a :: b :: r) := fun hz => hout (List.mem_toFinset.mpr ((perm.mem_iff).mpr hz))
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop fresh hk (by omega) (by omega) (cuts_full hl)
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

theorem search_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps goal n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps goal n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hl', optimized_complete n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

def full (x : Fin 6 → Bool) := (18368189366624897224 : ℕ).testBit (tableIndex x)
def inputAt (k : Fin 108) (i : Fin 6) := bit k (rawInputs.getD i.val 0)
theorem input_rows (k : Fin 108) : rawInputs.map (bit k) = List.ofFn (inputAt k) := by
  revert k
  decide +kernel
theorem goal_rows (k : Fin 108) : bit k goal = full (inputAt k) := by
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

def rootTest (next : ℕ → List W → Bool) := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 10) && (cuts ws == -1) && next (10-ws.length) ws

set_option maxRecDepth 32000 in
theorem rootOnly (next : ℕ → List W → Bool) : rootTest next = next 4 inputs := by
  change (next 4 inputs || false) = next 4 inputs
  exact Bool.or_false _

def job (i : Nat) : Bool :=
  match (pairs inputs)[i]? with
  | some (a,b,r) => dispatch 4 (optimized 8) a b r
  | none => false

def oneOp (a b : W) (r : List W) (w : W) : Bool :=
  if w ∈ (a :: b :: r) then false else
  let ex := 4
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

theorem joinJobs (i : Nat) (ok : ∀ j : Fin 2, subJob i j = false) : job i = false := by
  unfold job
  cases hp : (pairs inputs)[i]? with
  | none => rfl
  | some e =>
    obtain ⟨a,b,r⟩ := e
    change (ops a b).any (oneOp a b r) = false
    apply List.any_eq_false.mpr
    intro w hw
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hw
    have hj' : j < 2 := hj
    have h := ok ⟨j,hj'⟩
    change subJob i j = false at h
    unfold subJob at h
    rw [hp] at h
    change (match (ops a b)[j]? with | some u => oneOp a b r u | none => false) = false at h
    rw [List.getElem?_eq_getElem hj,eq] at h
    exact fun ht => Bool.noConfusion (h.symm.trans ht)

def pairJob (left ex : Nat) (bank : List W) (i : Nat) : Bool :=
  match (pairs bank)[i]? with
  | some (a,b,r) => dispatch ex (optimized left) a b r
  | none => false

def abstractPair (next : ℕ → List W → Bool) (ex : Nat) (bank : List W) (i : Nat) : Bool :=
  match (pairs bank)[i]? with
  | some (a,b,r) => dispatch ex next a b r
  | none => false

theorem excludeSecond (d ex : Nat) (bank : List W) (ng : (bank == [goal]) = false)
    (ok : ∀ i : Fin (pairs bank).length, pairJob d ex bank i = false) :
    optimized (d+1) ex bank = false := by
  simp only [optimized,ng,Bool.false_or]
  apply List.any_eq_false.mpr
  intro e hm
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hm
  have h := ok ⟨i,hi⟩
  change pairJob d ex bank i = false at h
  unfold pairJob at h
  rw [List.getElem?_eq_getElem hi,eq] at h
  rcases e with ⟨a,b,r⟩
  exact fun hh => Bool.noConfusion (h.symm.trans hh)
def evalOne (next : ℕ → List W → Bool) (a b : W) (r : List W) (w : W) : Bool :=
  if w ∈ (a :: b :: r) then false else
  let ex := 4
  let cov := sep w ||| cuts r
  ((cov == -1) && next ex (w :: r)) ||
    ((ex != 0) && (((cov ||| sep a == -1) && next (ex-1) (w :: a :: r)) ||
                    ((cov ||| sep b == -1) && next (ex-1) (w :: b :: r)))) ||
    ((ex ≥ 2) && (cov ||| sep a ||| sep b == -1) && next (ex-2) (w :: a :: b :: r))

def evalSub (next : ℕ → List W → Bool) (i j : Nat) : Bool :=
  match (pairs inputs)[i]? with
  | some (a,b,r) => match (ops a b)[j]? with
    | some w => evalOne next a b r w
    | none => false
  | none => false

def node0 : List W := [0x7fc0000000000000, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j0 : pairJob 7 2 node0 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j1 : pairJob 7 2 node0 1 = false := by decide +kernel
def dp0p2u0v2 : List W := [0x0, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u0v2Done : optimized 7 1 dp0p2u0v2 = false := by decide +kernel
def dp0p2u0v3 : List W := [0x0, 0x7fc0000000000000, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u0v3Done : optimized 7 0 dp0p2u0v3 = false := by decide +kernel
def dp0p2u1v0 : List W := [0x7fffe00ffffd269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u1v0R0 : ∀ i : Fin 8, pairJob 6 2 dp0p2u1v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u1v0R1 : ∀ i : Fin 4, pairJob 6 2 dp0p2u1v0 (8+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u1v0R2 : ∀ i : Fin 3, pairJob 6 2 dp0p2u1v0 (12+i.val) = false := by decide +kernel
theorem dp0p2u1v0Done : optimized 7 2 dp0p2u1v0 = false := by
  apply excludeSecond 6 2 dp0p2u1v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 8
  · have e := dp0p2u1v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp0p2u1v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 12
  · have e := dp0p2u1v0R1 ⟨i.val-8,by omega⟩
    change pairJob 6 2 dp0p2u1v0 (8+(i.val-8)) = false at e
    rwa [show 8+(i.val-8) = i.val by omega] at e
  have e := dp0p2u1v0R2 ⟨i.val-12,by omega⟩
  change pairJob 6 2 dp0p2u1v0 (12+(i.val-12)) = false at e
  rwa [show 12+(i.val-12) = i.val by omega] at e
def dp0p2u1v1 : List W := [0x7fffe00ffffd269349a4d2693, 0x7fc0000000000000, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u1v1Done : optimized 7 1 dp0p2u1v1 = false := by decide +kernel
def dp0p2u1v2 : List W := [0x7fffe00ffffd269349a4d2693, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u1v2Done : optimized 7 1 dp0p2u1v2 = false := by decide +kernel
def dp0p2u1v3 : List W := [0x7fffe00ffffd269349a4d2693, 0x7fc0000000000000, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2u1v3Done : optimized 7 0 dp0p2u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p2Only (next : ℕ → List W → Bool) (h0 : next 1 dp0p2u0v2 = false) (h1 : next 0 dp0p2u0v3 = false) (h2 : next 2 dp0p2u1v0 = false) (h3 : next 1 dp0p2u1v1 = false) (h4 : next 1 dp0p2u1v2 = false) (h5 : next 0 dp0p2u1v3 = false) : abstractPair next 2 node0 2 = false := by
  change (((false || (false || next 1 dp0p2u0v2)) || next 0 dp0p2u0v3) || (((next 2 dp0p2u1v0 || (next 1 dp0p2u1v1 || next 1 dp0p2u1v2)) || next 0 dp0p2u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, h5, Bool.or_false]
theorem node0j2 : pairJob 7 2 node0 2 = false := dp0p2Only (optimized 7) dp0p2u0v2Done dp0p2u0v3Done dp0p2u1v0Done dp0p2u1v1Done dp0p2u1v2Done dp0p2u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j3 : pairJob 7 2 node0 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j4 : pairJob 7 2 node0 4 = false := by decide +kernel
def dp0p5u0v2 : List W := [0x0, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u0v2Done : optimized 7 1 dp0p5u0v2 = false := by decide +kernel
def dp0p5u0v3 : List W := [0x0, 0x7fc0000000000000, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u0v3Done : optimized 7 0 dp0p5u0v3 = false := by decide +kernel
def dp0p5u1v0 : List W := [0xffffc0000007fff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u1v0R0 : ∀ i : Fin 10, pairJob 6 2 dp0p5u1v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u1v0R1 : ∀ i : Fin 5, pairJob 6 2 dp0p5u1v0 (10+i.val) = false := by decide +kernel
theorem dp0p5u1v0Done : optimized 7 2 dp0p5u1v0 = false := by
  apply excludeSecond 6 2 dp0p5u1v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 10
  · have e := dp0p5u1v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp0p5u1v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp0p5u1v0R1 ⟨i.val-10,by omega⟩
  change pairJob 6 2 dp0p5u1v0 (10+(i.val-10)) = false at e
  rwa [show 10+(i.val-10) = i.val by omega] at e
def dp0p5u1v1 : List W := [0xffffc0000007fff1f8fc7e3f1f8, 0x7fc0000000000000, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u1v1Done : optimized 7 1 dp0p5u1v1 = false := by decide +kernel
def dp0p5u1v2 : List W := [0xffffc0000007fff1f8fc7e3f1f8, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u1v2Done : optimized 7 1 dp0p5u1v2 = false := by decide +kernel
def dp0p5u1v3 : List W := [0xffffc0000007fff1f8fc7e3f1f8, 0x7fc0000000000000, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5u1v3Done : optimized 7 0 dp0p5u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p5Only (next : ℕ → List W → Bool) (h0 : next 1 dp0p5u0v2 = false) (h1 : next 0 dp0p5u0v3 = false) (h2 : next 2 dp0p5u1v0 = false) (h3 : next 1 dp0p5u1v1 = false) (h4 : next 1 dp0p5u1v2 = false) (h5 : next 0 dp0p5u1v3 = false) : abstractPair next 2 node0 5 = false := by
  change (((false || (false || next 1 dp0p5u0v2)) || next 0 dp0p5u0v3) || (((next 2 dp0p5u1v0 || (next 1 dp0p5u1v1 || next 1 dp0p5u1v2)) || next 0 dp0p5u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, h5, Bool.or_false]
theorem node0j5 : pairJob 7 2 node0 5 = false := dp0p5Only (optimized 7) dp0p5u0v2Done dp0p5u0v3Done dp0p5u1v0Done dp0p5u1v1Done dp0p5u1v2Done dp0p5u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j6 : pairJob 7 2 node0 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j7 : pairJob 7 2 node0 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j8 : pairJob 7 2 node0 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j9 : pairJob 7 2 node0 9 = false := by decide +kernel
def dp0p10u0v0 : List W := [0xffffc0000000004020100804020, 0x7fc0000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R0 : ∀ i : Fin 1, pairJob 6 2 dp0p10u0v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R1 : ∀ i : Fin 2, pairJob 6 2 dp0p10u0v0 (1+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R2 : ∀ i : Fin 1, pairJob 6 2 dp0p10u0v0 (3+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R3 : ∀ i : Fin 2, pairJob 6 2 dp0p10u0v0 (4+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R4 : ∀ i : Fin 1, pairJob 6 2 dp0p10u0v0 (6+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R5 : ∀ i : Fin 5, pairJob 6 2 dp0p10u0v0 (7+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v0R6 : ∀ i : Fin 3, pairJob 6 2 dp0p10u0v0 (12+i.val) = false := by decide +kernel
theorem dp0p10u0v0Done : optimized 7 2 dp0p10u0v0 = false := by
  apply excludeSecond 6 2 dp0p10u0v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 1
  · have e := dp0p10u0v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp0p10u0v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 3
  · have e := dp0p10u0v0R1 ⟨i.val-1,by omega⟩
    change pairJob 6 2 dp0p10u0v0 (1+(i.val-1)) = false at e
    rwa [show 1+(i.val-1) = i.val by omega] at e
  by_cases h2 : i.val < 4
  · have e := dp0p10u0v0R2 ⟨i.val-3,by omega⟩
    change pairJob 6 2 dp0p10u0v0 (3+(i.val-3)) = false at e
    rwa [show 3+(i.val-3) = i.val by omega] at e
  by_cases h3 : i.val < 6
  · have e := dp0p10u0v0R3 ⟨i.val-4,by omega⟩
    change pairJob 6 2 dp0p10u0v0 (4+(i.val-4)) = false at e
    rwa [show 4+(i.val-4) = i.val by omega] at e
  by_cases h4 : i.val < 7
  · have e := dp0p10u0v0R4 ⟨i.val-6,by omega⟩
    change pairJob 6 2 dp0p10u0v0 (6+(i.val-6)) = false at e
    rwa [show 6+(i.val-6) = i.val by omega] at e
  by_cases h5 : i.val < 12
  · have e := dp0p10u0v0R5 ⟨i.val-7,by omega⟩
    change pairJob 6 2 dp0p10u0v0 (7+(i.val-7)) = false at e
    rwa [show 7+(i.val-7) = i.val by omega] at e
  have e := dp0p10u0v0R6 ⟨i.val-12,by omega⟩
  change pairJob 6 2 dp0p10u0v0 (12+(i.val-12)) = false at e
  rwa [show 12+(i.val-12) = i.val by omega] at e
def dp0p10u0v1 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x7fc0000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v1R0 : ∀ i : Fin 12, pairJob 6 1 dp0p10u0v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v1R1 : ∀ i : Fin 9, pairJob 6 1 dp0p10u0v1 (12+i.val) = false := by decide +kernel
theorem dp0p10u0v1Done : optimized 7 1 dp0p10u0v1 = false := by
  apply excludeSecond 6 1 dp0p10u0v1 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 12
  · have e := dp0p10u0v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp0p10u0v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp0p10u0v1R1 ⟨i.val-12,by omega⟩
  change pairJob 6 1 dp0p10u0v1 (12+(i.val-12)) = false at e
  rwa [show 12+(i.val-12) = i.val by omega] at e
def dp0p10u0v2 : List W := [0xffffc0000000004020100804020, 0xffffc000000003f1f8fc7e3f1f8, 0x7fc0000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v2Done : optimized 7 1 dp0p10u0v2 = false := by decide +kernel
def dp0p10u0v3 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x7fc0000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u0v3Done : optimized 7 0 dp0p10u0v3 = false := by decide +kernel
def dp0p10u1v3 : List W := [0xffffc0000007fffffffffffffff, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x7fc0000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10u1v3Done : optimized 7 0 dp0p10u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp0p10Only (next : ℕ → List W → Bool) (h0 : next 2 dp0p10u0v0 = false) (h1 : next 1 dp0p10u0v1 = false) (h2 : next 1 dp0p10u0v2 = false) (h3 : next 0 dp0p10u0v3 = false) (h4 : next 0 dp0p10u1v3 = false) : abstractPair next 2 node0 10 = false := by
  change (((next 2 dp0p10u0v0 || (next 1 dp0p10u0v1 || next 1 dp0p10u0v2)) || next 0 dp0p10u0v3) || (((false || (false || false)) || next 0 dp0p10u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, Bool.or_false]
theorem node0j10 : pairJob 7 2 node0 10 = false := dp0p10Only (optimized 7) dp0p10u0v0Done dp0p10u0v1Done dp0p10u0v2Done dp0p10u0v3Done dp0p10u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j11 : pairJob 7 2 node0 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j12 : pairJob 7 2 node0 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j13 : pairJob 7 2 node0 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j14 : pairJob 7 2 node0 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j15 : pairJob 7 2 node0 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j16 : pairJob 7 2 node0 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j17 : pairJob 7 2 node0 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j18 : pairJob 7 2 node0 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j19 : pairJob 7 2 node0 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node0j20 : pairJob 7 2 node0 20 = false := by decide +kernel
theorem node0Done : optimized 8 2 node0 = false := by
  apply excludeSecond 7 2 node0 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node0j0
  · exact node0j1
  · exact node0j2
  · exact node0j3
  · exact node0j4
  · exact node0j5
  · exact node0j6
  · exact node0j7
  · exact node0j8
  · exact node0j9
  · exact node0j10
  · exact node0j11
  · exact node0j12
  · exact node0j13
  · exact node0j14
  · exact node0j15
  · exact node0j16
  · exact node0j17
  · exact node0j18
  · exact node0j19
  · exact node0j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble0_0 (next : ℕ → List W → Bool) (h0 : next 2 node0 = false) : evalSub next 0 0 = false := by
  change ((false || (false || false)) || next 2 node0) = false
  simp only [h0, Bool.or_false]
theorem sub0_0 : subJob 0 0 = false :=
  assemble0_0 (optimized 8) node0Done

def node1 : List W := [0xffffc01ffffffcde6f379bcde6f, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j0 : pairJob 7 2 node1 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j1 : pairJob 7 2 node1 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j2 : pairJob 7 2 node1 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j3 : pairJob 7 2 node1 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j4 : pairJob 7 2 node1 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j5 : pairJob 7 2 node1 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j6 : pairJob 7 2 node1 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j7 : pairJob 7 2 node1 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j8 : pairJob 7 2 node1 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j9 : pairJob 7 2 node1 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j10 : pairJob 7 2 node1 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j11 : pairJob 7 2 node1 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j12 : pairJob 7 2 node1 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j13 : pairJob 7 2 node1 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j14 : pairJob 7 2 node1 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j15 : pairJob 7 2 node1 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j16 : pairJob 7 2 node1 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j17 : pairJob 7 2 node1 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j18 : pairJob 7 2 node1 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j19 : pairJob 7 2 node1 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node1j20 : pairJob 7 2 node1 20 = false := by decide +kernel
theorem node1Done : optimized 8 2 node1 = false := by
  apply excludeSecond 7 2 node1 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node1j0
  · exact node1j1
  · exact node1j2
  · exact node1j3
  · exact node1j4
  · exact node1j5
  · exact node1j6
  · exact node1j7
  · exact node1j8
  · exact node1j9
  · exact node1j10
  · exact node1j11
  · exact node1j12
  · exact node1j13
  · exact node1j14
  · exact node1j15
  · exact node1j16
  · exact node1j17
  · exact node1j18
  · exact node1j19
  · exact node1j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble0_1 (next : ℕ → List W → Bool) (h0 : next 2 node1 = false) : evalSub next 0 1 = false := by
  change ((false || (false || false)) || next 2 node1) = false
  simp only [h0, Bool.or_false]
theorem sub0_1 : subJob 0 1 = false :=
  assemble0_1 (optimized 8) node1Done
theorem done0 : job 0 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub0_0
  · exact sub0_1

def node2 : List W := [0x7fc00000000006030180c0603, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j0 : pairJob 7 2 node2 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j1 : pairJob 7 2 node2 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j2 : pairJob 7 2 node2 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j3 : pairJob 7 2 node2 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j4 : pairJob 7 2 node2 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j5 : pairJob 7 2 node2 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j6 : pairJob 7 2 node2 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j7 : pairJob 7 2 node2 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j8 : pairJob 7 2 node2 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j9 : pairJob 7 2 node2 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j10 : pairJob 7 2 node2 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j11 : pairJob 7 2 node2 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j12 : pairJob 7 2 node2 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j13 : pairJob 7 2 node2 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j14 : pairJob 7 2 node2 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j15 : pairJob 7 2 node2 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j16 : pairJob 7 2 node2 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j17 : pairJob 7 2 node2 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j18 : pairJob 7 2 node2 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j19 : pairJob 7 2 node2 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node2j20 : pairJob 7 2 node2 20 = false := by decide +kernel
theorem node2Done : optimized 8 2 node2 = false := by
  apply excludeSecond 7 2 node2 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node2j0
  · exact node2j1
  · exact node2j2
  · exact node2j3
  · exact node2j4
  · exact node2j5
  · exact node2j6
  · exact node2j7
  · exact node2j8
  · exact node2j9
  · exact node2j10
  · exact node2j11
  · exact node2j12
  · exact node2j13
  · exact node2j14
  · exact node2j15
  · exact node2j16
  · exact node2j17
  · exact node2j18
  · exact node2j19
  · exact node2j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble1_0 (next : ℕ → List W → Bool) (h0 : next 2 node2 = false) : evalSub next 1 0 = false := by
  change ((false || (false || false)) || next 2 node2) = false
  simp only [h0, Bool.or_false]
theorem sub1_0 : subJob 1 0 = false :=
  assemble1_0 (optimized 8) node2Done

def node3 : List W := [0xffffffe00ffffd6eb75badd6eb7, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j0 : pairJob 7 2 node3 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j1 : pairJob 7 2 node3 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j2 : pairJob 7 2 node3 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j3 : pairJob 7 2 node3 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j4 : pairJob 7 2 node3 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j5 : pairJob 7 2 node3 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j6 : pairJob 7 2 node3 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j7 : pairJob 7 2 node3 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j8 : pairJob 7 2 node3 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j9 : pairJob 7 2 node3 9 = false := by decide +kernel
def dp3p10u0v0 : List W := [0xffffc0000000004020100804020, 0xffffffe00ffffd6eb75badd6eb7, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u0v0R0 : ∀ i : Fin 6, pairJob 6 2 dp3p10u0v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u0v0R1 : ∀ i : Fin 4, pairJob 6 2 dp3p10u0v0 (6+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u0v0R2 : ∀ i : Fin 5, pairJob 6 2 dp3p10u0v0 (10+i.val) = false := by decide +kernel
theorem dp3p10u0v0Done : optimized 7 2 dp3p10u0v0 = false := by
  apply excludeSecond 6 2 dp3p10u0v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 6
  · have e := dp3p10u0v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp3p10u0v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 10
  · have e := dp3p10u0v0R1 ⟨i.val-6,by omega⟩
    change pairJob 6 2 dp3p10u0v0 (6+(i.val-6)) = false at e
    rwa [show 6+(i.val-6) = i.val by omega] at e
  have e := dp3p10u0v0R2 ⟨i.val-10,by omega⟩
  change pairJob 6 2 dp3p10u0v0 (10+(i.val-10)) = false at e
  rwa [show 10+(i.val-10) = i.val by omega] at e
def dp3p10u0v1 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0xffffffe00ffffd6eb75badd6eb7, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u0v1Done : optimized 7 1 dp3p10u0v1 = false := by decide +kernel
def dp3p10u0v2 : List W := [0xffffc0000000004020100804020, 0xffffc000000003f1f8fc7e3f1f8, 0xffffffe00ffffd6eb75badd6eb7, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u0v2Done : optimized 7 1 dp3p10u0v2 = false := by decide +kernel
def dp3p10u0v3 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0xffffffe00ffffd6eb75badd6eb7, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u0v3Done : optimized 7 0 dp3p10u0v3 = false := by decide +kernel
def dp3p10u1v3 : List W := [0xffffc0000007fffffffffffffff, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0xffffffe00ffffd6eb75badd6eb7, 0x7fffe00ff801269349a4d2693, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10u1v3Done : optimized 7 0 dp3p10u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp3p10Only (next : ℕ → List W → Bool) (h0 : next 2 dp3p10u0v0 = false) (h1 : next 1 dp3p10u0v1 = false) (h2 : next 1 dp3p10u0v2 = false) (h3 : next 0 dp3p10u0v3 = false) (h4 : next 0 dp3p10u1v3 = false) : abstractPair next 2 node3 10 = false := by
  change (((next 2 dp3p10u0v0 || (next 1 dp3p10u0v1 || next 1 dp3p10u0v2)) || next 0 dp3p10u0v3) || (((false || (false || false)) || next 0 dp3p10u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, Bool.or_false]
theorem node3j10 : pairJob 7 2 node3 10 = false := dp3p10Only (optimized 7) dp3p10u0v0Done dp3p10u0v1Done dp3p10u0v2Done dp3p10u0v3Done dp3p10u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j11 : pairJob 7 2 node3 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j12 : pairJob 7 2 node3 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j13 : pairJob 7 2 node3 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j14 : pairJob 7 2 node3 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j15 : pairJob 7 2 node3 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j16 : pairJob 7 2 node3 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j17 : pairJob 7 2 node3 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j18 : pairJob 7 2 node3 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j19 : pairJob 7 2 node3 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node3j20 : pairJob 7 2 node3 20 = false := by decide +kernel
theorem node3Done : optimized 8 2 node3 = false := by
  apply excludeSecond 7 2 node3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node3j0
  · exact node3j1
  · exact node3j2
  · exact node3j3
  · exact node3j4
  · exact node3j5
  · exact node3j6
  · exact node3j7
  · exact node3j8
  · exact node3j9
  · exact node3j10
  · exact node3j11
  · exact node3j12
  · exact node3j13
  · exact node3j14
  · exact node3j15
  · exact node3j16
  · exact node3j17
  · exact node3j18
  · exact node3j19
  · exact node3j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble1_1 (next : ℕ → List W → Bool) (h0 : next 2 node3 = false) : evalSub next 1 1 = false := by
  change ((false || (false || false)) || next 2 node3) = false
  simp only [h0, Bool.or_false]
theorem sub1_1 : subJob 1 1 = false :=
  assemble1_1 (optimized 8) node3Done
theorem done1 : job 1 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub1_0
  · exact sub1_1

def node4 : List W := [0xff8000000000000a05028140a05, 0xffffc0000007fc4e271389c4e27, 0xff803ffff000023b1d8ec763b1d, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j0 : pairJob 7 2 node4 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j1 : pairJob 7 2 node4 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j2 : pairJob 7 2 node4 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j3 : pairJob 7 2 node4 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j4 : pairJob 7 2 node4 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j5 : pairJob 7 2 node4 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j6 : pairJob 7 2 node4 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j7 : pairJob 7 2 node4 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j8 : pairJob 7 2 node4 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j9 : pairJob 7 2 node4 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j10 : pairJob 7 2 node4 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j11 : pairJob 7 2 node4 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j12 : pairJob 7 2 node4 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j13 : pairJob 7 2 node4 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j14 : pairJob 7 2 node4 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j15 : pairJob 7 2 node4 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j16 : pairJob 7 2 node4 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j17 : pairJob 7 2 node4 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j18 : pairJob 7 2 node4 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j19 : pairJob 7 2 node4 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node4j20 : pairJob 7 2 node4 20 = false := by decide +kernel
theorem node4Done : optimized 8 2 node4 = false := by
  apply excludeSecond 7 2 node4 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node4j0
  · exact node4j1
  · exact node4j2
  · exact node4j3
  · exact node4j4
  · exact node4j5
  · exact node4j6
  · exact node4j7
  · exact node4j8
  · exact node4j9
  · exact node4j10
  · exact node4j11
  · exact node4j12
  · exact node4j13
  · exact node4j14
  · exact node4j15
  · exact node4j16
  · exact node4j17
  · exact node4j18
  · exact node4j19
  · exact node4j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble2_0 (next : ℕ → List W → Bool) (h0 : next 2 node4 = false) : evalSub next 2 0 = false := by
  change ((false || (false || false)) || next 2 node4) = false
  simp only [h0, Bool.or_false]
theorem sub2_0 : subJob 2 0 = false :=
  assemble2_0 (optimized 8) node4Done

def node5 : List W := [0xfffffffff007fe7f3f9fcfe7f3f, 0xffffc0000007fc4e271389c4e27, 0xff803ffff000023b1d8ec763b1d, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j0 : pairJob 7 2 node5 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j1 : pairJob 7 2 node5 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j2 : pairJob 7 2 node5 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j3 : pairJob 7 2 node5 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j4 : pairJob 7 2 node5 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j5 : pairJob 7 2 node5 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j6 : pairJob 7 2 node5 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j7 : pairJob 7 2 node5 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j8 : pairJob 7 2 node5 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j9 : pairJob 7 2 node5 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j10 : pairJob 7 2 node5 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j11 : pairJob 7 2 node5 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j12 : pairJob 7 2 node5 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j13 : pairJob 7 2 node5 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j14 : pairJob 7 2 node5 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j15 : pairJob 7 2 node5 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j16 : pairJob 7 2 node5 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j17 : pairJob 7 2 node5 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j18 : pairJob 7 2 node5 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j19 : pairJob 7 2 node5 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node5j20 : pairJob 7 2 node5 20 = false := by decide +kernel
theorem node5Done : optimized 8 2 node5 = false := by
  apply excludeSecond 7 2 node5 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node5j0
  · exact node5j1
  · exact node5j2
  · exact node5j3
  · exact node5j4
  · exact node5j5
  · exact node5j6
  · exact node5j7
  · exact node5j8
  · exact node5j9
  · exact node5j10
  · exact node5j11
  · exact node5j12
  · exact node5j13
  · exact node5j14
  · exact node5j15
  · exact node5j16
  · exact node5j17
  · exact node5j18
  · exact node5j19
  · exact node5j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble2_1 (next : ℕ → List W → Bool) (h0 : next 2 node5 = false) : evalSub next 2 1 = false := by
  change ((false || (false || false)) || next 2 node5) = false
  simp only [h0, Bool.or_false]
theorem sub2_1 : subJob 2 1 = false :=
  assemble2_1 (optimized 8) node5Done
theorem done2 : job 2 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub2_0
  · exact sub2_1

def node6 : List W := [0x4c26130984c26, 0xffffc0000007fc4e271389c4e27, 0x3ffff00003cde6f379bcde6, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j0 : pairJob 7 2 node6 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j1 : pairJob 7 2 node6 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j2 : pairJob 7 2 node6 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j3 : pairJob 7 2 node6 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j4 : pairJob 7 2 node6 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j5 : pairJob 7 2 node6 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j6 : pairJob 7 2 node6 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j7 : pairJob 7 2 node6 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j8 : pairJob 7 2 node6 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j9 : pairJob 7 2 node6 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j10 : pairJob 7 2 node6 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j11 : pairJob 7 2 node6 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j12 : pairJob 7 2 node6 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j13 : pairJob 7 2 node6 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j14 : pairJob 7 2 node6 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j15 : pairJob 7 2 node6 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j16 : pairJob 7 2 node6 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j17 : pairJob 7 2 node6 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j18 : pairJob 7 2 node6 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j19 : pairJob 7 2 node6 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node6j20 : pairJob 7 2 node6 20 = false := by decide +kernel
theorem node6Done : optimized 8 2 node6 = false := by
  apply excludeSecond 7 2 node6 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node6j0
  · exact node6j1
  · exact node6j2
  · exact node6j3
  · exact node6j4
  · exact node6j5
  · exact node6j6
  · exact node6j7
  · exact node6j8
  · exact node6j9
  · exact node6j10
  · exact node6j11
  · exact node6j12
  · exact node6j13
  · exact node6j14
  · exact node6j15
  · exact node6j16
  · exact node6j17
  · exact node6j18
  · exact node6j19
  · exact node6j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble3_0 (next : ℕ → List W → Bool) (h0 : next 2 node6 = false) : evalSub next 3 0 = false := by
  change ((false || (false || false)) || next 2 node6) = false
  simp only [h0, Bool.or_false]
theorem sub3_0 : subJob 3 0 = false :=
  assemble3_0 (optimized 8) node6Done

def node7 : List W := [0xfffffffff007ffcfe7f3f9fcfe7, 0xffffc0000007fc4e271389c4e27, 0x3ffff00003cde6f379bcde6, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j0 : pairJob 7 2 node7 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j1 : pairJob 7 2 node7 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j2 : pairJob 7 2 node7 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j3 : pairJob 7 2 node7 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j4 : pairJob 7 2 node7 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j5 : pairJob 7 2 node7 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j6 : pairJob 7 2 node7 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j7 : pairJob 7 2 node7 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j8 : pairJob 7 2 node7 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j9 : pairJob 7 2 node7 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j10 : pairJob 7 2 node7 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j11 : pairJob 7 2 node7 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j12 : pairJob 7 2 node7 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j13 : pairJob 7 2 node7 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j14 : pairJob 7 2 node7 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j15 : pairJob 7 2 node7 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j16 : pairJob 7 2 node7 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j17 : pairJob 7 2 node7 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j18 : pairJob 7 2 node7 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j19 : pairJob 7 2 node7 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node7j20 : pairJob 7 2 node7 20 = false := by decide +kernel
theorem node7Done : optimized 8 2 node7 = false := by
  apply excludeSecond 7 2 node7 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node7j0
  · exact node7j1
  · exact node7j2
  · exact node7j3
  · exact node7j4
  · exact node7j5
  · exact node7j6
  · exact node7j7
  · exact node7j8
  · exact node7j9
  · exact node7j10
  · exact node7j11
  · exact node7j12
  · exact node7j13
  · exact node7j14
  · exact node7j15
  · exact node7j16
  · exact node7j17
  · exact node7j18
  · exact node7j19
  · exact node7j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble3_1 (next : ℕ → List W → Bool) (h0 : next 2 node7 = false) : evalSub next 3 1 = false := by
  change ((false || (false || false)) || next 2 node7) = false
  simp only [h0, Bool.or_false]
theorem sub3_1 : subJob 3 1 = false :=
  assemble3_1 (optimized 8) node7Done
theorem done3 : job 3 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub3_0
  · exact sub3_1

def node8 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j0 : pairJob 7 3 node8 0 = false := by decide +kernel
def dp8p1u0v3 : List W := [0x0, 0xffffc0000000004020100804020, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u0v3Done : optimized 7 1 dp8p1u0v3 = false := by decide +kernel
def dp8p1u1v2 : List W := [0xffffc01ffffffcd068341a0d068, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v2R0 : ∀ i : Fin 3, pairJob 6 2 dp8p1u1v2 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v2R1 : ∀ i : Fin 4, pairJob 6 2 dp8p1u1v2 (3+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v2R2 : ∀ i : Fin 5, pairJob 6 2 dp8p1u1v2 (7+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v2R3 : ∀ i : Fin 3, pairJob 6 2 dp8p1u1v2 (12+i.val) = false := by decide +kernel
theorem dp8p1u1v2Done : optimized 7 2 dp8p1u1v2 = false := by
  apply excludeSecond 6 2 dp8p1u1v2 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 3
  · have e := dp8p1u1v2R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp8p1u1v2 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 7
  · have e := dp8p1u1v2R1 ⟨i.val-3,by omega⟩
    change pairJob 6 2 dp8p1u1v2 (3+(i.val-3)) = false at e
    rwa [show 3+(i.val-3) = i.val by omega] at e
  by_cases h2 : i.val < 12
  · have e := dp8p1u1v2R2 ⟨i.val-7,by omega⟩
    change pairJob 6 2 dp8p1u1v2 (7+(i.val-7)) = false at e
    rwa [show 7+(i.val-7) = i.val by omega] at e
  have e := dp8p1u1v2R3 ⟨i.val-12,by omega⟩
  change pairJob 6 2 dp8p1u1v2 (12+(i.val-12)) = false at e
  rwa [show 12+(i.val-12) = i.val by omega] at e
def dp8p1u1v3 : List W := [0xffffc01ffffffcd068341a0d068, 0xffffc0000000004020100804020, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v3R0 : ∀ i : Fin 10, pairJob 6 1 dp8p1u1v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v3R1 : ∀ i : Fin 1, pairJob 6 1 dp8p1u1v3 (10+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v3R2 : ∀ i : Fin 9, pairJob 6 1 dp8p1u1v3 (11+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1u1v3R3 : ∀ i : Fin 1, pairJob 6 1 dp8p1u1v3 (20+i.val) = false := by decide +kernel
theorem dp8p1u1v3Done : optimized 7 1 dp8p1u1v3 = false := by
  apply excludeSecond 6 1 dp8p1u1v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 10
  · have e := dp8p1u1v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp8p1u1v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 11
  · have e := dp8p1u1v3R1 ⟨i.val-10,by omega⟩
    change pairJob 6 1 dp8p1u1v3 (10+(i.val-10)) = false at e
    rwa [show 10+(i.val-10) = i.val by omega] at e
  by_cases h2 : i.val < 20
  · have e := dp8p1u1v3R2 ⟨i.val-11,by omega⟩
    change pairJob 6 1 dp8p1u1v3 (11+(i.val-11)) = false at e
    rwa [show 11+(i.val-11) = i.val by omega] at e
  have e := dp8p1u1v3R3 ⟨i.val-20,by omega⟩
  change pairJob 6 1 dp8p1u1v3 (20+(i.val-20)) = false at e
  rwa [show 20+(i.val-20) = i.val by omega] at e
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p1Only (next : ℕ → List W → Bool) (h0 : next 1 dp8p1u0v3 = false) (h1 : next 2 dp8p1u1v2 = false) (h2 : next 1 dp8p1u1v3 = false) : abstractPair next 3 node8 1 = false := by
  change (((false || (false || false)) || next 1 dp8p1u0v3) || (((false || (false || next 2 dp8p1u1v2)) || next 1 dp8p1u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node8j1 : pairJob 7 3 node8 1 = false := dp8p1Only (optimized 7) dp8p1u0v3Done dp8p1u1v2Done dp8p1u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j2 : pairJob 7 3 node8 2 = false := by decide +kernel
def dp8p3u0v3 : List W := [0xff8000000000000000000000000, 0xffffc0000000004020100804020, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p3u0v3R0 : ∀ i : Fin 5, pairJob 6 1 dp8p3u0v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p3u0v3R1 : ∀ i : Fin 9, pairJob 6 1 dp8p3u0v3 (5+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p3u0v3R2 : ∀ i : Fin 1, pairJob 6 1 dp8p3u0v3 (14+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p3u0v3R3 : ∀ i : Fin 6, pairJob 6 1 dp8p3u0v3 (15+i.val) = false := by decide +kernel
theorem dp8p3u0v3Done : optimized 7 1 dp8p3u0v3 = false := by
  apply excludeSecond 6 1 dp8p3u0v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 5
  · have e := dp8p3u0v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp8p3u0v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 14
  · have e := dp8p3u0v3R1 ⟨i.val-5,by omega⟩
    change pairJob 6 1 dp8p3u0v3 (5+(i.val-5)) = false at e
    rwa [show 5+(i.val-5) = i.val by omega] at e
  by_cases h2 : i.val < 15
  · have e := dp8p3u0v3R2 ⟨i.val-14,by omega⟩
    change pairJob 6 1 dp8p3u0v3 (14+(i.val-14)) = false at e
    rwa [show 14+(i.val-14) = i.val by omega] at e
  have e := dp8p3u0v3R3 ⟨i.val-15,by omega⟩
  change pairJob 6 1 dp8p3u0v3 (15+(i.val-15)) = false at e
  rwa [show 15+(i.val-15) = i.val by omega] at e
def dp8p3u1v3 : List W := [0xfffffffff000027b3d9ecf67b3d, 0xffffc0000000004020100804020, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p3u1v3Done : optimized 7 1 dp8p3u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p3Only (next : ℕ → List W → Bool) (h0 : next 1 dp8p3u0v3 = false) (h1 : next 1 dp8p3u1v3 = false) : abstractPair next 3 node8 3 = false := by
  change (((false || (false || false)) || next 1 dp8p3u0v3) || (((false || (false || false)) || next 1 dp8p3u1v3) || false)) = false
  simp only [h0, h1, Bool.or_false]
theorem node8j3 : pairJob 7 3 node8 3 = false := dp8p3Only (optimized 7) dp8p3u0v3Done dp8p3u1v3Done
def dp8p4u0v3 : List W := [0x4020100804020, 0xffffc0000000004020100804020, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u0v3Done : optimized 7 1 dp8p4u0v3 = false := by decide +kernel
def dp8p4u1v1 : List W := [0xfffffffff00003cde6f379bcde6, 0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u1v1R0 : ∀ i : Fin 4, pairJob 6 2 dp8p4u1v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u1v1R1 : ∀ i : Fin 2, pairJob 6 2 dp8p4u1v1 (4+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u1v1R2 : ∀ i : Fin 3, pairJob 6 2 dp8p4u1v1 (6+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u1v1R3 : ∀ i : Fin 1, pairJob 6 2 dp8p4u1v1 (9+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u1v1R4 : ∀ i : Fin 5, pairJob 6 2 dp8p4u1v1 (10+i.val) = false := by decide +kernel
theorem dp8p4u1v1Done : optimized 7 2 dp8p4u1v1 = false := by
  apply excludeSecond 6 2 dp8p4u1v1 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 4
  · have e := dp8p4u1v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp8p4u1v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 6
  · have e := dp8p4u1v1R1 ⟨i.val-4,by omega⟩
    change pairJob 6 2 dp8p4u1v1 (4+(i.val-4)) = false at e
    rwa [show 4+(i.val-4) = i.val by omega] at e
  by_cases h2 : i.val < 9
  · have e := dp8p4u1v1R2 ⟨i.val-6,by omega⟩
    change pairJob 6 2 dp8p4u1v1 (6+(i.val-6)) = false at e
    rwa [show 6+(i.val-6) = i.val by omega] at e
  by_cases h3 : i.val < 10
  · have e := dp8p4u1v1R3 ⟨i.val-9,by omega⟩
    change pairJob 6 2 dp8p4u1v1 (9+(i.val-9)) = false at e
    rwa [show 9+(i.val-9) = i.val by omega] at e
  have e := dp8p4u1v1R4 ⟨i.val-10,by omega⟩
  change pairJob 6 2 dp8p4u1v1 (10+(i.val-10)) = false at e
  rwa [show 10+(i.val-10) = i.val by omega] at e
def dp8p4u1v3 : List W := [0xfffffffff00003cde6f379bcde6, 0xffffc0000000004020100804020, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4u1v3Done : optimized 7 1 dp8p4u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p4Only (next : ℕ → List W → Bool) (h0 : next 1 dp8p4u0v3 = false) (h1 : next 2 dp8p4u1v1 = false) (h2 : next 1 dp8p4u1v3 = false) : abstractPair next 3 node8 4 = false := by
  change (((false || (false || false)) || next 1 dp8p4u0v3) || (((false || (next 2 dp8p4u1v1 || false)) || next 1 dp8p4u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node8j4 : pairJob 7 3 node8 4 = false := dp8p4Only (optimized 7) dp8p4u0v3Done dp8p4u1v1Done dp8p4u1v3Done
def dp8p5u0v2 : List W := [0x7fc0000000000000, 0x1ffffffc9048241209048, 0xffffc0000000004020100804020, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R0 : ∀ i : Fin 2, pairJob 6 2 dp8p5u0v2 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R1 : ∀ i : Fin 1, pairJob 6 2 dp8p5u0v2 (2+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R2 : ∀ i : Fin 2, pairJob 6 2 dp8p5u0v2 (3+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R3 : ∀ i : Fin 5, pairJob 6 2 dp8p5u0v2 (5+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R4 : ∀ i : Fin 1, pairJob 6 2 dp8p5u0v2 (10+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R5 : ∀ i : Fin 3, pairJob 6 2 dp8p5u0v2 (11+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v2R6 : ∀ i : Fin 1, pairJob 6 2 dp8p5u0v2 (14+i.val) = false := by decide +kernel
theorem dp8p5u0v2Done : optimized 7 2 dp8p5u0v2 = false := by
  apply excludeSecond 6 2 dp8p5u0v2 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 2
  · have e := dp8p5u0v2R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp8p5u0v2 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 3
  · have e := dp8p5u0v2R1 ⟨i.val-2,by omega⟩
    change pairJob 6 2 dp8p5u0v2 (2+(i.val-2)) = false at e
    rwa [show 2+(i.val-2) = i.val by omega] at e
  by_cases h2 : i.val < 5
  · have e := dp8p5u0v2R2 ⟨i.val-3,by omega⟩
    change pairJob 6 2 dp8p5u0v2 (3+(i.val-3)) = false at e
    rwa [show 3+(i.val-3) = i.val by omega] at e
  by_cases h3 : i.val < 10
  · have e := dp8p5u0v2R3 ⟨i.val-5,by omega⟩
    change pairJob 6 2 dp8p5u0v2 (5+(i.val-5)) = false at e
    rwa [show 5+(i.val-5) = i.val by omega] at e
  by_cases h4 : i.val < 11
  · have e := dp8p5u0v2R4 ⟨i.val-10,by omega⟩
    change pairJob 6 2 dp8p5u0v2 (10+(i.val-10)) = false at e
    rwa [show 10+(i.val-10) = i.val by omega] at e
  by_cases h5 : i.val < 14
  · have e := dp8p5u0v2R5 ⟨i.val-11,by omega⟩
    change pairJob 6 2 dp8p5u0v2 (11+(i.val-11)) = false at e
    rwa [show 11+(i.val-11) = i.val by omega] at e
  have e := dp8p5u0v2R6 ⟨i.val-14,by omega⟩
  change pairJob 6 2 dp8p5u0v2 (14+(i.val-14)) = false at e
  rwa [show 14+(i.val-14) = i.val by omega] at e
def dp8p5u0v3 : List W := [0x7fc0000000000000, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc0000000004020100804020, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v3R0 : ∀ i : Fin 9, pairJob 6 1 dp8p5u0v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u0v3R1 : ∀ i : Fin 12, pairJob 6 1 dp8p5u0v3 (9+i.val) = false := by decide +kernel
theorem dp8p5u0v3Done : optimized 7 1 dp8p5u0v3 = false := by
  apply excludeSecond 6 1 dp8p5u0v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 9
  · have e := dp8p5u0v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp8p5u0v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp8p5u0v3R1 ⟨i.val-9,by omega⟩
  change pairJob 6 1 dp8p5u0v3 (9+(i.val-9)) = false at e
  rwa [show 9+(i.val-9) = i.val by omega] at e
def dp8p5u1v3 : List W := [0xffffc01ffffffcde6f379bcde6f, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc0000000004020100804020, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5u1v3Done : optimized 7 1 dp8p5u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p5Only (next : ℕ → List W → Bool) (h0 : next 2 dp8p5u0v2 = false) (h1 : next 1 dp8p5u0v3 = false) (h2 : next 1 dp8p5u1v3 = false) : abstractPair next 3 node8 5 = false := by
  change (((false || (false || next 2 dp8p5u0v2)) || next 1 dp8p5u0v3) || (((false || (false || false)) || next 1 dp8p5u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node8j5 : pairJob 7 3 node8 5 = false := dp8p5Only (optimized 7) dp8p5u0v2Done dp8p5u0v3Done dp8p5u1v3Done
def dp8p6u0v3 : List W := [0x7fc00000000006030180c0603, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xffffc0000000004020100804020, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p6u0v3Done : optimized 7 1 dp8p6u0v3 = false := by decide +kernel
def dp8p6u1v2 : List W := [0xffffffe00ffffd6eb75badd6eb7, 0x7fffe00ff801269349a4d2693, 0xffffc0000000004020100804020, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p6u1v2R0 : ∀ i : Fin 7, pairJob 6 2 dp8p6u1v2 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p6u1v2R1 : ∀ i : Fin 7, pairJob 6 2 dp8p6u1v2 (7+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p6u1v2R2 : ∀ i : Fin 1, pairJob 6 2 dp8p6u1v2 (14+i.val) = false := by decide +kernel
theorem dp8p6u1v2Done : optimized 7 2 dp8p6u1v2 = false := by
  apply excludeSecond 6 2 dp8p6u1v2 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 7
  · have e := dp8p6u1v2R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp8p6u1v2 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 14
  · have e := dp8p6u1v2R1 ⟨i.val-7,by omega⟩
    change pairJob 6 2 dp8p6u1v2 (7+(i.val-7)) = false at e
    rwa [show 7+(i.val-7) = i.val by omega] at e
  have e := dp8p6u1v2R2 ⟨i.val-14,by omega⟩
  change pairJob 6 2 dp8p6u1v2 (14+(i.val-14)) = false at e
  rwa [show 14+(i.val-14) = i.val by omega] at e
def dp8p6u1v3 : List W := [0xffffffe00ffffd6eb75badd6eb7, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xffffc0000000004020100804020, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p6u1v3Done : optimized 7 1 dp8p6u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p6Only (next : ℕ → List W → Bool) (h0 : next 1 dp8p6u0v3 = false) (h1 : next 2 dp8p6u1v2 = false) (h2 : next 1 dp8p6u1v3 = false) : abstractPair next 3 node8 6 = false := by
  change (((false || (false || false)) || next 1 dp8p6u0v3) || (((false || (false || next 2 dp8p6u1v2)) || next 1 dp8p6u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node8j6 : pairJob 7 3 node8 6 = false := dp8p6Only (optimized 7) dp8p6u0v3Done dp8p6u1v2Done dp8p6u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j7 : pairJob 7 3 node8 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j8 : pairJob 7 3 node8 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j9 : pairJob 7 3 node8 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j10 : pairJob 7 3 node8 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j11 : pairJob 7 3 node8 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j12 : pairJob 7 3 node8 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node8j13 : pairJob 7 3 node8 13 = false := by decide +kernel
def dp8p14u0v1 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v1R0 : ∀ i : Fin 5, pairJob 6 2 dp8p14u0v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v1R1 : ∀ i : Fin 1, pairJob 6 2 dp8p14u0v1 (5+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v1R2 : ∀ i : Fin 4, pairJob 6 2 dp8p14u0v1 (6+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v1R3 : ∀ i : Fin 2, pairJob 6 2 dp8p14u0v1 (10+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v1R4 : ∀ i : Fin 1, pairJob 6 2 dp8p14u0v1 (12+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v1R5 : ∀ i : Fin 2, pairJob 6 2 dp8p14u0v1 (13+i.val) = false := by decide +kernel
theorem dp8p14u0v1Done : optimized 7 2 dp8p14u0v1 = false := by
  apply excludeSecond 6 2 dp8p14u0v1 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 5
  · have e := dp8p14u0v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp8p14u0v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 6
  · have e := dp8p14u0v1R1 ⟨i.val-5,by omega⟩
    change pairJob 6 2 dp8p14u0v1 (5+(i.val-5)) = false at e
    rwa [show 5+(i.val-5) = i.val by omega] at e
  by_cases h2 : i.val < 10
  · have e := dp8p14u0v1R2 ⟨i.val-6,by omega⟩
    change pairJob 6 2 dp8p14u0v1 (6+(i.val-6)) = false at e
    rwa [show 6+(i.val-6) = i.val by omega] at e
  by_cases h3 : i.val < 12
  · have e := dp8p14u0v1R3 ⟨i.val-10,by omega⟩
    change pairJob 6 2 dp8p14u0v1 (10+(i.val-10)) = false at e
    rwa [show 10+(i.val-10) = i.val by omega] at e
  by_cases h4 : i.val < 13
  · have e := dp8p14u0v1R4 ⟨i.val-12,by omega⟩
    change pairJob 6 2 dp8p14u0v1 (12+(i.val-12)) = false at e
    rwa [show 12+(i.val-12) = i.val by omega] at e
  have e := dp8p14u0v1R5 ⟨i.val-13,by omega⟩
  change pairJob 6 2 dp8p14u0v1 (13+(i.val-13)) = false at e
  rwa [show 13+(i.val-13) = i.val by omega] at e
def dp8p14u0v3 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u0v3Done : optimized 7 1 dp8p14u0v3 = false := by decide +kernel
def dp8p14u1v3 : List W := [0xff803ffff00003fffffffffffff, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14u1v3Done : optimized 7 1 dp8p14u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp8p14Only (next : ℕ → List W → Bool) (h0 : next 2 dp8p14u0v1 = false) (h1 : next 1 dp8p14u0v3 = false) (h2 : next 1 dp8p14u1v3 = false) : abstractPair next 3 node8 14 = false := by
  change (((false || (next 2 dp8p14u0v1 || false)) || next 1 dp8p14u0v3) || (((false || (false || false)) || next 1 dp8p14u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node8j14 : pairJob 7 3 node8 14 = false := dp8p14Only (optimized 7) dp8p14u0v1Done dp8p14u0v3Done dp8p14u1v3Done
theorem node8Done : optimized 8 3 node8 = false := by
  apply excludeSecond 7 3 node8 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  fin_cases i
  · exact node8j0
  · exact node8j1
  · exact node8j2
  · exact node8j3
  · exact node8j4
  · exact node8j5
  · exact node8j6
  · exact node8j7
  · exact node8j8
  · exact node8j9
  · exact node8j10
  · exact node8j11
  · exact node8j12
  · exact node8j13
  · exact node8j14

def node9 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j0 : pairJob 7 2 node9 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j1 : pairJob 7 2 node9 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j2 : pairJob 7 2 node9 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j3 : pairJob 7 2 node9 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j4 : pairJob 7 2 node9 4 = false := by decide +kernel
def dp9p5u0v2 : List W := [0x4020100804020, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u0v2Done : optimized 7 1 dp9p5u0v2 = false := by decide +kernel
def dp9p5u0v3 : List W := [0x4020100804020, 0xffffc0000000004020100804020, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u0v3Done : optimized 7 0 dp9p5u0v3 = false := by decide +kernel
def dp9p5u1v0 : List W := [0xfffffffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u1v0R0 : ∀ i : Fin 6, pairJob 6 2 dp9p5u1v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u1v0R1 : ∀ i : Fin 9, pairJob 6 2 dp9p5u1v0 (6+i.val) = false := by decide +kernel
theorem dp9p5u1v0Done : optimized 7 2 dp9p5u1v0 = false := by
  apply excludeSecond 6 2 dp9p5u1v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 6
  · have e := dp9p5u1v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp9p5u1v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp9p5u1v0R1 ⟨i.val-6,by omega⟩
  change pairJob 6 2 dp9p5u1v0 (6+(i.val-6)) = false at e
  rwa [show 6+(i.val-6) = i.val by omega] at e
def dp9p5u1v1 : List W := [0xfffffffff00003cde6f379bcde6, 0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u1v1Done : optimized 7 1 dp9p5u1v1 = false := by decide +kernel
def dp9p5u1v2 : List W := [0xfffffffff00003cde6f379bcde6, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u1v2Done : optimized 7 1 dp9p5u1v2 = false := by decide +kernel
def dp9p5u1v3 : List W := [0xfffffffff00003cde6f379bcde6, 0xffffc0000000004020100804020, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5u1v3Done : optimized 7 0 dp9p5u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp9p5Only (next : ℕ → List W → Bool) (h0 : next 1 dp9p5u0v2 = false) (h1 : next 0 dp9p5u0v3 = false) (h2 : next 2 dp9p5u1v0 = false) (h3 : next 1 dp9p5u1v1 = false) (h4 : next 1 dp9p5u1v2 = false) (h5 : next 0 dp9p5u1v3 = false) : abstractPair next 2 node9 5 = false := by
  change (((false || (false || next 1 dp9p5u0v2)) || next 0 dp9p5u0v3) || (((next 2 dp9p5u1v0 || (next 1 dp9p5u1v1 || next 1 dp9p5u1v2)) || next 0 dp9p5u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, h5, Bool.or_false]
theorem node9j5 : pairJob 7 2 node9 5 = false := dp9p5Only (optimized 7) dp9p5u0v2Done dp9p5u0v3Done dp9p5u1v0Done dp9p5u1v1Done dp9p5u1v2Done dp9p5u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j6 : pairJob 7 2 node9 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j7 : pairJob 7 2 node9 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j8 : pairJob 7 2 node9 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j9 : pairJob 7 2 node9 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j10 : pairJob 7 2 node9 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j11 : pairJob 7 2 node9 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j12 : pairJob 7 2 node9 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j13 : pairJob 7 2 node9 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j14 : pairJob 7 2 node9 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j15 : pairJob 7 2 node9 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j16 : pairJob 7 2 node9 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j17 : pairJob 7 2 node9 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j18 : pairJob 7 2 node9 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j19 : pairJob 7 2 node9 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node9j20 : pairJob 7 2 node9 20 = false := by decide +kernel
theorem node9Done : optimized 8 2 node9 = false := by
  apply excludeSecond 7 2 node9 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node9j0
  · exact node9j1
  · exact node9j2
  · exact node9j3
  · exact node9j4
  · exact node9j5
  · exact node9j6
  · exact node9j7
  · exact node9j8
  · exact node9j9
  · exact node9j10
  · exact node9j11
  · exact node9j12
  · exact node9j13
  · exact node9j14
  · exact node9j15
  · exact node9j16
  · exact node9j17
  · exact node9j18
  · exact node9j19
  · exact node9j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble4_0 (next : ℕ → List W → Bool) (h0 : next 3 node8 = false) (h1 : next 2 node9 = false) : evalSub next 4 0 = false := by
  change ((false || (next 3 node8 || false)) || next 2 node9) = false
  simp only [h0, h1, Bool.or_false]
theorem sub4_0 : subJob 4 0 = false :=
  assemble4_0 (optimized 8) node8Done node9Done

def node10 : List W := [0xffffc0000007fffffffffffffff, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j0 : pairJob 7 2 node10 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j1 : pairJob 7 2 node10 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j2 : pairJob 7 2 node10 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j3 : pairJob 7 2 node10 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j4 : pairJob 7 2 node10 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j5 : pairJob 7 2 node10 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j6 : pairJob 7 2 node10 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j7 : pairJob 7 2 node10 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j8 : pairJob 7 2 node10 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j9 : pairJob 7 2 node10 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j10 : pairJob 7 2 node10 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j11 : pairJob 7 2 node10 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j12 : pairJob 7 2 node10 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j13 : pairJob 7 2 node10 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j14 : pairJob 7 2 node10 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j15 : pairJob 7 2 node10 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j16 : pairJob 7 2 node10 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j17 : pairJob 7 2 node10 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j18 : pairJob 7 2 node10 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j19 : pairJob 7 2 node10 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node10j20 : pairJob 7 2 node10 20 = false := by decide +kernel
theorem node10Done : optimized 8 2 node10 = false := by
  apply excludeSecond 7 2 node10 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node10j0
  · exact node10j1
  · exact node10j2
  · exact node10j3
  · exact node10j4
  · exact node10j5
  · exact node10j6
  · exact node10j7
  · exact node10j8
  · exact node10j9
  · exact node10j10
  · exact node10j11
  · exact node10j12
  · exact node10j13
  · exact node10j14
  · exact node10j15
  · exact node10j16
  · exact node10j17
  · exact node10j18
  · exact node10j19
  · exact node10j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble4_1 (next : ℕ → List W → Bool) (h0 : next 2 node10 = false) : evalSub next 4 1 = false := by
  change ((false || (false || false)) || next 2 node10) = false
  simp only [h0, Bool.or_false]
theorem sub4_1 : subJob 4 1 = false :=
  assemble4_1 (optimized 8) node10Done
theorem done4 : job 4 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub4_0
  · exact sub4_1

def node11 : List W := [0xff8000000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j0 : pairJob 7 2 node11 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j1 : pairJob 7 2 node11 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j2 : pairJob 7 2 node11 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j3 : pairJob 7 2 node11 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j4 : pairJob 7 2 node11 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j5 : pairJob 7 2 node11 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j6 : pairJob 7 2 node11 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j7 : pairJob 7 2 node11 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j8 : pairJob 7 2 node11 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j9 : pairJob 7 2 node11 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j10 : pairJob 7 2 node11 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j11 : pairJob 7 2 node11 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j12 : pairJob 7 2 node11 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j13 : pairJob 7 2 node11 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j14 : pairJob 7 2 node11 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j15 : pairJob 7 2 node11 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j16 : pairJob 7 2 node11 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j17 : pairJob 7 2 node11 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j18 : pairJob 7 2 node11 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j19 : pairJob 7 2 node11 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node11j20 : pairJob 7 2 node11 20 = false := by decide +kernel
theorem node11Done : optimized 8 2 node11 = false := by
  apply excludeSecond 7 2 node11 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node11j0
  · exact node11j1
  · exact node11j2
  · exact node11j3
  · exact node11j4
  · exact node11j5
  · exact node11j6
  · exact node11j7
  · exact node11j8
  · exact node11j9
  · exact node11j10
  · exact node11j11
  · exact node11j12
  · exact node11j13
  · exact node11j14
  · exact node11j15
  · exact node11j16
  · exact node11j17
  · exact node11j18
  · exact node11j19
  · exact node11j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble5_0 (next : ℕ → List W → Bool) (h0 : next 2 node11 = false) : evalSub next 5 0 = false := by
  change ((false || (false || false)) || next 2 node11) = false
  simp only [h0, Bool.or_false]
theorem sub5_0 : subJob 5 0 = false :=
  assemble5_0 (optimized 8) node11Done

def node12 : List W := [0x7ffffffffffdb6db6db6db6db, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j0 : pairJob 7 2 node12 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j1 : pairJob 7 2 node12 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j2 : pairJob 7 2 node12 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j3 : pairJob 7 2 node12 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j4 : pairJob 7 2 node12 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j5 : pairJob 7 2 node12 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j6 : pairJob 7 2 node12 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j7 : pairJob 7 2 node12 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j8 : pairJob 7 2 node12 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j9 : pairJob 7 2 node12 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j10 : pairJob 7 2 node12 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j11 : pairJob 7 2 node12 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j12 : pairJob 7 2 node12 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j13 : pairJob 7 2 node12 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j14 : pairJob 7 2 node12 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j15 : pairJob 7 2 node12 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j16 : pairJob 7 2 node12 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j17 : pairJob 7 2 node12 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j18 : pairJob 7 2 node12 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j19 : pairJob 7 2 node12 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node12j20 : pairJob 7 2 node12 20 = false := by decide +kernel
theorem node12Done : optimized 8 2 node12 = false := by
  apply excludeSecond 7 2 node12 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node12j0
  · exact node12j1
  · exact node12j2
  · exact node12j3
  · exact node12j4
  · exact node12j5
  · exact node12j6
  · exact node12j7
  · exact node12j8
  · exact node12j9
  · exact node12j10
  · exact node12j11
  · exact node12j12
  · exact node12j13
  · exact node12j14
  · exact node12j15
  · exact node12j16
  · exact node12j17
  · exact node12j18
  · exact node12j19
  · exact node12j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble5_1 (next : ℕ → List W → Bool) (h0 : next 2 node12 = false) : evalSub next 5 1 = false := by
  change ((false || (false || false)) || next 2 node12) = false
  simp only [h0, Bool.or_false]
theorem sub5_1 : subJob 5 1 = false :=
  assemble5_1 (optimized 8) node12Done
theorem done5 : job 5 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub5_0
  · exact sub5_1

def node13 : List W := [0x1ff000001008040201008, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j0 : pairJob 7 2 node13 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j1 : pairJob 7 2 node13 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j2 : pairJob 7 2 node13 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j3 : pairJob 7 2 node13 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j4 : pairJob 7 2 node13 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j5 : pairJob 7 2 node13 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j6 : pairJob 7 2 node13 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j7 : pairJob 7 2 node13 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j8 : pairJob 7 2 node13 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j9 : pairJob 7 2 node13 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j10 : pairJob 7 2 node13 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j11 : pairJob 7 2 node13 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j12 : pairJob 7 2 node13 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j13 : pairJob 7 2 node13 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j14 : pairJob 7 2 node13 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j15 : pairJob 7 2 node13 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j16 : pairJob 7 2 node13 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j17 : pairJob 7 2 node13 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j18 : pairJob 7 2 node13 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j19 : pairJob 7 2 node13 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node13j20 : pairJob 7 2 node13 20 = false := by decide +kernel
theorem node13Done : optimized 8 2 node13 = false := by
  apply excludeSecond 7 2 node13 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node13j0
  · exact node13j1
  · exact node13j2
  · exact node13j3
  · exact node13j4
  · exact node13j5
  · exact node13j6
  · exact node13j7
  · exact node13j8
  · exact node13j9
  · exact node13j10
  · exact node13j11
  · exact node13j12
  · exact node13j13
  · exact node13j14
  · exact node13j15
  · exact node13j16
  · exact node13j17
  · exact node13j18
  · exact node13j19
  · exact node13j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble6_0 (next : ℕ → List W → Bool) (h0 : next 2 node13 = false) : evalSub next 6 0 = false := by
  change ((false || (false || false)) || next 2 node13) = false
  simp only [h0, Bool.or_false]
theorem sub6_0 : subJob 6 0 = false :=
  assemble6_0 (optimized 8) node13Done

def node14 : List W := [0xff803ffffffffebb5daed76bb5d, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j0 : pairJob 7 2 node14 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j1 : pairJob 7 2 node14 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j2 : pairJob 7 2 node14 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j3 : pairJob 7 2 node14 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j4 : pairJob 7 2 node14 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j5 : pairJob 7 2 node14 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j6 : pairJob 7 2 node14 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j7 : pairJob 7 2 node14 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j8 : pairJob 7 2 node14 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j9 : pairJob 7 2 node14 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j10 : pairJob 7 2 node14 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j11 : pairJob 7 2 node14 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j12 : pairJob 7 2 node14 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j13 : pairJob 7 2 node14 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j14 : pairJob 7 2 node14 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j15 : pairJob 7 2 node14 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j16 : pairJob 7 2 node14 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j17 : pairJob 7 2 node14 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j18 : pairJob 7 2 node14 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j19 : pairJob 7 2 node14 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node14j20 : pairJob 7 2 node14 20 = false := by decide +kernel
theorem node14Done : optimized 8 2 node14 = false := by
  apply excludeSecond 7 2 node14 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node14j0
  · exact node14j1
  · exact node14j2
  · exact node14j3
  · exact node14j4
  · exact node14j5
  · exact node14j6
  · exact node14j7
  · exact node14j8
  · exact node14j9
  · exact node14j10
  · exact node14j11
  · exact node14j12
  · exact node14j13
  · exact node14j14
  · exact node14j15
  · exact node14j16
  · exact node14j17
  · exact node14j18
  · exact node14j19
  · exact node14j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble6_1 (next : ℕ → List W → Bool) (h0 : next 2 node14 = false) : evalSub next 6 1 = false := by
  change ((false || (false || false)) || next 2 node14) = false
  simp only [h0, Bool.or_false]
theorem sub6_1 : subJob 6 1 = false :=
  assemble6_1 (optimized 8) node14Done
theorem done6 : job 6 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub6_0
  · exact sub6_1

def node15 : List W := [0x1ff000008040201008040, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j0 : pairJob 7 2 node15 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j1 : pairJob 7 2 node15 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j2 : pairJob 7 2 node15 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j3 : pairJob 7 2 node15 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j4 : pairJob 7 2 node15 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j5 : pairJob 7 2 node15 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j6 : pairJob 7 2 node15 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j7 : pairJob 7 2 node15 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j8 : pairJob 7 2 node15 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j9 : pairJob 7 2 node15 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j10 : pairJob 7 2 node15 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j11 : pairJob 7 2 node15 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j12 : pairJob 7 2 node15 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j13 : pairJob 7 2 node15 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j14 : pairJob 7 2 node15 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j15 : pairJob 7 2 node15 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j16 : pairJob 7 2 node15 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j17 : pairJob 7 2 node15 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j18 : pairJob 7 2 node15 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j19 : pairJob 7 2 node15 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node15j20 : pairJob 7 2 node15 20 = false := by decide +kernel
theorem node15Done : optimized 8 2 node15 = false := by
  apply excludeSecond 7 2 node15 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node15j0
  · exact node15j1
  · exact node15j2
  · exact node15j3
  · exact node15j4
  · exact node15j5
  · exact node15j6
  · exact node15j7
  · exact node15j8
  · exact node15j9
  · exact node15j10
  · exact node15j11
  · exact node15j12
  · exact node15j13
  · exact node15j14
  · exact node15j15
  · exact node15j16
  · exact node15j17
  · exact node15j18
  · exact node15j19
  · exact node15j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble7_0 (next : ℕ → List W → Bool) (h0 : next 2 node15 = false) : evalSub next 7 0 = false := by
  change ((false || (false || false)) || next 2 node15) = false
  simp only [h0, Bool.or_false]
theorem sub7_0 : subJob 7 0 = false :=
  assemble7_0 (optimized 8) node15Done

def node16 : List W := [0x3fffffffffddeef77bbddee, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j0 : pairJob 7 2 node16 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j1 : pairJob 7 2 node16 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j2 : pairJob 7 2 node16 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j3 : pairJob 7 2 node16 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j4 : pairJob 7 2 node16 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j5 : pairJob 7 2 node16 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j6 : pairJob 7 2 node16 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j7 : pairJob 7 2 node16 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j8 : pairJob 7 2 node16 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j9 : pairJob 7 2 node16 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j10 : pairJob 7 2 node16 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j11 : pairJob 7 2 node16 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j12 : pairJob 7 2 node16 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j13 : pairJob 7 2 node16 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j14 : pairJob 7 2 node16 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j15 : pairJob 7 2 node16 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j16 : pairJob 7 2 node16 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j17 : pairJob 7 2 node16 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j18 : pairJob 7 2 node16 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j19 : pairJob 7 2 node16 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node16j20 : pairJob 7 2 node16 20 = false := by decide +kernel
theorem node16Done : optimized 8 2 node16 = false := by
  apply excludeSecond 7 2 node16 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node16j0
  · exact node16j1
  · exact node16j2
  · exact node16j3
  · exact node16j4
  · exact node16j5
  · exact node16j6
  · exact node16j7
  · exact node16j8
  · exact node16j9
  · exact node16j10
  · exact node16j11
  · exact node16j12
  · exact node16j13
  · exact node16j14
  · exact node16j15
  · exact node16j16
  · exact node16j17
  · exact node16j18
  · exact node16j19
  · exact node16j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble7_1 (next : ℕ → List W → Bool) (h0 : next 2 node16 = false) : evalSub next 7 1 = false := by
  change ((false || (false || false)) || next 2 node16) = false
  simp only [h0, Bool.or_false]
theorem sub7_1 : subJob 7 1 = false :=
  assemble7_1 (optimized 8) node16Done
theorem done7 : job 7 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub7_0
  · exact sub7_1

def node17 : List W := [0x9048241209048, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j0 : pairJob 7 2 node17 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j1 : pairJob 7 2 node17 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j2 : pairJob 7 2 node17 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j3 : pairJob 7 2 node17 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j4 : pairJob 7 2 node17 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j5 : pairJob 7 2 node17 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j6 : pairJob 7 2 node17 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j7 : pairJob 7 2 node17 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j8 : pairJob 7 2 node17 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j9 : pairJob 7 2 node17 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j10 : pairJob 7 2 node17 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j11 : pairJob 7 2 node17 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j12 : pairJob 7 2 node17 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j13 : pairJob 7 2 node17 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j14 : pairJob 7 2 node17 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j15 : pairJob 7 2 node17 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j16 : pairJob 7 2 node17 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j17 : pairJob 7 2 node17 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j18 : pairJob 7 2 node17 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j19 : pairJob 7 2 node17 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node17j20 : pairJob 7 2 node17 20 = false := by decide +kernel
theorem node17Done : optimized 8 2 node17 = false := by
  apply excludeSecond 7 2 node17 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node17j0
  · exact node17j1
  · exact node17j2
  · exact node17j3
  · exact node17j4
  · exact node17j5
  · exact node17j6
  · exact node17j7
  · exact node17j8
  · exact node17j9
  · exact node17j10
  · exact node17j11
  · exact node17j12
  · exact node17j13
  · exact node17j14
  · exact node17j15
  · exact node17j16
  · exact node17j17
  · exact node17j18
  · exact node17j19
  · exact node17j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble8_0 (next : ℕ → List W → Bool) (h0 : next 2 node17 = false) : evalSub next 8 0 = false := by
  change ((false || (false || false)) || next 2 node17) = false
  simp only [h0, Bool.or_false]
theorem sub8_0 : subJob 8 0 = false :=
  assemble8_0 (optimized 8) node17Done

def node18 : List W := [0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j0 : pairJob 7 3 node18 0 = false := by decide +kernel
def dp18p1u0v0 : List W := [0xffffc0000007fc4020100804020, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R0 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R1 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (1+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R2 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (2+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R3 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (3+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R4 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (4+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R5 : ∀ i : Fin 3, pairJob 6 3 dp18p1u0v0 (5+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R6 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (8+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v0R7 : ∀ i : Fin 1, pairJob 6 3 dp18p1u0v0 (9+i.val) = false := by decide +kernel
theorem dp18p1u0v0Done : optimized 7 3 dp18p1u0v0 = false := by
  apply excludeSecond 6 3 dp18p1u0v0 (by decide +kernel)
  change ∀ i : Fin 10, _
  intro i
  by_cases h0 : i.val < 1
  · have e := dp18p1u0v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 2
  · have e := dp18p1u0v0R1 ⟨i.val-1,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (1+(i.val-1)) = false at e
    rwa [show 1+(i.val-1) = i.val by omega] at e
  by_cases h2 : i.val < 3
  · have e := dp18p1u0v0R2 ⟨i.val-2,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (2+(i.val-2)) = false at e
    rwa [show 2+(i.val-2) = i.val by omega] at e
  by_cases h3 : i.val < 4
  · have e := dp18p1u0v0R3 ⟨i.val-3,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (3+(i.val-3)) = false at e
    rwa [show 3+(i.val-3) = i.val by omega] at e
  by_cases h4 : i.val < 5
  · have e := dp18p1u0v0R4 ⟨i.val-4,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (4+(i.val-4)) = false at e
    rwa [show 4+(i.val-4) = i.val by omega] at e
  by_cases h5 : i.val < 8
  · have e := dp18p1u0v0R5 ⟨i.val-5,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (5+(i.val-5)) = false at e
    rwa [show 5+(i.val-5) = i.val by omega] at e
  by_cases h6 : i.val < 9
  · have e := dp18p1u0v0R6 ⟨i.val-8,by omega⟩
    change pairJob 6 3 dp18p1u0v0 (8+(i.val-8)) = false at e
    rwa [show 8+(i.val-8) = i.val by omega] at e
  have e := dp18p1u0v0R7 ⟨i.val-9,by omega⟩
  change pairJob 6 3 dp18p1u0v0 (9+(i.val-9)) = false at e
  rwa [show 9+(i.val-9) = i.val by omega] at e
def dp18p1u0v1 : List W := [0xffffc0000007fc4020100804020, 0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v1R0 : ∀ i : Fin 8, pairJob 6 2 dp18p1u0v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v1R1 : ∀ i : Fin 7, pairJob 6 2 dp18p1u0v1 (8+i.val) = false := by decide +kernel
theorem dp18p1u0v1Done : optimized 7 2 dp18p1u0v1 = false := by
  apply excludeSecond 6 2 dp18p1u0v1 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 8
  · have e := dp18p1u0v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp18p1u0v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp18p1u0v1R1 ⟨i.val-8,by omega⟩
  change pairJob 6 2 dp18p1u0v1 (8+(i.val-8)) = false at e
  rwa [show 8+(i.val-8) = i.val by omega] at e
def dp18p1u0v2 : List W := [0xffffc0000007fc4020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v2R0 : ∀ i : Fin 5, pairJob 6 2 dp18p1u0v2 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v2R1 : ∀ i : Fin 3, pairJob 6 2 dp18p1u0v2 (5+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v2R2 : ∀ i : Fin 7, pairJob 6 2 dp18p1u0v2 (8+i.val) = false := by decide +kernel
theorem dp18p1u0v2Done : optimized 7 2 dp18p1u0v2 = false := by
  apply excludeSecond 6 2 dp18p1u0v2 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 5
  · have e := dp18p1u0v2R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp18p1u0v2 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 8
  · have e := dp18p1u0v2R1 ⟨i.val-5,by omega⟩
    change pairJob 6 2 dp18p1u0v2 (5+(i.val-5)) = false at e
    rwa [show 5+(i.val-5) = i.val by omega] at e
  have e := dp18p1u0v2R2 ⟨i.val-8,by omega⟩
  change pairJob 6 2 dp18p1u0v2 (8+(i.val-8)) = false at e
  rwa [show 8+(i.val-8) = i.val by omega] at e
def dp18p1u0v3 : List W := [0xffffc0000007fc4020100804020, 0xffffc01ffffffff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v3R0 : ∀ i : Fin 13, pairJob 6 1 dp18p1u0v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u0v3R1 : ∀ i : Fin 8, pairJob 6 1 dp18p1u0v3 (13+i.val) = false := by decide +kernel
theorem dp18p1u0v3Done : optimized 7 1 dp18p1u0v3 = false := by
  apply excludeSecond 6 1 dp18p1u0v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 13
  · have e := dp18p1u0v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp18p1u0v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp18p1u0v3R1 ⟨i.val-13,by omega⟩
  change pairJob 6 1 dp18p1u0v3 (13+(i.val-13)) = false at e
  rwa [show 13+(i.val-13) = i.val by omega] at e
def dp18p1u1v3 : List W := [0xffffc01ffffffffffffffffffff, 0xffffc01ffffffff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1u1v3Done : optimized 7 1 dp18p1u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p1Only (next : ℕ → List W → Bool) (h0 : next 3 dp18p1u0v0 = false) (h1 : next 2 dp18p1u0v1 = false) (h2 : next 2 dp18p1u0v2 = false) (h3 : next 1 dp18p1u0v3 = false) (h4 : next 1 dp18p1u1v3 = false) : abstractPair next 3 node18 1 = false := by
  change (((next 3 dp18p1u0v0 || (next 2 dp18p1u0v1 || next 2 dp18p1u0v2)) || next 1 dp18p1u0v3) || (((false || (false || false)) || next 1 dp18p1u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, Bool.or_false]
theorem node18j1 : pairJob 7 3 node18 1 = false := dp18p1Only (optimized 7) dp18p1u0v0Done dp18p1u0v1Done dp18p1u0v2Done dp18p1u0v3Done dp18p1u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j2 : pairJob 7 3 node18 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j3 : pairJob 7 3 node18 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j4 : pairJob 7 3 node18 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j5 : pairJob 7 3 node18 5 = false := by decide +kernel
def dp18p6u0v3 : List W := [0xff8000000000000000, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc01ffffffff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p6u0v3R0 : ∀ i : Fin 15, pairJob 6 1 dp18p6u0v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p6u0v3R1 : ∀ i : Fin 6, pairJob 6 1 dp18p6u0v3 (15+i.val) = false := by decide +kernel
theorem dp18p6u0v3Done : optimized 7 1 dp18p6u0v3 = false := by
  apply excludeSecond 6 1 dp18p6u0v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 15
  · have e := dp18p6u0v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp18p6u0v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp18p6u0v3R1 ⟨i.val-15,by omega⟩
  change pairJob 6 1 dp18p6u0v3 (15+(i.val-15)) = false at e
  rwa [show 15+(i.val-15) = i.val by omega] at e
def dp18p6u1v3 : List W := [0x7ffffffffffdb6db6db6db6db, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc01ffffffff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p6u1v3R0 : ∀ i : Fin 15, pairJob 6 1 dp18p6u1v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p6u1v3R1 : ∀ i : Fin 6, pairJob 6 1 dp18p6u1v3 (15+i.val) = false := by decide +kernel
theorem dp18p6u1v3Done : optimized 7 1 dp18p6u1v3 = false := by
  apply excludeSecond 6 1 dp18p6u1v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 15
  · have e := dp18p6u1v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp18p6u1v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp18p6u1v3R1 ⟨i.val-15,by omega⟩
  change pairJob 6 1 dp18p6u1v3 (15+(i.val-15)) = false at e
  rwa [show 15+(i.val-15) = i.val by omega] at e
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p6Only (next : ℕ → List W → Bool) (h0 : next 1 dp18p6u0v3 = false) (h1 : next 1 dp18p6u1v3 = false) : abstractPair next 3 node18 6 = false := by
  change (((false || (false || false)) || next 1 dp18p6u0v3) || (((false || (false || false)) || next 1 dp18p6u1v3) || false)) = false
  simp only [h0, h1, Bool.or_false]
theorem node18j6 : pairJob 7 3 node18 6 = false := dp18p6Only (optimized 7) dp18p6u0v3Done dp18p6u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j7 : pairJob 7 3 node18 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j8 : pairJob 7 3 node18 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j9 : pairJob 7 3 node18 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j10 : pairJob 7 3 node18 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j11 : pairJob 7 3 node18 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j12 : pairJob 7 3 node18 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node18j13 : pairJob 7 3 node18 13 = false := by decide +kernel
def dp18p14u0v1 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14u0v1R0 : ∀ i : Fin 7, pairJob 6 2 dp18p14u0v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14u0v1R1 : ∀ i : Fin 3, pairJob 6 2 dp18p14u0v1 (7+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14u0v1R2 : ∀ i : Fin 1, pairJob 6 2 dp18p14u0v1 (10+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14u0v1R3 : ∀ i : Fin 4, pairJob 6 2 dp18p14u0v1 (11+i.val) = false := by decide +kernel
theorem dp18p14u0v1Done : optimized 7 2 dp18p14u0v1 = false := by
  apply excludeSecond 6 2 dp18p14u0v1 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 7
  · have e := dp18p14u0v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp18p14u0v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 10
  · have e := dp18p14u0v1R1 ⟨i.val-7,by omega⟩
    change pairJob 6 2 dp18p14u0v1 (7+(i.val-7)) = false at e
    rwa [show 7+(i.val-7) = i.val by omega] at e
  by_cases h2 : i.val < 11
  · have e := dp18p14u0v1R2 ⟨i.val-10,by omega⟩
    change pairJob 6 2 dp18p14u0v1 (10+(i.val-10)) = false at e
    rwa [show 10+(i.val-10) = i.val by omega] at e
  have e := dp18p14u0v1R3 ⟨i.val-11,by omega⟩
  change pairJob 6 2 dp18p14u0v1 (11+(i.val-11)) = false at e
  rwa [show 11+(i.val-11) = i.val by omega] at e
def dp18p14u0v3 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14u0v3Done : optimized 7 1 dp18p14u0v3 = false := by decide +kernel
def dp18p14u1v3 : List W := [0xff803ffff00003fffffffffffff, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14u1v3Done : optimized 7 1 dp18p14u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp18p14Only (next : ℕ → List W → Bool) (h0 : next 2 dp18p14u0v1 = false) (h1 : next 1 dp18p14u0v3 = false) (h2 : next 1 dp18p14u1v3 = false) : abstractPair next 3 node18 14 = false := by
  change (((false || (next 2 dp18p14u0v1 || false)) || next 1 dp18p14u0v3) || (((false || (false || false)) || next 1 dp18p14u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node18j14 : pairJob 7 3 node18 14 = false := dp18p14Only (optimized 7) dp18p14u0v1Done dp18p14u0v3Done dp18p14u1v3Done
theorem node18Done : optimized 8 3 node18 = false := by
  apply excludeSecond 7 3 node18 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  fin_cases i
  · exact node18j0
  · exact node18j1
  · exact node18j2
  · exact node18j3
  · exact node18j4
  · exact node18j5
  · exact node18j6
  · exact node18j7
  · exact node18j8
  · exact node18j9
  · exact node18j10
  · exact node18j11
  · exact node18j12
  · exact node18j13
  · exact node18j14

def node19 : List W := [0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j0 : pairJob 7 2 node19 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j1 : pairJob 7 2 node19 1 = false := by decide +kernel
def dp19p2u0v0 : List W := [0xffffc0000007fc4020100804020, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v0R0 : ∀ i : Fin 7, pairJob 6 2 dp19p2u0v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v0R1 : ∀ i : Fin 7, pairJob 6 2 dp19p2u0v0 (7+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v0R2 : ∀ i : Fin 1, pairJob 6 2 dp19p2u0v0 (14+i.val) = false := by decide +kernel
theorem dp19p2u0v0Done : optimized 7 2 dp19p2u0v0 = false := by
  apply excludeSecond 6 2 dp19p2u0v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 7
  · have e := dp19p2u0v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp19p2u0v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 14
  · have e := dp19p2u0v0R1 ⟨i.val-7,by omega⟩
    change pairJob 6 2 dp19p2u0v0 (7+(i.val-7)) = false at e
    rwa [show 7+(i.val-7) = i.val by omega] at e
  have e := dp19p2u0v0R2 ⟨i.val-14,by omega⟩
  change pairJob 6 2 dp19p2u0v0 (14+(i.val-14)) = false at e
  rwa [show 14+(i.val-14) = i.val by omega] at e
def dp19p2u0v1 : List W := [0xffffc0000007fc4020100804020, 0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v1Done : optimized 7 1 dp19p2u0v1 = false := by decide +kernel
def dp19p2u0v2 : List W := [0xffffc0000007fc4020100804020, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v2R0 : ∀ i : Fin 9, pairJob 6 1 dp19p2u0v2 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v2R1 : ∀ i : Fin 12, pairJob 6 1 dp19p2u0v2 (9+i.val) = false := by decide +kernel
theorem dp19p2u0v2Done : optimized 7 1 dp19p2u0v2 = false := by
  apply excludeSecond 6 1 dp19p2u0v2 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 9
  · have e := dp19p2u0v2R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp19p2u0v2 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp19p2u0v2R1 ⟨i.val-9,by omega⟩
  change pairJob 6 1 dp19p2u0v2 (9+(i.val-9)) = false at e
  rwa [show 9+(i.val-9) = i.val by omega] at e
def dp19p2u0v3 : List W := [0xffffc0000007fc4020100804020, 0xffffc01ffffffff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u0v3Done : optimized 7 0 dp19p2u0v3 = false := by decide +kernel
def dp19p2u1v2 : List W := [0xffffc01ffffffffffffffffffff, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u1v2Done : optimized 7 1 dp19p2u1v2 = false := by decide +kernel
def dp19p2u1v3 : List W := [0xffffc01ffffffffffffffffffff, 0xffffc01ffffffff1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2u1v3Done : optimized 7 0 dp19p2u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp19p2Only (next : ℕ → List W → Bool) (h0 : next 2 dp19p2u0v0 = false) (h1 : next 1 dp19p2u0v1 = false) (h2 : next 1 dp19p2u0v2 = false) (h3 : next 0 dp19p2u0v3 = false) (h4 : next 1 dp19p2u1v2 = false) (h5 : next 0 dp19p2u1v3 = false) : abstractPair next 2 node19 2 = false := by
  change (((next 2 dp19p2u0v0 || (next 1 dp19p2u0v1 || next 1 dp19p2u0v2)) || next 0 dp19p2u0v3) || (((false || (false || next 1 dp19p2u1v2)) || next 0 dp19p2u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, h5, Bool.or_false]
theorem node19j2 : pairJob 7 2 node19 2 = false := dp19p2Only (optimized 7) dp19p2u0v0Done dp19p2u0v1Done dp19p2u0v2Done dp19p2u0v3Done dp19p2u1v2Done dp19p2u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j3 : pairJob 7 2 node19 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j4 : pairJob 7 2 node19 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j5 : pairJob 7 2 node19 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j6 : pairJob 7 2 node19 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j7 : pairJob 7 2 node19 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j8 : pairJob 7 2 node19 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j9 : pairJob 7 2 node19 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j10 : pairJob 7 2 node19 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j11 : pairJob 7 2 node19 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j12 : pairJob 7 2 node19 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j13 : pairJob 7 2 node19 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j14 : pairJob 7 2 node19 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j15 : pairJob 7 2 node19 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j16 : pairJob 7 2 node19 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j17 : pairJob 7 2 node19 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j18 : pairJob 7 2 node19 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j19 : pairJob 7 2 node19 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node19j20 : pairJob 7 2 node19 20 = false := by decide +kernel
theorem node19Done : optimized 8 2 node19 = false := by
  apply excludeSecond 7 2 node19 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node19j0
  · exact node19j1
  · exact node19j2
  · exact node19j3
  · exact node19j4
  · exact node19j5
  · exact node19j6
  · exact node19j7
  · exact node19j8
  · exact node19j9
  · exact node19j10
  · exact node19j11
  · exact node19j12
  · exact node19j13
  · exact node19j14
  · exact node19j15
  · exact node19j16
  · exact node19j17
  · exact node19j18
  · exact node19j19
  · exact node19j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble8_1 (next : ℕ → List W → Bool) (h0 : next 3 node18 = false) (h1 : next 2 node19 = false) : evalSub next 8 1 = false := by
  change ((false || (next 3 node18 || false)) || next 2 node19) = false
  simp only [h0, h1, Bool.or_false]
theorem sub8_1 : subJob 8 1 = false :=
  assemble8_1 (optimized 8) node18Done node19Done
theorem done8 : job 8 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub8_0
  · exact sub8_1

def node20 : List W := [0x3fe00000002211088442211, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j0 : pairJob 7 2 node20 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j1 : pairJob 7 2 node20 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j2 : pairJob 7 2 node20 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j3 : pairJob 7 2 node20 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j4 : pairJob 7 2 node20 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j5 : pairJob 7 2 node20 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j6 : pairJob 7 2 node20 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j7 : pairJob 7 2 node20 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j8 : pairJob 7 2 node20 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j9 : pairJob 7 2 node20 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j10 : pairJob 7 2 node20 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j11 : pairJob 7 2 node20 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j12 : pairJob 7 2 node20 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j13 : pairJob 7 2 node20 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j14 : pairJob 7 2 node20 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j15 : pairJob 7 2 node20 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j16 : pairJob 7 2 node20 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j17 : pairJob 7 2 node20 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j18 : pairJob 7 2 node20 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j19 : pairJob 7 2 node20 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node20j20 : pairJob 7 2 node20 20 = false := by decide +kernel
theorem node20Done : optimized 8 2 node20 = false := by
  apply excludeSecond 7 2 node20 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node20j0
  · exact node20j1
  · exact node20j2
  · exact node20j3
  · exact node20j4
  · exact node20j5
  · exact node20j6
  · exact node20j7
  · exact node20j8
  · exact node20j9
  · exact node20j10
  · exact node20j11
  · exact node20j12
  · exact node20j13
  · exact node20j14
  · exact node20j15
  · exact node20j16
  · exact node20j17
  · exact node20j18
  · exact node20j19
  · exact node20j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble9_0 (next : ℕ → List W → Bool) (h0 : next 2 node20 = false) : evalSub next 9 0 = false := by
  change ((false || (false || false)) || next 2 node20) = false
  simp only [h0, Bool.or_false]
theorem sub9_0 : subJob 9 0 = false :=
  assemble9_0 (optimized 8) node20Done

def node21 : List W := [0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j0 : pairJob 7 2 node21 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j1 : pairJob 7 2 node21 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j2 : pairJob 7 2 node21 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j3 : pairJob 7 2 node21 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j4 : pairJob 7 2 node21 4 = false := by decide +kernel
def dp21p5u0v0 : List W := [0xffffc0000000033198cc6633198, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u0v0R0 : ∀ i : Fin 11, pairJob 6 2 dp21p5u0v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u0v0R1 : ∀ i : Fin 4, pairJob 6 2 dp21p5u0v0 (11+i.val) = false := by decide +kernel
theorem dp21p5u0v0Done : optimized 7 2 dp21p5u0v0 = false := by
  apply excludeSecond 6 2 dp21p5u0v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 11
  · have e := dp21p5u0v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp21p5u0v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp21p5u0v0R1 ⟨i.val-11,by omega⟩
  change pairJob 6 2 dp21p5u0v0 (11+(i.val-11)) = false at e
  rwa [show 11+(i.val-11) = i.val by omega] at e
def dp21p5u0v1 : List W := [0xffffc0000000033198cc6633198, 0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u0v1Done : optimized 7 1 dp21p5u0v1 = false := by decide +kernel
def dp21p5u0v2 : List W := [0xffffc0000000033198cc6633198, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u0v2Done : optimized 7 1 dp21p5u0v2 = false := by decide +kernel
def dp21p5u0v3 : List W := [0xffffc0000000033198cc6633198, 0xfffffffffff8033f9fcfe7f3f9f, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u0v3Done : optimized 7 0 dp21p5u0v3 = false := by decide +kernel
def dp21p5u1v2 : List W := [0xfffffffffff803fffffffffffff, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u1v2Done : optimized 7 1 dp21p5u1v2 = false := by decide +kernel
def dp21p5u1v3 : List W := [0xfffffffffff803fffffffffffff, 0xfffffffffff8033f9fcfe7f3f9f, 0xffffc000000003f1f8fc7e3f1f8, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5u1v3Done : optimized 7 0 dp21p5u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p5Only (next : ℕ → List W → Bool) (h0 : next 2 dp21p5u0v0 = false) (h1 : next 1 dp21p5u0v1 = false) (h2 : next 1 dp21p5u0v2 = false) (h3 : next 0 dp21p5u0v3 = false) (h4 : next 1 dp21p5u1v2 = false) (h5 : next 0 dp21p5u1v3 = false) : abstractPair next 2 node21 5 = false := by
  change (((next 2 dp21p5u0v0 || (next 1 dp21p5u0v1 || next 1 dp21p5u0v2)) || next 0 dp21p5u0v3) || (((false || (false || next 1 dp21p5u1v2)) || next 0 dp21p5u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, h5, Bool.or_false]
theorem node21j5 : pairJob 7 2 node21 5 = false := dp21p5Only (optimized 7) dp21p5u0v0Done dp21p5u0v1Done dp21p5u0v2Done dp21p5u0v3Done dp21p5u1v2Done dp21p5u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j6 : pairJob 7 2 node21 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j7 : pairJob 7 2 node21 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j8 : pairJob 7 2 node21 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j9 : pairJob 7 2 node21 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j10 : pairJob 7 2 node21 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j11 : pairJob 7 2 node21 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j12 : pairJob 7 2 node21 12 = false := by decide +kernel
def dp21p13u0v0 : List W := [0x3ffff000020904824120904, 0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u0v0R0 : ∀ i : Fin 8, pairJob 6 2 dp21p13u0v0 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u0v0R1 : ∀ i : Fin 5, pairJob 6 2 dp21p13u0v0 (8+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u0v0R2 : ∀ i : Fin 2, pairJob 6 2 dp21p13u0v0 (13+i.val) = false := by decide +kernel
theorem dp21p13u0v0Done : optimized 7 2 dp21p13u0v0 = false := by
  apply excludeSecond 6 2 dp21p13u0v0 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 8
  · have e := dp21p13u0v0R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp21p13u0v0 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 13
  · have e := dp21p13u0v0R1 ⟨i.val-8,by omega⟩
    change pairJob 6 2 dp21p13u0v0 (8+(i.val-8)) = false at e
    rwa [show 8+(i.val-8) = i.val by omega] at e
  have e := dp21p13u0v0R2 ⟨i.val-13,by omega⟩
  change pairJob 6 2 dp21p13u0v0 (13+(i.val-13)) = false at e
  rwa [show 13+(i.val-13) = i.val by omega] at e
def dp21p13u0v1 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u0v1Done : optimized 7 1 dp21p13u0v1 = false := by decide +kernel
def dp21p13u0v2 : List W := [0x3ffff000020904824120904, 0x3ffff00003cde6f379bcde6, 0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u0v2Done : optimized 7 1 dp21p13u0v2 = false := by decide +kernel
def dp21p13u0v3 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u0v3Done : optimized 7 0 dp21p13u0v3 = false := by decide +kernel
def dp21p13u1v3 : List W := [0xff803ffff00003fffffffffffff, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13u1v3Done : optimized 7 0 dp21p13u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp21p13Only (next : ℕ → List W → Bool) (h0 : next 2 dp21p13u0v0 = false) (h1 : next 1 dp21p13u0v1 = false) (h2 : next 1 dp21p13u0v2 = false) (h3 : next 0 dp21p13u0v3 = false) (h4 : next 0 dp21p13u1v3 = false) : abstractPair next 2 node21 13 = false := by
  change (((next 2 dp21p13u0v0 || (next 1 dp21p13u0v1 || next 1 dp21p13u0v2)) || next 0 dp21p13u0v3) || (((false || (false || false)) || next 0 dp21p13u1v3) || false)) = false
  simp only [h0, h1, h2, h3, h4, Bool.or_false]
theorem node21j13 : pairJob 7 2 node21 13 = false := dp21p13Only (optimized 7) dp21p13u0v0Done dp21p13u0v1Done dp21p13u0v2Done dp21p13u0v3Done dp21p13u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j14 : pairJob 7 2 node21 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j15 : pairJob 7 2 node21 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j16 : pairJob 7 2 node21 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j17 : pairJob 7 2 node21 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j18 : pairJob 7 2 node21 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j19 : pairJob 7 2 node21 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node21j20 : pairJob 7 2 node21 20 = false := by decide +kernel
theorem node21Done : optimized 8 2 node21 = false := by
  apply excludeSecond 7 2 node21 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node21j0
  · exact node21j1
  · exact node21j2
  · exact node21j3
  · exact node21j4
  · exact node21j5
  · exact node21j6
  · exact node21j7
  · exact node21j8
  · exact node21j9
  · exact node21j10
  · exact node21j11
  · exact node21j12
  · exact node21j13
  · exact node21j14
  · exact node21j15
  · exact node21j16
  · exact node21j17
  · exact node21j18
  · exact node21j19
  · exact node21j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble9_1 (next : ℕ → List W → Bool) (h0 : next 2 node21 = false) : evalSub next 9 1 = false := by
  change ((false || (false || false)) || next 2 node21) = false
  simp only [h0, Bool.or_false]
theorem sub9_1 : subJob 9 1 = false :=
  assemble9_1 (optimized 8) node21Done
theorem done9 : job 9 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub9_0
  · exact sub9_1

def node22 : List W := [0x3fe00000010482412090482, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j0 : pairJob 7 2 node22 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j1 : pairJob 7 2 node22 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j2 : pairJob 7 2 node22 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j3 : pairJob 7 2 node22 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j4 : pairJob 7 2 node22 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j5 : pairJob 7 2 node22 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j6 : pairJob 7 2 node22 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j7 : pairJob 7 2 node22 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j8 : pairJob 7 2 node22 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j9 : pairJob 7 2 node22 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j10 : pairJob 7 2 node22 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j11 : pairJob 7 2 node22 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j12 : pairJob 7 2 node22 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j13 : pairJob 7 2 node22 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j14 : pairJob 7 2 node22 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j15 : pairJob 7 2 node22 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j16 : pairJob 7 2 node22 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j17 : pairJob 7 2 node22 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j18 : pairJob 7 2 node22 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j19 : pairJob 7 2 node22 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node22j20 : pairJob 7 2 node22 20 = false := by decide +kernel
theorem node22Done : optimized 8 2 node22 = false := by
  apply excludeSecond 7 2 node22 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node22j0
  · exact node22j1
  · exact node22j2
  · exact node22j3
  · exact node22j4
  · exact node22j5
  · exact node22j6
  · exact node22j7
  · exact node22j8
  · exact node22j9
  · exact node22j10
  · exact node22j11
  · exact node22j12
  · exact node22j13
  · exact node22j14
  · exact node22j15
  · exact node22j16
  · exact node22j17
  · exact node22j18
  · exact node22j19
  · exact node22j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble10_0 (next : ℕ → List W → Bool) (h0 : next 2 node22 = false) : evalSub next 10 0 = false := by
  change ((false || (false || false)) || next 2 node22) = false
  simp only [h0, Bool.or_false]
theorem sub10_0 : subJob 10 0 = false :=
  assemble10_0 (optimized 8) node22Done

def node23 : List W := [0x7ffffffff803eff7fbfdfeff7, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j0 : pairJob 7 2 node23 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j1 : pairJob 7 2 node23 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j2 : pairJob 7 2 node23 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j3 : pairJob 7 2 node23 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j4 : pairJob 7 2 node23 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j5 : pairJob 7 2 node23 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j6 : pairJob 7 2 node23 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j7 : pairJob 7 2 node23 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j8 : pairJob 7 2 node23 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j9 : pairJob 7 2 node23 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j10 : pairJob 7 2 node23 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j11 : pairJob 7 2 node23 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j12 : pairJob 7 2 node23 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j13 : pairJob 7 2 node23 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j14 : pairJob 7 2 node23 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j15 : pairJob 7 2 node23 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j16 : pairJob 7 2 node23 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j17 : pairJob 7 2 node23 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j18 : pairJob 7 2 node23 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j19 : pairJob 7 2 node23 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node23j20 : pairJob 7 2 node23 20 = false := by decide +kernel
theorem node23Done : optimized 8 2 node23 = false := by
  apply excludeSecond 7 2 node23 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node23j0
  · exact node23j1
  · exact node23j2
  · exact node23j3
  · exact node23j4
  · exact node23j5
  · exact node23j6
  · exact node23j7
  · exact node23j8
  · exact node23j9
  · exact node23j10
  · exact node23j11
  · exact node23j12
  · exact node23j13
  · exact node23j14
  · exact node23j15
  · exact node23j16
  · exact node23j17
  · exact node23j18
  · exact node23j19
  · exact node23j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble10_1 (next : ℕ → List W → Bool) (h0 : next 2 node23 = false) : evalSub next 10 1 = false := by
  change ((false || (false || false)) || next 2 node23) = false
  simp only [h0, Bool.or_false]
theorem sub10_1 : subJob 10 1 = false :=
  assemble10_1 (optimized 8) node23Done
theorem done10 : job 10 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub10_0
  · exact sub10_1

def node24 : List W := [0x7fc0000000012090482412090, 0x7fffe00ff801269349a4d2693, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j0 : pairJob 7 2 node24 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j1 : pairJob 7 2 node24 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j2 : pairJob 7 2 node24 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j3 : pairJob 7 2 node24 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j4 : pairJob 7 2 node24 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j5 : pairJob 7 2 node24 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j6 : pairJob 7 2 node24 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j7 : pairJob 7 2 node24 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j8 : pairJob 7 2 node24 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j9 : pairJob 7 2 node24 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j10 : pairJob 7 2 node24 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j11 : pairJob 7 2 node24 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j12 : pairJob 7 2 node24 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j13 : pairJob 7 2 node24 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j14 : pairJob 7 2 node24 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j15 : pairJob 7 2 node24 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j16 : pairJob 7 2 node24 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j17 : pairJob 7 2 node24 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j18 : pairJob 7 2 node24 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j19 : pairJob 7 2 node24 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node24j20 : pairJob 7 2 node24 20 = false := by decide +kernel
theorem node24Done : optimized 8 2 node24 = false := by
  apply excludeSecond 7 2 node24 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node24j0
  · exact node24j1
  · exact node24j2
  · exact node24j3
  · exact node24j4
  · exact node24j5
  · exact node24j6
  · exact node24j7
  · exact node24j8
  · exact node24j9
  · exact node24j10
  · exact node24j11
  · exact node24j12
  · exact node24j13
  · exact node24j14
  · exact node24j15
  · exact node24j16
  · exact node24j17
  · exact node24j18
  · exact node24j19
  · exact node24j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble11_0 (next : ℕ → List W → Bool) (h0 : next 2 node24 = false) : evalSub next 11 0 = false := by
  change ((false || (false || false)) || next 2 node24) = false
  simp only [h0, Bool.or_false]
theorem sub11_0 : subJob 11 0 = false :=
  assemble11_0 (optimized 8) node24Done

def node25 : List W := [0xffffffe00ff803f7fbfdfeff7fb, 0x7fffe00ff801269349a4d2693, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j0 : pairJob 7 2 node25 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j1 : pairJob 7 2 node25 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j2 : pairJob 7 2 node25 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j3 : pairJob 7 2 node25 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j4 : pairJob 7 2 node25 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j5 : pairJob 7 2 node25 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j6 : pairJob 7 2 node25 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j7 : pairJob 7 2 node25 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j8 : pairJob 7 2 node25 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j9 : pairJob 7 2 node25 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j10 : pairJob 7 2 node25 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j11 : pairJob 7 2 node25 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j12 : pairJob 7 2 node25 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j13 : pairJob 7 2 node25 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j14 : pairJob 7 2 node25 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j15 : pairJob 7 2 node25 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j16 : pairJob 7 2 node25 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j17 : pairJob 7 2 node25 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j18 : pairJob 7 2 node25 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j19 : pairJob 7 2 node25 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node25j20 : pairJob 7 2 node25 20 = false := by decide +kernel
theorem node25Done : optimized 8 2 node25 = false := by
  apply excludeSecond 7 2 node25 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node25j0
  · exact node25j1
  · exact node25j2
  · exact node25j3
  · exact node25j4
  · exact node25j5
  · exact node25j6
  · exact node25j7
  · exact node25j8
  · exact node25j9
  · exact node25j10
  · exact node25j11
  · exact node25j12
  · exact node25j13
  · exact node25j14
  · exact node25j15
  · exact node25j16
  · exact node25j17
  · exact node25j18
  · exact node25j19
  · exact node25j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble11_1 (next : ℕ → List W → Bool) (h0 : next 2 node25 = false) : evalSub next 11 1 = false := by
  change ((false || (false || false)) || next 2 node25) = false
  simp only [h0, Bool.or_false]
theorem sub11_1 : subJob 11 1 = false :=
  assemble11_1 (optimized 8) node25Done
theorem done11 : job 11 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub11_0
  · exact sub11_1

def node26 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j0 : pairJob 7 3 node26 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j1 : pairJob 7 3 node26 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j2 : pairJob 7 3 node26 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j3 : pairJob 7 3 node26 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j4 : pairJob 7 3 node26 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j5 : pairJob 7 3 node26 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j6 : pairJob 7 3 node26 6 = false := by decide +kernel
def dp26p7u0v3 : List W := [0x3fe00000002211088442211, 0xff803ffff000023b1d8ec763b1d, 0x7fffe00ff801269349a4d2693, 0x3ffff000020904824120904, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p7u0v3Done : optimized 7 1 dp26p7u0v3 = false := by decide +kernel
def dp26p7u1v2 : List W := [0xfffffffffff8033f9fcfe7f3f9f, 0x7fffe00ff801269349a4d2693, 0x3ffff000020904824120904, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p7u1v2R0 : ∀ i : Fin 5, pairJob 6 2 dp26p7u1v2 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p7u1v2R1 : ∀ i : Fin 8, pairJob 6 2 dp26p7u1v2 (5+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p7u1v2R2 : ∀ i : Fin 2, pairJob 6 2 dp26p7u1v2 (13+i.val) = false := by decide +kernel
theorem dp26p7u1v2Done : optimized 7 2 dp26p7u1v2 = false := by
  apply excludeSecond 6 2 dp26p7u1v2 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 5
  · have e := dp26p7u1v2R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp26p7u1v2 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 13
  · have e := dp26p7u1v2R1 ⟨i.val-5,by omega⟩
    change pairJob 6 2 dp26p7u1v2 (5+(i.val-5)) = false at e
    rwa [show 5+(i.val-5) = i.val by omega] at e
  have e := dp26p7u1v2R2 ⟨i.val-13,by omega⟩
  change pairJob 6 2 dp26p7u1v2 (13+(i.val-13)) = false at e
  rwa [show 13+(i.val-13) = i.val by omega] at e
def dp26p7u1v3 : List W := [0xfffffffffff8033f9fcfe7f3f9f, 0xff803ffff000023b1d8ec763b1d, 0x7fffe00ff801269349a4d2693, 0x3ffff000020904824120904, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p7u1v3Done : optimized 7 1 dp26p7u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p7Only (next : ℕ → List W → Bool) (h0 : next 1 dp26p7u0v3 = false) (h1 : next 2 dp26p7u1v2 = false) (h2 : next 1 dp26p7u1v3 = false) : abstractPair next 3 node26 7 = false := by
  change (((false || (false || false)) || next 1 dp26p7u0v3) || (((false || (false || next 2 dp26p7u1v2)) || next 1 dp26p7u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node26j7 : pairJob 7 3 node26 7 = false := dp26p7Only (optimized 7) dp26p7u0v3Done dp26p7u1v2Done dp26p7u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j8 : pairJob 7 3 node26 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j9 : pairJob 7 3 node26 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j10 : pairJob 7 3 node26 10 = false := by decide +kernel
def dp26p11u0v1 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v1R0 : ∀ i : Fin 2, pairJob 6 2 dp26p11u0v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v1R1 : ∀ i : Fin 1, pairJob 6 2 dp26p11u0v1 (2+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v1R2 : ∀ i : Fin 3, pairJob 6 2 dp26p11u0v1 (3+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v1R3 : ∀ i : Fin 2, pairJob 6 2 dp26p11u0v1 (6+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v1R4 : ∀ i : Fin 5, pairJob 6 2 dp26p11u0v1 (8+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v1R5 : ∀ i : Fin 2, pairJob 6 2 dp26p11u0v1 (13+i.val) = false := by decide +kernel
theorem dp26p11u0v1Done : optimized 7 2 dp26p11u0v1 = false := by
  apply excludeSecond 6 2 dp26p11u0v1 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 2
  · have e := dp26p11u0v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp26p11u0v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 3
  · have e := dp26p11u0v1R1 ⟨i.val-2,by omega⟩
    change pairJob 6 2 dp26p11u0v1 (2+(i.val-2)) = false at e
    rwa [show 2+(i.val-2) = i.val by omega] at e
  by_cases h2 : i.val < 6
  · have e := dp26p11u0v1R2 ⟨i.val-3,by omega⟩
    change pairJob 6 2 dp26p11u0v1 (3+(i.val-3)) = false at e
    rwa [show 3+(i.val-3) = i.val by omega] at e
  by_cases h3 : i.val < 8
  · have e := dp26p11u0v1R3 ⟨i.val-6,by omega⟩
    change pairJob 6 2 dp26p11u0v1 (6+(i.val-6)) = false at e
    rwa [show 6+(i.val-6) = i.val by omega] at e
  by_cases h4 : i.val < 13
  · have e := dp26p11u0v1R4 ⟨i.val-8,by omega⟩
    change pairJob 6 2 dp26p11u0v1 (8+(i.val-8)) = false at e
    rwa [show 8+(i.val-8) = i.val by omega] at e
  have e := dp26p11u0v1R5 ⟨i.val-13,by omega⟩
  change pairJob 6 2 dp26p11u0v1 (13+(i.val-13)) = false at e
  rwa [show 13+(i.val-13) = i.val by omega] at e
def dp26p11u0v3 : List W := [0xffffc0000000004020100804020, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v3R0 : ∀ i : Fin 11, pairJob 6 1 dp26p11u0v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u0v3R1 : ∀ i : Fin 10, pairJob 6 1 dp26p11u0v3 (11+i.val) = false := by decide +kernel
theorem dp26p11u0v3Done : optimized 7 1 dp26p11u0v3 = false := by
  apply excludeSecond 6 1 dp26p11u0v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 11
  · have e := dp26p11u0v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp26p11u0v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp26p11u0v3R1 ⟨i.val-11,by omega⟩
  change pairJob 6 1 dp26p11u0v3 (11+(i.val-11)) = false at e
  rwa [show 11+(i.val-11) = i.val by omega] at e
def dp26p11u1v3 : List W := [0xffffc0000007fffffffffffffff, 0xffffc0000007fc4e271389c4e27, 0xffffc000000003f1f8fc7e3f1f8, 0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11u1v3Done : optimized 7 1 dp26p11u1v3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p11Only (next : ℕ → List W → Bool) (h0 : next 2 dp26p11u0v1 = false) (h1 : next 1 dp26p11u0v3 = false) (h2 : next 1 dp26p11u1v3 = false) : abstractPair next 3 node26 11 = false := by
  change (((false || (next 2 dp26p11u0v1 || false)) || next 1 dp26p11u0v3) || (((false || (false || false)) || next 1 dp26p11u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node26j11 : pairJob 7 3 node26 11 = false := dp26p11Only (optimized 7) dp26p11u0v1Done dp26p11u0v3Done dp26p11u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j12 : pairJob 7 3 node26 12 = false := by decide +kernel
def dp26p13u0v3 : List W := [0x9048241209048, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u0v3Done : optimized 7 1 dp26p13u0v3 = false := by decide +kernel
def dp26p13u1v1 : List W := [0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u1v1R0 : ∀ i : Fin 3, pairJob 6 2 dp26p13u1v1 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u1v1R1 : ∀ i : Fin 1, pairJob 6 2 dp26p13u1v1 (3+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u1v1R2 : ∀ i : Fin 8, pairJob 6 2 dp26p13u1v1 (4+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u1v1R3 : ∀ i : Fin 3, pairJob 6 2 dp26p13u1v1 (12+i.val) = false := by decide +kernel
theorem dp26p13u1v1Done : optimized 7 2 dp26p13u1v1 = false := by
  apply excludeSecond 6 2 dp26p13u1v1 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  by_cases h0 : i.val < 3
  · have e := dp26p13u1v1R0 ⟨i.val-0,by omega⟩
    change pairJob 6 2 dp26p13u1v1 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  by_cases h1 : i.val < 4
  · have e := dp26p13u1v1R1 ⟨i.val-3,by omega⟩
    change pairJob 6 2 dp26p13u1v1 (3+(i.val-3)) = false at e
    rwa [show 3+(i.val-3) = i.val by omega] at e
  by_cases h2 : i.val < 12
  · have e := dp26p13u1v1R2 ⟨i.val-4,by omega⟩
    change pairJob 6 2 dp26p13u1v1 (4+(i.val-4)) = false at e
    rwa [show 4+(i.val-4) = i.val by omega] at e
  have e := dp26p13u1v1R3 ⟨i.val-12,by omega⟩
  change pairJob 6 2 dp26p13u1v1 (12+(i.val-12)) = false at e
  rwa [show 12+(i.val-12) = i.val by omega] at e
def dp26p13u1v3 : List W := [0xffffc01ffffffff1f8fc7e3f1f8, 0x1ffffffc9048241209048, 0xffffc000000003f1f8fc7e3f1f8, 0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0xffffc0000007fc4e271389c4e27, 0x7fffe00ff801269349a4d2693]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u1v3R0 : ∀ i : Fin 13, pairJob 6 1 dp26p13u1v3 (0+i.val) = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13u1v3R1 : ∀ i : Fin 8, pairJob 6 1 dp26p13u1v3 (13+i.val) = false := by decide +kernel
theorem dp26p13u1v3Done : optimized 7 1 dp26p13u1v3 = false := by
  apply excludeSecond 6 1 dp26p13u1v3 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  by_cases h0 : i.val < 13
  · have e := dp26p13u1v3R0 ⟨i.val-0,by omega⟩
    change pairJob 6 1 dp26p13u1v3 (0+(i.val-0)) = false at e
    rwa [show 0+(i.val-0) = i.val by omega] at e
  have e := dp26p13u1v3R1 ⟨i.val-13,by omega⟩
  change pairJob 6 1 dp26p13u1v3 (13+(i.val-13)) = false at e
  rwa [show 13+(i.val-13) = i.val by omega] at e
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem dp26p13Only (next : ℕ → List W → Bool) (h0 : next 1 dp26p13u0v3 = false) (h1 : next 2 dp26p13u1v1 = false) (h2 : next 1 dp26p13u1v3 = false) : abstractPair next 3 node26 13 = false := by
  change (((false || (false || false)) || next 1 dp26p13u0v3) || (((false || (next 2 dp26p13u1v1 || false)) || next 1 dp26p13u1v3) || false)) = false
  simp only [h0, h1, h2, Bool.or_false]
theorem node26j13 : pairJob 7 3 node26 13 = false := dp26p13Only (optimized 7) dp26p13u0v3Done dp26p13u1v1Done dp26p13u1v3Done
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node26j14 : pairJob 7 3 node26 14 = false := by decide +kernel
theorem node26Done : optimized 8 3 node26 = false := by
  apply excludeSecond 7 3 node26 (by decide +kernel)
  change ∀ i : Fin 15, _
  intro i
  fin_cases i
  · exact node26j0
  · exact node26j1
  · exact node26j2
  · exact node26j3
  · exact node26j4
  · exact node26j5
  · exact node26j6
  · exact node26j7
  · exact node26j8
  · exact node26j9
  · exact node26j10
  · exact node26j11
  · exact node26j12
  · exact node26j13
  · exact node26j14

def node27 : List W := [0x3ffff000020904824120904, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j0 : pairJob 7 2 node27 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j1 : pairJob 7 2 node27 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j2 : pairJob 7 2 node27 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j3 : pairJob 7 2 node27 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j4 : pairJob 7 2 node27 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j5 : pairJob 7 2 node27 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j6 : pairJob 7 2 node27 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j7 : pairJob 7 2 node27 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j8 : pairJob 7 2 node27 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j9 : pairJob 7 2 node27 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j10 : pairJob 7 2 node27 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j11 : pairJob 7 2 node27 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j12 : pairJob 7 2 node27 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j13 : pairJob 7 2 node27 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j14 : pairJob 7 2 node27 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j15 : pairJob 7 2 node27 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j16 : pairJob 7 2 node27 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j17 : pairJob 7 2 node27 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j18 : pairJob 7 2 node27 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j19 : pairJob 7 2 node27 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node27j20 : pairJob 7 2 node27 20 = false := by decide +kernel
theorem node27Done : optimized 8 2 node27 = false := by
  apply excludeSecond 7 2 node27 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node27j0
  · exact node27j1
  · exact node27j2
  · exact node27j3
  · exact node27j4
  · exact node27j5
  · exact node27j6
  · exact node27j7
  · exact node27j8
  · exact node27j9
  · exact node27j10
  · exact node27j11
  · exact node27j12
  · exact node27j13
  · exact node27j14
  · exact node27j15
  · exact node27j16
  · exact node27j17
  · exact node27j18
  · exact node27j19
  · exact node27j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble12_0 (next : ℕ → List W → Bool) (h0 : next 3 node26 = false) (h1 : next 2 node27 = false) : evalSub next 12 0 = false := by
  change ((false || (next 3 node26 || false)) || next 2 node27) = false
  simp only [h0, h1, Bool.or_false]
theorem sub12_0 : subJob 12 0 = false :=
  assemble12_0 (optimized 8) node26Done node27Done

def node28 : List W := [0xff803ffff00003fffffffffffff, 0xff803ffff000023b1d8ec763b1d, 0x3ffff00003cde6f379bcde6, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xffffc000000003f1f8fc7e3f1f8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j0 : pairJob 7 2 node28 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j1 : pairJob 7 2 node28 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j2 : pairJob 7 2 node28 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j3 : pairJob 7 2 node28 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j4 : pairJob 7 2 node28 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j5 : pairJob 7 2 node28 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j6 : pairJob 7 2 node28 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j7 : pairJob 7 2 node28 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j8 : pairJob 7 2 node28 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j9 : pairJob 7 2 node28 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j10 : pairJob 7 2 node28 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j11 : pairJob 7 2 node28 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j12 : pairJob 7 2 node28 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j13 : pairJob 7 2 node28 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j14 : pairJob 7 2 node28 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j15 : pairJob 7 2 node28 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j16 : pairJob 7 2 node28 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j17 : pairJob 7 2 node28 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j18 : pairJob 7 2 node28 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j19 : pairJob 7 2 node28 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node28j20 : pairJob 7 2 node28 20 = false := by decide +kernel
theorem node28Done : optimized 8 2 node28 = false := by
  apply excludeSecond 7 2 node28 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node28j0
  · exact node28j1
  · exact node28j2
  · exact node28j3
  · exact node28j4
  · exact node28j5
  · exact node28j6
  · exact node28j7
  · exact node28j8
  · exact node28j9
  · exact node28j10
  · exact node28j11
  · exact node28j12
  · exact node28j13
  · exact node28j14
  · exact node28j15
  · exact node28j16
  · exact node28j17
  · exact node28j18
  · exact node28j19
  · exact node28j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble12_1 (next : ℕ → List W → Bool) (h0 : next 2 node28 = false) : evalSub next 12 1 = false := by
  change ((false || (false || false)) || next 2 node28) = false
  simp only [h0, Bool.or_false]
theorem sub12_1 : subJob 12 1 = false :=
  assemble12_1 (optimized 8) node28Done
theorem done12 : job 12 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub12_0
  · exact sub12_1

def node29 : List W := [0xff80000000000231188c4623118, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j0 : pairJob 7 2 node29 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j1 : pairJob 7 2 node29 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j2 : pairJob 7 2 node29 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j3 : pairJob 7 2 node29 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j4 : pairJob 7 2 node29 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j5 : pairJob 7 2 node29 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j6 : pairJob 7 2 node29 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j7 : pairJob 7 2 node29 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j8 : pairJob 7 2 node29 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j9 : pairJob 7 2 node29 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j10 : pairJob 7 2 node29 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j11 : pairJob 7 2 node29 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j12 : pairJob 7 2 node29 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j13 : pairJob 7 2 node29 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j14 : pairJob 7 2 node29 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j15 : pairJob 7 2 node29 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j16 : pairJob 7 2 node29 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j17 : pairJob 7 2 node29 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j18 : pairJob 7 2 node29 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j19 : pairJob 7 2 node29 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node29j20 : pairJob 7 2 node29 20 = false := by decide +kernel
theorem node29Done : optimized 8 2 node29 = false := by
  apply excludeSecond 7 2 node29 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node29j0
  · exact node29j1
  · exact node29j2
  · exact node29j3
  · exact node29j4
  · exact node29j5
  · exact node29j6
  · exact node29j7
  · exact node29j8
  · exact node29j9
  · exact node29j10
  · exact node29j11
  · exact node29j12
  · exact node29j13
  · exact node29j14
  · exact node29j15
  · exact node29j16
  · exact node29j17
  · exact node29j18
  · exact node29j19
  · exact node29j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble13_0 (next : ℕ → List W → Bool) (h0 : next 2 node29 = false) : evalSub next 13 0 = false := by
  change ((false || (false || false)) || next 2 node29) = false
  simp only [h0, Bool.or_false]
theorem sub13_0 : subJob 13 0 = false :=
  assemble13_0 (optimized 8) node29Done

def node30 : List W := [0xfffffffff00003fbfdfeff7fbfd, 0xff803ffff000023b1d8ec763b1d, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0x3ffff00003cde6f379bcde6]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j0 : pairJob 7 2 node30 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j1 : pairJob 7 2 node30 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j2 : pairJob 7 2 node30 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j3 : pairJob 7 2 node30 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j4 : pairJob 7 2 node30 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j5 : pairJob 7 2 node30 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j6 : pairJob 7 2 node30 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j7 : pairJob 7 2 node30 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j8 : pairJob 7 2 node30 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j9 : pairJob 7 2 node30 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j10 : pairJob 7 2 node30 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j11 : pairJob 7 2 node30 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j12 : pairJob 7 2 node30 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j13 : pairJob 7 2 node30 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j14 : pairJob 7 2 node30 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j15 : pairJob 7 2 node30 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j16 : pairJob 7 2 node30 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j17 : pairJob 7 2 node30 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j18 : pairJob 7 2 node30 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j19 : pairJob 7 2 node30 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node30j20 : pairJob 7 2 node30 20 = false := by decide +kernel
theorem node30Done : optimized 8 2 node30 = false := by
  apply excludeSecond 7 2 node30 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node30j0
  · exact node30j1
  · exact node30j2
  · exact node30j3
  · exact node30j4
  · exact node30j5
  · exact node30j6
  · exact node30j7
  · exact node30j8
  · exact node30j9
  · exact node30j10
  · exact node30j11
  · exact node30j12
  · exact node30j13
  · exact node30j14
  · exact node30j15
  · exact node30j16
  · exact node30j17
  · exact node30j18
  · exact node30j19
  · exact node30j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble13_1 (next : ℕ → List W → Bool) (h0 : next 2 node30 = false) : evalSub next 13 1 = false := by
  change ((false || (false || false)) || next 2 node30) = false
  simp only [h0, Bool.or_false]
theorem sub13_1 : subJob 13 1 = false :=
  assemble13_1 (optimized 8) node30Done
theorem done13 : job 13 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub13_0
  · exact sub13_1

def node31 : List W := [0x3c1e0f0783c1e0, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j0 : pairJob 7 2 node31 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j1 : pairJob 7 2 node31 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j2 : pairJob 7 2 node31 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j3 : pairJob 7 2 node31 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j4 : pairJob 7 2 node31 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j5 : pairJob 7 2 node31 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j6 : pairJob 7 2 node31 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j7 : pairJob 7 2 node31 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j8 : pairJob 7 2 node31 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j9 : pairJob 7 2 node31 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j10 : pairJob 7 2 node31 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j11 : pairJob 7 2 node31 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j12 : pairJob 7 2 node31 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j13 : pairJob 7 2 node31 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j14 : pairJob 7 2 node31 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j15 : pairJob 7 2 node31 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j16 : pairJob 7 2 node31 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j17 : pairJob 7 2 node31 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j18 : pairJob 7 2 node31 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j19 : pairJob 7 2 node31 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node31j20 : pairJob 7 2 node31 20 = false := by decide +kernel
theorem node31Done : optimized 8 2 node31 = false := by
  apply excludeSecond 7 2 node31 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node31j0
  · exact node31j1
  · exact node31j2
  · exact node31j3
  · exact node31j4
  · exact node31j5
  · exact node31j6
  · exact node31j7
  · exact node31j8
  · exact node31j9
  · exact node31j10
  · exact node31j11
  · exact node31j12
  · exact node31j13
  · exact node31j14
  · exact node31j15
  · exact node31j16
  · exact node31j17
  · exact node31j18
  · exact node31j19
  · exact node31j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble14_0 (next : ℕ → List W → Bool) (h0 : next 2 node31 = false) : evalSub next 14 0 = false := by
  change ((false || (false || false)) || next 2 node31) = false
  simp only [h0, Bool.or_false]
theorem sub14_0 : subJob 14 0 = false :=
  assemble14_0 (optimized 8) node31Done

def node32 : List W := [0xfffffffff00003fdfeff7fbfdfe, 0x3ffff00003cde6f379bcde6, 0xffffc000000003f1f8fc7e3f1f8, 0xffffc0000007fc4e271389c4e27, 0x1ffffffc9048241209048, 0x7fffe00ff801269349a4d2693, 0xff803ffff000023b1d8ec763b1d]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j0 : pairJob 7 2 node32 0 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j1 : pairJob 7 2 node32 1 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j2 : pairJob 7 2 node32 2 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j3 : pairJob 7 2 node32 3 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j4 : pairJob 7 2 node32 4 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j5 : pairJob 7 2 node32 5 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j6 : pairJob 7 2 node32 6 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j7 : pairJob 7 2 node32 7 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j8 : pairJob 7 2 node32 8 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j9 : pairJob 7 2 node32 9 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j10 : pairJob 7 2 node32 10 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j11 : pairJob 7 2 node32 11 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j12 : pairJob 7 2 node32 12 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j13 : pairJob 7 2 node32 13 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j14 : pairJob 7 2 node32 14 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j15 : pairJob 7 2 node32 15 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j16 : pairJob 7 2 node32 16 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j17 : pairJob 7 2 node32 17 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j18 : pairJob 7 2 node32 18 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j19 : pairJob 7 2 node32 19 = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem node32j20 : pairJob 7 2 node32 20 = false := by decide +kernel
theorem node32Done : optimized 8 2 node32 = false := by
  apply excludeSecond 7 2 node32 (by decide +kernel)
  change ∀ i : Fin 21, _
  intro i
  fin_cases i
  · exact node32j0
  · exact node32j1
  · exact node32j2
  · exact node32j3
  · exact node32j4
  · exact node32j5
  · exact node32j6
  · exact node32j7
  · exact node32j8
  · exact node32j9
  · exact node32j10
  · exact node32j11
  · exact node32j12
  · exact node32j13
  · exact node32j14
  · exact node32j15
  · exact node32j16
  · exact node32j17
  · exact node32j18
  · exact node32j19
  · exact node32j20
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem assemble14_1 (next : ℕ → List W → Bool) (h0 : next 2 node32 = false) : evalSub next 14 1 = false := by
  change ((false || (false || false)) || next 2 node32) = false
  simp only [h0, Bool.or_false]
theorem sub14_1 : subJob 14 1 = false :=
  assemble14_1 (optimized 8) node32Done
theorem done14 : job 14 = false := by
  apply joinJobs
  intro j
  fin_cases j
  · exact sub14_0
  · exact sub14_1
set_option maxRecDepth 32000 in
theorem jobDone (i : Fin 15) : job i = false := by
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

set_option maxRecDepth 32000 in
theorem full_search : search 9 inputs = false := by
  change rootTest (optimized 9) = false
  rw [rootOnly]
  change (false || (pairs inputs).any (fun (a,b,r) => dispatch 4 (optimized 8) a b r)) = false
  simp only [Bool.false_or]
  apply List.any_eq_false.mpr
  intro e he
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem he
  have hi' : i < 15 := hi
  have h := jobDone ⟨i,hi'⟩
  change job i = false at h
  unfold job at h
  rw [List.getElem?_eq_getElem hi,eq] at h
  rcases e with ⟨a,b,r⟩
  exact fun ht => Bool.noConfusion (h.symm.trans ht)

theorem monoLower (C : Circuit) (hm : Monotone2 C)
   (hr : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = full x) : 10 ≤ C.size := by
  by_contra! small
  obtain h := get_build C hm hr
  have lift {a b : ℕ} (le : a ≤ b) (h0 : build basicOps goal a inputs.toFinset) :
      build basicOps goal b inputs.toFinset := by
    induction le with
    | refl => exact h0
    | step _ ih => exact Or.inl ih
  have low : C.gates.length ≤ 9 := by change C.size ≤ 9; omega
  exact Bool.noConfusion (full_search.symm.trans (search_complete 9 inputs inputs_nodup (lift low h)))
end PEqualNP.Outside.V_meta_77006__k10.Mono

open PEqualNP.Outside.V_meta_77006__k10 in
theorem PEqualNP.Outside.V_meta_77006__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366624897224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366624897224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  constructor
  · refine ⟨Certificate.wit,?_,Certificate.wit_sz,Certificate.wit_ev⟩
    intro g hg
    obtain ⟨op,cap⟩ := Certificate.wit_mono g hg
    exact ⟨op.elim Or.inl (fun h => Or.inr (Or.inl h)),cap⟩
  · intro s hs
    obtain ⟨C,hm,hsize,hev⟩ := Certificate.main s hs
    exact le_trans (Mono.monoLower C hm hev) hsize
