/- Conditional proof for the reduction of the 41-point case.
   The five small types and both terminal weight families, plus the
   earlier size inputs, are hypotheses. No LRAT evidence is checked here.
   Lean 4.37.1. This standalone text uses Init. -/
import Init

namespace Heptagon
set_option autoImplicit false

/-- On the four turns of a sorted quartet, neither sign has a gap. -/
structure Row (A B C D : Prop) : Prop where
  ac : A → C → B
  ad : A → D → B ∧ C
  bd : B → D → C
  nac : ¬A → ¬C → ¬B
  nad : ¬A → ¬D → ¬B ∧ ¬C
  nbd : ¬B → ¬D → ¬C

variable {A B C D : Prop}

theorem Row.rev (r : Row A B C D) : Row D C B A :=
  ⟨fun d b => r.bd b d, fun d a => (r.ad a d).symm, fun c a => r.ac a c,
   fun d b => r.nbd b d, fun d a => (r.nad a d).symm, fun c a => r.nac a c⟩

theorem Row.ab (r : Row A B C D) (a : ¬A) (b : B) : C ∧ D := by
  have d := Classical.byContradiction fun nd => (r.nad a nd).1 b
  exact ⟨r.bd b d,d⟩

theorem Row.bc (r : Row A B C D) (b : ¬B) (c : C) : ¬A ∧ D :=
  ⟨fun a => b (r.ac a c), Classical.byContradiction fun nd => r.nbd b nd c⟩

theorem Row.cd (r : Row A B C D) (c : C) (d : ¬D) : A ∧ B :=
  (r.rev.ab d c).symm

theorem Row.ncd (r : Row A B C D) (c : ¬C) (d : D) : ¬A ∧ ¬B :=
  ⟨fun a => c (r.ad a d).2,fun b => c (r.bd b d)⟩

structure Packet (α : Type) where
  lt : α → α → Prop
  pos : α → α → α → Prop
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  asymm : ∀ {a b}, lt a b → ¬lt b a
  tri : ∀ a b, lt a b ∨ a = b ∨ lt b a
  packet : ∀ {a b c d}, lt a b → lt b c → lt c d →
    Row (pos a b c) (pos a b d) (pos a c d) (pos b c d)

namespace Packet

variable {α : Type} {P : Packet α} {a b c d e f g h i j : α}

def rev (P : Packet α) : Packet α where
  lt a b := P.lt b a
  pos a b c := P.pos c b a
  trans h k := P.trans k h
  asymm h := P.asymm h
  tri a b := (P.tri b a).imp_right (Or.imp_left Eq.symm)
  packet h k m := (P.packet m k h).rev

@[simp] theorem rev_rev (P : Packet α) : P.rev.rev = P := rfl

def turn (P : Packet α) : Bool → α → α → α → Prop
  | true, a,b,c => P.pos a b c
  | false, a,b,c => ¬P.pos a b c

structure Four (P : Packet α) (s : Bool) (a b c d : α) : Prop where
  ab : P.lt a b
  bc : P.lt b c
  cd : P.lt c d
  abc : P.turn s a b c
  bcd : P.turn s b c d

structure Five (P : Packet α) (s : Bool) (a b c d e : α) : Prop extends P.Four s a b c d where
  de : P.lt d e
  cde : P.turn s c d e

structure Six (P : Packet α) (s : Bool) (a b c d e f : α) : Prop extends P.Five s a b c d e where
  ef : P.lt e f
  def' : P.turn s d e f

variable {s : Bool}

theorem turn_rev (r : P.turn s a b c) : P.rev.turn s c b a := by
  cases s <;> exact r

theorem Four.rev (r : P.Four s a b c d) : P.rev.Four s d c b a :=
  ⟨r.cd,r.bc,r.ab,turn_rev r.bcd,turn_rev r.abc⟩

theorem Five.tail (r : P.Five s a b c d e) : P.Four s b c d e :=
  ⟨r.bc,r.cd,r.de,r.bcd,r.cde⟩

theorem Five.rev (r : P.Five s a b c d e) : P.rev.Five s e d c b a :=
  ⟨r.tail.rev,r.ab,turn_rev r.abc⟩

theorem Six.tail (r : P.Six s a b c d e f) : P.Five s b c d e f :=
  ⟨r.toFive.tail,r.ef,r.def'⟩

theorem Six.rev (r : P.Six s a b c d e f) : P.rev.Six s f e d c b a :=
  ⟨r.tail.rev,r.ab,turn_rev r.abc⟩

theorem Four.drop (r : P.Four s a b c d) : P.turn s a b d ∧ P.turn s a c d := by
  have k := P.packet r.ab r.bc r.cd
  cases s
  · exact k.nad r.abc r.bcd
  · exact k.ad r.abc r.bcd

theorem Four.ac (r : P.Four s a b c d) : P.lt a c := P.trans r.ab r.bc
theorem Four.bd (r : P.Four s a b c d) : P.lt b d := P.trans r.bc r.cd
theorem Four.ad (r : P.Four s a b c d) : P.lt a d := P.trans r.ac r.cd

theorem Five.ae (r : P.Five s a b c d e) : P.lt a e := P.trans r.ad r.de
theorem Six.af (r : P.Six s a b c d e f) : P.lt a f := P.trans r.ae r.ef

theorem Five.mid (r : P.Five s a b c d e) : P.Four s a b d e :=
  ⟨r.ab,r.bd,r.de,r.drop.1,r.tail.drop.2⟩

end Packet
end Heptagon

/- Core of the conditional reduction for 40. Packet and Five are defined
   in Splice. The carrier is enumerated by a strictly increasing list. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Forty

variable {α : Type} {L : List α} {A B : α → Prop} {x : α}

def names (L : List α) (A : α → Prop) := L.filter (fun x => decide (A x))
def num (L : List α) (A : α → Prop) := (names L A).length

@[simp] theorem member : x ∈ names L A ↔ x ∈ L ∧ A x := by
  simp [names]

@[simp] theorem flip : names L.reverse A = (names L A).reverse := by
  simp [names]

@[simp] theorem count_flip : num L.reverse A = num L A := by
  simp [num]

theorem mono (L : List α) (imp : ∀ x, A x → B x) : num L A ≤ num L B := by
  induction L with
  | nil => simp [num,names]
  | cons x t h =>
    unfold num names at *
    by_cases h₁ : A x
    · simp [h₁,imp x h₁,h]
    · by_cases h₂ : B x <;> simp [h₁,h₂,h] <;> omega

theorem split (L : List α) {C : α → Prop}
    (both : ∀ x, A x → B x → False) (all : ∀ x, C x ↔ A x ∨ B x) :
    num L C = num L A + num L B := by
  induction L with
  | nil => simp [num,names]
  | cons x t h =>
    unfold num names at *
    by_cases h₁ : A x
    · have h₂ : ¬B x := both x h₁
      simp [all x,h₁,h₂,h,Nat.add_assoc,Nat.add_comm]
    · by_cases h₂ : B x <;> simp [all x,h₁,h₂,h,Nat.add_comm,Nat.add_left_comm]

theorem complement (L : List α) (A : α → Prop) :
    L.length = num L A + num L (fun x => ¬A x) := by
  have h := split (A:=A) (B:=fun x => ¬A x) (C:=fun _ => True)
    L (fun _ a b => b a) (fun x => iff_of_true trivial (Classical.em (A x)))
  have all : names L (fun _ => True) = L :=
    List.filter_eq_self.mpr (by simp)
  rw [←h, num, all]

theorem prefix_mem (L : List α) {k : Nat} (keep : ∀ x ∈ L.take k, A x) :
    (names L A).take k = L.take k := by
  induction L generalizing k with
  | nil => simp [names]
  | cons x t h =>
    cases k with
    | zero => simp
    | succ j =>
      have first : A x := keep x (by simp)
      have tail : ∀ y ∈ t.take j, A y := by
        intro y m
        exact keep y (by simp [m])
      simp [names] at *
      simp [first,h tail]

def pick (L : List α) (A : α → Prop) (k : Nat) := (names L A).take k

theorem picked {k : Nat} (m : x ∈ pick L A k) : A x :=
  (member.mp (List.mem_of_mem_take m)).2

theorem pick_size {k : Nat} (fits : k ≤ num L A) : (pick L A k).length = k :=
  List.length_take.trans (Nat.min_eq_left fits)

theorem pick_anchors {k : Nat} (fits : 3 ≤ k) (keep : ∀ x ∈ L.take 3, A x) :
    ∀ x ∈ L.take 3, x ∈ pick L A k := by
  intro x hx
  have h : x ∈ (pick L A k).take 3 := by
    rw [pick, List.take_take, Nat.min_eq_left fits,prefix_mem _ keep]
    exact hx
  exact List.mem_of_mem_take h

end Heptagon.Forty
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {L : List α} {s t : Bool} {v x y z a b c d : α}

def NoSix (P : Packet α) := ∀ {s a b c d e f}, P.Six s a b c d e f → False

theorem NoSix.rev (h : P.NoSix) : P.rev.NoSix :=
  fun f => h f.rev

theorem lt_ne (h : P.lt x y) : x ≠ y := by
  intro hx
  subst y
  exact P.asymm h h

structure Listing (P : Packet α) (L : List α) : Prop where
  sorted : List.Pairwise P.lt L
  full : ∀ x, x ∈ L

theorem Listing.nodup (h : P.Listing L) : L.Nodup :=
  List.Pairwise.imp (fun f => lt_ne f) h.sorted

theorem Listing.rev (h : P.Listing L) : P.rev.Listing L.reverse :=
  ⟨List.pairwise_reverse.mpr h.sorted, fun x => List.mem_reverse.mpr (h.full x)⟩

theorem Listing.ordinary (h : P.Listing L) (S : α → Prop) {k : Nat} :
    (pick L S k).Nodup :=
  List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist List.filter_sublist h.nodup)

def Begins (P : Packet α) (s : Bool) (x : α) := ∃ a b c d, P.Five s x a b c d
def Ends (P : Packet α) (s : Bool) (x : α) := P.rev.Begins s x

theorem Ends.forward (h : P.Ends s x) : ∃ a b c d, P.Five s a b c d x := by
  obtain ⟨a,b,c,d,f⟩ := h
  exact ⟨d,c,b,a,f.rev⟩

theorem Five.endsAt (g : P.Five s a b c d x) : P.Ends s x :=
  ⟨d,c,b,a,g.rev⟩

theorem Begins.compatible (ok : P.NoSix) (e : P.Ends s x) (b : P.Begins t x) :
    s=t := by
  obtain ⟨u,v,w,r,l⟩ := e.forward
  obtain ⟨i,j,k,m,h⟩ := b
  have ne : ¬P.turn s r x i := fun p => ok ⟨l,h.ab,p⟩
  have nb : ¬P.turn t r x i :=
    fun p => ok ⟨⟨⟨l.de,h.ab,h.bc,p,h.abc⟩,h.cd,h.bcd⟩,h.de,h.cde⟩
  cases s <;> cases t <;> simp [turn] at ne nb ⊢ <;> contradiction

def NotEnd (P : Packet α) (x : α) : Prop := ¬ ∃ s, P.Ends s x
def Mid (P : Packet α) (x : α) : Prop :=
  (∃ s, P.Ends s x) ∧ (∃ t, P.Begins t x)
def Tag (P : Packet α) (s : Bool) (x : α) : Prop :=
  P.Ends s x ∧ P.Begins s x

theorem Tag.mid (h : P.Tag s x) : P.Mid x := ⟨⟨s,h.1⟩,⟨s,h.2⟩⟩

theorem Mid.tags (ok : P.NoSix) (h : P.Mid x) (s : Bool) :
    P.Tag s x ∨ P.Tag (!s) x := by
  obtain ⟨⟨u,e⟩,⟨v,b⟩⟩ := h
  have r := Begins.compatible ok e b
  subst v
  by_cases same : u=s
  · subst u
    exact .inl ⟨e,b⟩
  · rw [←Bool.eq_not_of_ne same]
    exact .inr ⟨e,b⟩

theorem Tag.distinct (ok : P.NoSix) (t : P.Tag s x) : ¬P.Tag (!s) x := by
  intro u
  have h := Begins.compatible ok t.1 u.2
  cases s <;> contradiction

theorem Mid.rev (h : P.Mid x) : P.rev.Mid x := ⟨h.2,h.1⟩

end Heptagon.Packet
end

/- Orient by the heavier side, put every neutral in exactly one class,
   and extract the local one-sided display and both boundary triples. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {L : List α} {x y z : α} {s : Bool}

def LeftPart (P : Packet α) (x : α) :=
  P.NotEnd x ∧ ∃ y s, P.Begins s y ∧ ¬P.lt y x
def HeadSet (P : Packet α) (x : α) := P.LeftPart x ∨ P.Mid x
def Back (P : Packet α) (x : α) := ¬P.HeadSet x

theorem LeftPart.notMid (f : P.LeftPart x) : ¬P.Mid x := fun m => f.1 m.1

theorem Back.noStart (r : P.Back x) : P.rev.NotEnd x := by
  rintro ⟨s,b⟩
  by_cases e : ∃ t, P.Ends t x
  · exact r (.inr ⟨e,s,b⟩)
  · exact r (.inl ⟨e,x,s,b,fun h => P.asymm h h⟩)

theorem Back.turnaround (r : P.Back x) (z : ∃ v, P.Mid v) : P.rev.LeftPart x := by
  refine ⟨r.noStart,?_⟩
  by_cases e : ∃ t, P.Ends t x
  · obtain ⟨t,q⟩ := e
    exact ⟨x,t,q,fun h => P.asymm h h⟩
  · obtain ⟨v,⟨t,b⟩,s,c⟩ := z
    exact ⟨v,t,b,fun h => r (.inl ⟨e,v,s,c,P.asymm h⟩)⟩

theorem exists_mid (size : L.length = 41)
    (l : num L P.NotEnd ≤ 20) (r : num L P.rev.NotEnd ≤ 20) : ∃ x, P.Mid x := by
  apply Classical.byContradiction
  intro n
  have h := mono (A:=fun x => ¬P.NotEnd x) (B:=P.rev.NotEnd) L (by
    intro x m s
    exact n ⟨x,Classical.byContradiction m,s⟩)
  have := complement L P.NotEnd
  omega

theorem Listing.before (l : P.Listing L) (m : y ∈ L.take 3) (xy : P.lt x y) :
    x ∈ L.take 3 := by
  have q := l.full x
  rw [←List.take_append_drop 3 L, List.mem_append] at q
  rcases q with q|q
  · exact q
  · have o := l.sorted
    rw [←List.take_append_drop 3 L] at o
    exact False.elim (P.asymm xy ((List.pairwise_append.mp o).2.2 _ m _ q))

theorem Listing.early (l : P.Listing L) (m : x ∈ L.take 3) : P.NotEnd x := by
  rintro ⟨s,e⟩
  obtain ⟨a,b,c,d,f⟩ := e.forward
  have dm := l.before m f.de
  have cm := l.before dm f.cd
  have bm := l.before cm f.bc
  have d : [b,c,d,x].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
               List.nodup_nil,or_false,not_or]
    exact ⟨⟨lt_ne f.bc,lt_ne f.bd,lt_ne f.tail.ad⟩,
           ⟨lt_ne f.cd,lt_ne f.tail.bd⟩,lt_ne f.de,trivial,trivial⟩
  have sm := d.length_le_of_subset (l₂:=L.take 3) (by
    intro i t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl|rfl <;> assumption)
  simp only [List.length_cons,List.length_nil,List.length_take] at sm
  omega

theorem Listing.first (l : P.Listing L) (m : ∃ v, P.Mid v) :
    ∀ i ∈ L.take 3, P.LeftPart i := by
  obtain ⟨v,e,s,b⟩ := m
  intro i t
  exact ⟨l.early t,v,s,b,fun h => l.early (l.before t h) e⟩

theorem Listing.last (l : P.Listing L) :
    ∀ i ∈ L.reverse.take 3, P.Back i := by
  intro i t inY
  rcases inY with ⟨_,w,s,b,f⟩|⟨_,e⟩
  · rcases P.tri w i with h|h|h
    · exact f h
    · subst w
      exact l.rev.early t ⟨s,b⟩
    · exact l.rev.early (l.rev.before t h) ⟨s,b⟩
  · exact l.rev.early t e

theorem Listing.latest (l : P.Listing L) (m : ∃ v, P.Mid v) :
    ∃ v s, P.Begins s v ∧ ∀ t u, P.Begins u t → ¬ P.lt v t := by
  let R := fun x => ∃ s, P.Begins s x
  have nn : 0 < (names L.reverse R).length := by
    obtain ⟨v,_,e⟩ := m
    exact List.length_pos_iff_exists_mem.mpr ⟨v,member.mpr ⟨l.rev.full v,e⟩⟩
  obtain ⟨v,tail,E⟩ := List.exists_cons_of_length_pos nn
  have hv : v ∈ names L.reverse R := E.symm ▸ List.mem_cons_self
  obtain ⟨s,first⟩ := (member.mp hv).2
  refine ⟨v,s,first,?_⟩
  have sorted : List.Pairwise P.rev.lt (names L.reverse R) :=
    l.rev.sorted.sublist List.filter_sublist
  rw [E] at sorted
  intro t u bt vt
  have mt : t ∈ names L.reverse R := member.mpr ⟨l.rev.full t,u,bt⟩
  rw [E,List.mem_cons] at mt
  rcases mt with rfl|mt
  · exact P.asymm vt vt
  · exact P.asymm vt ((List.pairwise_cons.mp sorted).1 t mt)

theorem listing_size (L : List α) (P : Packet α) :
    L.length = num L P.LeftPart + num L P.Mid + num L P.Back := by
  have e : num L P.HeadSet = num L P.LeftPart + num L P.Mid :=
    Forty.split L (fun _ h => h.notMid) (fun _ => Iff.rfl)
  rw [←e]
  exact complement L P.HeadSet

theorem orient (L : List α) (P : Packet α) (m : ∃ v, P.Mid v)
    (front : num L P.rev.LeftPart ≤ num L P.LeftPart) :
    num L P.Back ≤ num L P.LeftPart :=
  Nat.le_trans (mono L (fun _ h => h.turnaround m)) front

end Heptagon.Packet
end

/- The one-sided implication. None of the hypotheses requires a surviving
   incoming witness for a middle point, or a visible terminal. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {L : List α} {x y : α} {s : Bool}

def EndsIn (P : Packet α) (Y : α → Prop) (s : Bool) (x : α) : Prop :=
  ∃ a b c d, P.Five s a b c d x ∧ Y a ∧ Y b ∧ Y c ∧ Y d ∧ Y x

theorem EndsIn.ambient {Y : α → Prop} (t : P.EndsIn Y s x) : P.Ends s x := by
  obtain ⟨_,_,_,_,e,_⟩ := t
  exact e.endsAt

def SmallIn (P : Packet α) (Y : α → Prop) (x : α) :=
  Y x ∧ ¬∃ t, P.EndsIn Y t x

structure Display (P : Packet α) (Y : α → Prop) (y : α) (s : Bool) : Prop where
  terminal : Y y
  tail : P.Begins s y
  last : ∀ x, Y x → ¬P.lt y x
  noDouble : ∀ x, Y x → P.EndsIn Y true x → P.EndsIn Y false x → False

theorem Listing.display (l : P.Listing L) (ok : P.NoSix) (m : ∃ x, P.Mid x) :
    ∃ y s, P.Display P.HeadSet y s := by
  obtain ⟨w,q,b,top⟩ := l.latest m
  refine ⟨w,q,?_,b,?_,?_⟩
  · by_cases t : ∃ s, P.Ends s w
    · exact .inr ⟨t,q,b⟩
    · exact .inl ⟨t,w,q,b,top w q b⟩
  · rintro x (⟨_,a,t,b',h⟩|⟨_,t,b'⟩) wx
    · rcases P.tri a w with aw|e|wa
      · exact h (P.trans aw wx)
      · subst a
        exact h wx
      · exact top a t b' wa
    · exact top x t b' wx
  · rintro x (⟨u,_⟩|⟨_,t,b'⟩) e f
    · exact u ⟨true,e.ambient⟩
    · have contradict : true=false :=
        (Begins.compatible ok e.ambient b').trans (Begins.compatible ok f.ambient b').symm
      contradiction

theorem Display.weight {Y : α → Prop} (d : P.Display Y y s) (L : List α) :
    num L (fun x => Y x ∧ ¬P.EndsIn Y false x) +
    num L (fun x => Y x ∧ ¬P.EndsIn Y true x) =
    num L Y + num L (P.SmallIn Y) := by
  have n := Forty.split (A:=P.SmallIn Y)
    (B:=fun x => Y x ∧ P.EndsIn Y true x)
    (C:=fun x => Y x ∧ ¬P.EndsIn Y false x) L
    (fun _ h k => h.2 ⟨true,k.2⟩) (by
      intro x
      constructor
      · intro v
        by_cases t : P.EndsIn Y true x
        · exact .inr ⟨v.1,t⟩
        · refine .inl ⟨v.1,?_⟩
          rintro ⟨f|f,h⟩
          · exact v.2 h
          · exact t h
      · rintro (p|p)
        · exact ⟨p.1,fun f => p.2 ⟨false,f⟩⟩
        · exact ⟨p.1,d.noDouble x p.1 p.2⟩)
  have y0 := Forty.split (A:=fun x => Y x ∧ P.EndsIn Y true x)
    (B:=fun x => Y x ∧ ¬P.EndsIn Y true x) (C:=Y) L (fun _ h k => k.2 h.2) (by
      intro x
      constructor
      · intro v
        exact (Classical.em _).imp (fun g => ⟨v,g⟩) (fun g => ⟨v,g⟩)
      · rintro (p|p) <;> exact p.1)
  omega

/-- Input (B5) at a display and the two local numerical exclusions.
    They quantify over both possible choices for the terminal colour. -/
structure Uniform (P : Packet α) (L : List α) : Prop where
  old : ∀ {Y y s}, P.Display Y y s →
    num L (fun x => Y x ∧ ¬P.EndsIn Y false x) +
    num L (fun x => Y x ∧ ¬P.EndsIn Y true x) ≤
      max 42 (num L (P.SmallIn Y) + 26)
  w41 : ∀ {Y y s}, P.Display Y y s → 27 ≤ num L Y →
    41 ≤ num L Y + num L (P.SmallIn Y) → num L (P.SmallIn Y) ≤ 14 → False
  w42 : ∀ {Y y s}, P.Display Y y s → num L Y = 27 →
    num L (P.SmallIn Y) = 15 → False

theorem Uniform.short (h : P.Uniform L) (l : P.Listing L) (ok : P.NoSix)
    (size : L.length=41) (m : ∃ v, P.Mid v)
    (turn : num L P.Back ≤ num L P.LeftPart) : 15 ≤ num L P.Back := by
  obtain ⟨y,s,d⟩ := l.display ok m
  have a : num L P.LeftPart ≤ num L (P.SmallIn P.HeadSet) :=
    mono L (by
      intro x q
      refine ⟨.inl q,?_⟩
      rintro ⟨t,e⟩
      exact q.1 ⟨t,e.ambient⟩)
  have old := h.old d
  rw [d.weight] at old
  have summ : L.length = num L P.HeadSet + num L P.Back := complement L P.HeadSet
  apply Classical.byContradiction
  intro small
  have big : 27 ≤ num L P.HeadSet := by omega
  have hi : 41 ≤ num L P.HeadSet + num L (P.SmallIn P.HeadSet) := by omega
  by_cases u : num L (P.SmallIn P.HeadSet) ≤ 14
  · exact h.w41 d big hi u
  · exact h.w42 d (by omega) (by omega)

end Heptagon.Packet
end

/- Two-sided types. The selected lists name disjoint classes, not an order.
   Their relative positions are always inherited from the ambient order. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {L K U Z M N : List α}
variable {x y z a b c d : α} {s : Bool}

theorem Tag.rev (h : P.Tag s x) : P.rev.Tag s x := ⟨h.2,h.1⟩

theorem Tag.noOpp (ok : P.NoSix) (q : P.Tag s x) : ¬P.Ends (!s) x := by
  intro e
  have ne := Begins.compatible ok e q.2
  cases s <;> contradiction

theorem Tag.extend (ok : P.NoSix) (q : P.Tag s x) (t : P.Four (!s) x a b c) :
    P.Ends (!s) c := by
  obtain ⟨u,v,w,r,e⟩ := q.1.forward
  have neg : ¬P.turn s r x a := fun h => ok ⟨e,t.ab,h⟩
  have other : P.turn (!s) r x a := by
    cases s <;> simp [turn] at neg ⊢ <;> exact neg
  have g : P.Five (!s) r x a b c := ⟨⟨e.de,t.ab,t.bc,other,t.abc⟩,t.cd,t.bcd⟩
  exact g.endsAt

/-- Local tag prohibitions in one direction. Conditions apply inside K,
    even if the five-chains that made a tag have disappeared from K. -/
structure TagRules (P : Packet α) (K U M : List α) (s : Bool) : Prop where
  noFive : ∀ x ∈ M, ¬P.EndsIn (fun v => v ∈ K) (!s) x
  noFour : ∀ {a b c d}, a ∈ M → b ∈ K → c ∈ K → (d ∈ U ∨ d ∈ M) →
    P.Four (!s) a b c d → False

theorem tagRules (ok : P.NoSix) (side : ∀ x ∈ U, P.NotEnd x)
    (tags : ∀ x ∈ M, P.Tag s x) : P.TagRules K U M s := by
  constructor
  · intro x h t
    exact Tag.noOpp ok (tags x h) t.ambient
  · intro a b c d ha _ _ hd f
    have e := Tag.extend ok (tags a ha) f
    rcases hd with hd|hd
    · exact side _ hd ⟨!s,e⟩
    · exact Tag.noOpp ok (tags _ hd) e

/-- Three original boundary names are retained on the designated side.
    The boundary is computed in the selected suborder. -/
def Anchors (L K U : List α) : Prop :=
  ∀ i ∈ (names L (fun x => x ∈ K)).take 3, i ∈ U

theorem pins (keep : ∀ i ∈ L.take 3, i ∈ U) (sub : U ⊆ K) :
    Anchors L K U := by
  unfold Anchors
  rw [prefix_mem _ (fun i h => sub (keep i h))]
  exact keep

def chosen (U Z M N : List α) := U ++ (Z ++ (M ++ N))

structure TypeRules (P : Packet α) (L U Z M N : List α) (s : Bool) : Prop where
  unique : (chosen U Z M N).Nodup
  inside : chosen U Z M N ⊆ L
  first : Anchors L (chosen U Z M N) U
  last : Anchors L.reverse (chosen U Z M N) Z
  left : ∀ x ∈ U, ∀ t, ¬P.EndsIn (fun v => v ∈ chosen U Z M N) t x
  right : ∀ x ∈ Z, ∀ t, ¬P.rev.EndsIn (fun v => v ∈ chosen U Z M N) t x
  plus : P.TagRules (chosen U Z M N) U M s
  plusRev : P.rev.TagRules (chosen U Z M N) Z M s
  minus : P.TagRules (chosen U Z M N) U N (!s)
  minusRev : P.rev.TagRules (chosen U Z M N) Z N (!s)

theorem distinct (ok : P.NoSix)
    (hu : ∀ x ∈ U, P.LeftPart x) (hz : ∀ x ∈ Z, P.Back x)
    (hm : ∀ x ∈ M, P.Tag s x) (hn : ∀ x ∈ N, P.Tag (!s) x)
    (u : U.Nodup) (z : Z.Nodup) (m : M.Nodup) (n : N.Nodup) :
    (chosen U Z M N).Nodup := by
  unfold chosen
  rw [List.nodup_append,List.nodup_append,List.nodup_append]
  refine ⟨u,⟨z,⟨m,n,?_⟩,?_⟩,?_⟩
  · rintro a ma _ nb rfl
    exact Tag.distinct ok (hm a ma) (hn a nb)
  · rintro a za _ hb rfl
    rcases List.mem_append.mp hb with mb|nb
    · exact hz a za (.inr (hm a mb).mid)
    · exact hz a za (.inr (hn a nb).mid)
  · rintro a ua _ hb rfl
    rcases List.mem_append.mp hb with zb|hb
    · exact hz a zb (.inl (hu a ua))
    rcases List.mem_append.mp hb with mb|nb
    · exact (hu a ua).notMid (hm a mb).mid
    · exact (hu a ua).notMid (hn a nb).mid

inductive Cell : Nat → Nat → Nat → Nat → Prop where
  | pair : Cell 16 16 0 0
  | three : Cell 18 15 3 0
  | six : Cell 15 15 6 0
  | both : Cell 16 15 5 5
  | mixed : Cell 17 15 5 4

def ShortExclusions (P : Packet α) (L : List α) : Prop :=
  ∀ {U Z M N : List α} {s}, Cell U.length Z.length M.length N.length →
    P.TypeRules L U Z M N s → False

theorem selectCell (ok : P.NoSix) (l : P.Listing L) (m : ∃ v, P.Mid v)
    (ban : P.ShortExclusions L) {i j k r : Nat} (t : Cell i j k r)
    (a : i ≤ num L P.LeftPart) (b : j ≤ num L P.Back)
    (c : k ≤ num L (P.Tag s)) (d : r ≤ num L (P.Tag (!s))) : False := by
  have enough : 3 ≤ i ∧ 3 ≤ j := by cases t <;> decide
  let U := pick L P.LeftPart i
  let Z := pick L.reverse P.Back j
  let M := pick L (P.Tag s) k
  let N := pick L (P.Tag (!s)) r
  have bz : j ≤ num L.reverse P.Back := by simpa using b
  have typ : Cell U.length Z.length M.length N.length := by
    rw [pick_size a,pick_size bz,pick_size c,pick_size d]
    exact t
  have hu : ∀ x ∈ U, P.NotEnd x := fun _ h => (picked h).1
  have hz : ∀ x ∈ Z, P.rev.NotEnd x := fun _ h => (picked h).noStart
  have hm : ∀ x ∈ M, P.Tag s x := fun _ h => picked h
  have hn : ∀ x ∈ N, P.Tag (!s) x := fun _ h => picked h
  apply ban (s:=s) typ
  refine ⟨?_,?_,?_,?_,?_,?_,tagRules ok hu hm,tagRules ok.rev hz (fun x h => (hm x h).rev),
      tagRules ok hu hn,tagRules ok.rev hz (fun x h => (hn x h).rev)⟩
  · exact distinct ok (fun _ h => picked h) (fun _ h => picked h) hm hn
      (l.ordinary _) (l.rev.ordinary _) (l.ordinary _) (l.ordinary _)
  · intro x _; exact l.full x
  · apply pins (pick_anchors enough.1 (l.first m))
    intro _ h; exact List.mem_append.mpr (.inl h)
  · apply pins (pick_anchors enough.2 l.last)
    intro _ h; exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))
  · intro x h t w
    exact hu x h ⟨t,w.ambient⟩
  · intro x h t w
    exact hz x h ⟨t,w.ambient⟩

end Heptagon.Packet
end

/- Conditional implication for the proposed 40 bound. The displays and
   the five type exclusions are input propositions, not hidden axioms. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {L : List α}

theorem cellArithmetic (p z a c : Nat) (count : p+a+c+z=41)
    (sides : z ≤ p) (upper : p ≤ 20) (lower : 15 ≤ z) (more : c ≤ a) :
    ∃ i j k r, Cell i j k r ∧ i ≤ p ∧ j ≤ z ∧ k ≤ a ∧ r ≤ c := by
  by_cases z16 : 16 ≤ z
  · exact ⟨_,_,_,_,.pair,by omega⟩
  by_cases a6 : 6 ≤ a
  · exact ⟨_,_,_,_,.six,by omega⟩
  by_cases p18 : 18 ≤ p
  · exact ⟨_,_,_,_,.three,by omega⟩
  by_cases p16 : p=16
  · exact ⟨_,_,_,_,.both,by omega⟩
  exact ⟨_,_,_,_,.mixed,by omega⟩

/-- The dependencies for each orientation. Both signs are accepted at
    the terminal and as the more numerous of the two middle colours. -/
structure Inputs (P : Packet α) (L : List α) : Prop where
  smallDiagrams : num L P.NotEnd ≤ 20
  side : P.Uniform L
  types : P.ShortExclusions L

theorem oriented (ok : P.NoSix) (l : P.Listing L)
    (size : L.length=41) (m : ∃ v, P.Mid v) (facts : P.Inputs L)
    (heavy : num L P.rev.LeftPart ≤ num L P.LeftPart) : False := by
  have order := orient L P m heavy
  have lower := facts.side.short l ok size m order
  have upper : num L P.LeftPart ≤ 20 :=
    Nat.le_trans (mono L (by intro x h; exact h.1)) facts.smallDiagrams
  obtain ⟨s,more⟩ : ∃ s : Bool, num L (P.Tag (!s)) ≤ num L (P.Tag s) := by
    rcases Nat.le_total (num L (P.Tag false)) (num L (P.Tag true)) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have sum : num L P.Mid = num L (P.Tag s) + num L (P.Tag (!s)) :=
    Forty.split L (fun _ h => Tag.distinct ok h) (by
      intro x
      exact ⟨fun h => Mid.tags ok h s,fun p => p.elim Tag.mid Tag.mid⟩)
  have q := listing_size L P
  rw [sum] at q
  obtain ⟨_,_,_,_,cell,c1,c2,c3,c4⟩ := cellArithmetic _ _ _ _ (by omega)
    order upper lower more
  exact selectCell ok l m facts.types cell c1 c2 c3 c4

/-- There is no listing of size 41 under the two one-sided exclusions
    and the five two-sided exclusions, with B2 and B5. -/
theorem reduce41 (l : P.Listing L) (size : L.length=41) (ok : P.NoSix)
    (f : P.Inputs L) (g : P.rev.Inputs L.reverse) : False := by
  have m := exists_mid (P:=P) size f.smallDiagrams
    (by simpa using g.smallDiagrams)
  rcases Nat.le_total (num L P.rev.LeftPart) (num L P.LeftPart) with h|h
  · exact oriented ok l size m f h
  · obtain ⟨v,mv⟩ := m
    exact oriented ok.rev l.rev (by simpa using size) ⟨v,mv.rev⟩ g (by simpa using h)

end Heptagon.Packet
end

#print axioms Heptagon.Packet.reduce41

/- Supplement to Forty.lean, Lean 4.37.1. Append after the last line.
   This proves the actual diagram bound, the six mask rules in either
   orientation, and their persistence on prefixes ordered by area.
   An occurrence refers to a small point of the specified subset.
   Statements in Uniform and ShortExclusions are still hypotheses. -/

/- Short signed ranks in a restriction. They stop at three edges.
   Strict extension only uses smallness at the new target. -/
set_option autoImplicit false
noncomputable section
open Classical

namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s : Bool}
variable {x y z i j k : α} {a b : Nat}

def TripleIn (P : Packet α) (Y : α → Prop) (s : Bool) (x y : α) : Prop :=
  ∃ z, Y z ∧ P.lt z x ∧ P.turn s z x y
def FourIn (P : Packet α) (Y : α → Prop) (s : Bool) (x y : α) : Prop :=
  ∃ i j, Y i ∧ Y j ∧ P.Four s i j x y

def rank3 (P : Packet α) (Y : α → Prop) (s : Bool) (x y : α) : Nat :=
  if P.FourIn Y s x y then 3 else if P.TripleIn Y s x y then 2 else 1

theorem rank_range : 1 ≤ P.rank3 Y s x y ∧ P.rank3 Y s x y ≤ 3 := by
  unfold rank3
  split
  · decide
  split <;> decide

theorem rank_two : 2 ≤ P.rank3 Y s x y ↔ P.TripleIn Y s x y := by
  unfold rank3
  split
  next h =>
    obtain ⟨a,b,_,yb,f⟩ := h
    exact iff_of_true (by decide) ⟨b,yb,f.bc,f.bcd⟩
  split <;> simp_all

theorem rank_three : 3 ≤ P.rank3 Y s x y ↔ P.FourIn Y s x y := by
  unfold rank3
  split
  · simp_all
  split <;> simp_all

theorem rank_grow (yi : Y i) (yx : Y x) (sm : P.SmallIn Y y)
    (lt : P.lt i x) (xy : P.lt x y) (t : P.turn s i x y) :
    P.rank3 Y s i x < P.rank3 Y s x y := by
  have l : 2 ≤ P.rank3 Y s x y := rank_two.mpr ⟨i,yi,lt,t⟩
  by_cases h : 2 ≤ P.rank3 Y s i x
  · obtain ⟨v,yv,vlt,vturn⟩ := rank_two.mp h
    have r : 3 ≤ P.rank3 Y s x y :=
      rank_three.mpr ⟨v,i,yv,yi,⟨vlt,lt,xy,vturn,t⟩⟩
    have b : ¬3 ≤ P.rank3 Y s i x := by
      intro g
      obtain ⟨a,b,ya,yb,f⟩ := rank_three.mp g
      exact sm.2 ⟨s,a,b,i,x,⟨f,xy,t⟩,ya,yb,yi,yx,sm.1⟩
    omega
  · omega

def Box (P : Packet α) (Y : α → Prop) (s : Bool) (x : α) (a b : Nat) : Prop :=
  ∃ i, Y i ∧ P.lt i x ∧ a ≤ P.rank3 Y s i x ∧ b ≤ P.rank3 Y (!s) i x

theorem Box.swap (t : P.Box Y s x a b) : P.Box Y (!s) x b a := by
  obtain ⟨i,yi,ix,h,k⟩ := t
  exact ⟨i,yi,ix,k,by simpa using h⟩

theorem Box.down {c d : Nat} (t : P.Box Y s x a b) (ac : c ≤ a) (bd : d ≤ b) :
    P.Box Y s x c d := by
  obtain ⟨i,yi,ix,h,k⟩ := t
  exact ⟨i,yi,ix,Nat.le_trans ac h,Nat.le_trans bd k⟩

theorem box_new (yx : Y x) (sm : P.SmallIn Y y) (xy : P.lt x y) :
    ¬P.Box Y s x (P.rank3 Y s x y) (P.rank3 Y (!s) x y) := by
  rintro ⟨i,yi,ix,u,v⟩
  by_cases h : P.turn s i x y
  · exact Nat.not_le_of_gt (rank_grow yi yx sm ix xy h) u
  · have e : P.turn (!s) i x y := by cases s <;> simp [turn] at h ⊢ <;> exact h
    exact Nat.not_le_of_gt (rank_grow yi yx sm ix xy e) v

def bar (P : Packet α) (Y : α → Prop) (s : Bool) (x : α) (b : Nat) : Nat :=
  if P.Box Y s x 3 b then 3 else if P.Box Y s x 2 b then 2
  else if P.Box Y s x 1 b then 1 else 0

theorem bar_le : P.bar Y s x b ≤ 3 := by
  unfold bar
  split
  · decide
  split
  · decide
  split <;> decide

theorem bar_iff (pos : 1 ≤ a) (small : a ≤ 3) :
    a ≤ P.bar Y s x b ↔ P.Box Y s x a b := by
  unfold bar
  split
  next h => exact iff_of_true small (h.down small (Nat.le_refl _))
  next n3 =>
    split
    next h =>
      refine ⟨fun m => h.down m (Nat.le_refl _),?_⟩
      intro m
      apply Classical.byContradiction
      intro step
      exact n3 (m.down (by omega) (Nat.le_refl _))
    next n2 =>
      split
      next h =>
        refine ⟨fun m => h.down m (Nat.le_refl _),?_⟩
        intro m
        apply Classical.byContradiction
        intro step
        exact n2 (m.down (by omega) (Nat.le_refl _))
      next n1 =>
        exact iff_of_false (by omega) (fun h => n1 (h.down pos (Nat.le_refl _)))

theorem bar_mono (le : a ≤ b) : P.bar Y s x b ≤ P.bar Y s x a := by
  by_cases l : 1 ≤ P.bar Y s x b
  · have t : P.Box Y s x (P.bar Y s x b) b :=
      (bar_iff l bar_le).mp (Nat.le_refl _)
    exact (bar_iff l bar_le).mpr (t.down (Nat.le_refl _) le)
  · omega

def shape (P : Packet α) (Y : α → Prop) (s : Bool) (x : α) :=
  (P.bar Y s x 1, P.bar Y s x 2, P.bar Y s x 3)

theorem incomparable (yx : Y x) (sm : P.SmallIn Y y) (xy : P.lt x y) (s : Bool) :
    ¬(P.bar Y s y 1 ≤ P.bar Y s x 1 ∧ P.bar Y s y 2 ≤ P.bar Y s x 2 ∧
      P.bar Y s y 3 ≤ P.bar Y s x 3) := by
  rintro ⟨a,b,c⟩
  have h : ∀ j, 1 ≤ j → j ≤ 3 → P.bar Y s y j ≤ P.bar Y s x j := by
    intro j l r
    have eq : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases eq with rfl|rfl|rfl <;> assumption
  have p := rank_range (P:=P) (Y:=Y) (s:=s) (x:=x) (y:=y)
  have n := rank_range (P:=P) (Y:=Y) (s:=!s) (x:=x) (y:=y)
  exact box_new (s:=s) yx sm xy ((bar_iff p.1 p.2).mp (Nat.le_trans
    ((bar_iff p.1 p.2).mpr ⟨x,yx,xy,Nat.le_refl _,Nat.le_refl _⟩) (h _ n.1 n.2)))

theorem shape_ne (yx : Y x) (sm : P.SmallIn Y y) (xy : P.lt x y) (s : Bool) :
    P.shape Y s x ≠ P.shape Y s y := by
  intro e
  simp only [shape,Prod.mk.injEq] at e
  exact incomparable yx sm xy s ⟨Nat.le_of_eq e.1.symm,Nat.le_of_eq e.2.1.symm,
    Nat.le_of_eq e.2.2.symm⟩

end Heptagon.Packet
end

/- Twenty small diagrams give the bound in (B2), for any restriction. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s : Bool} {L : List α} {x : α}

def twenty : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a =>
  (List.range (a+1)).flatMap fun b =>
  (List.range (b+1)).map fun c => (a,b,c)

theorem shape_mem : P.shape Y s x ∈ twenty := by
  apply List.mem_flatMap.mpr
  refine ⟨P.bar Y s x 1,List.mem_range.mpr (Nat.lt_succ_of_le bar_le),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨P.bar Y s x 2,List.mem_range.mpr (Nat.lt_succ_of_le (bar_mono (by decide : 1 ≤ 2))),?_⟩
  apply List.mem_map.mpr
  exact ⟨P.bar Y s x 3,List.mem_range.mpr (Nat.lt_succ_of_le (bar_mono (by decide : 2 ≤ 3))),rfl⟩

theorem Listing.b2 (l : P.Listing L) (Y : α → Prop) : num L (P.SmallIn Y) ≤ 20 := by
  let K := names L (P.SmallIn Y)
  have ord : K.Pairwise P.lt := l.sorted.sublist List.filter_sublist
  have nodup : (K.map (P.shape Y true)).Nodup := by
    apply List.pairwise_map.mpr
    exact ord.imp_of_mem (fun hx hy lt =>
      shape_ne (member.mp hx).2.1 (member.mp hy).2 lt true)
  have le := nodup.length_le_of_subset (l₂:=twenty) (by
    intro a ha
    obtain ⟨_,_,e⟩ := List.mem_map.mp ha
    rw [←e]
    exact shape_mem)
  rw [List.length_map] at le
  exact le

theorem Listing.few (l : P.Listing L) : num L P.NotEnd ≤ 20 := by
  apply Nat.le_trans _ (l.b2 (fun _ => True))
  apply mono
  intro x ne
  refine ⟨trivial,?_⟩
  rintro ⟨s,e⟩
  exact ne ⟨s,e.ambient⟩

theorem balance40 (l : P.Listing L) (size : L.length=41) (ok : P.NoSix)
    (single : P.Uniform L) (singleRev : P.rev.Uniform L.reverse)
    (cells : P.ShortExclusions L) (cellsRev : P.rev.ShortExclusions L.reverse) : False :=
  reduce41 l size ok ⟨l.few,single,cells⟩ ⟨l.rev.few,singleRev,cellsRev⟩

end Heptagon.Packet
end

#print axioms Heptagon.Packet.balance40

/- Widths, mixed edges, and the first occurrence of a forbidden shape. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

abbrev ht (P : Packet α) (Y : α → Prop) (s : Bool) (x : α) := P.bar Y s x 1

theorem ht_pos : 1 ≤ P.ht Y s y ↔ ∃ x, Y x ∧ P.lt x y := by
  rw [ht, bar_iff (by decide) (by decide)]
  constructor
  · rintro ⟨x,xh,lt,_⟩
    exact ⟨x,xh,lt⟩
  · rintro ⟨x,xh,lt⟩
    exact ⟨x,xh,lt,rank_range.1,rank_range.1⟩

theorem ht2 : 2 ≤ P.ht Y s y ↔ ∃ x, Y x ∧ P.lt x y ∧ P.TripleIn Y s x y := by
  rw [ht, bar_iff (by decide) (by decide)]
  constructor
  · rintro ⟨x,xh,lt,w,_⟩
    exact ⟨x,xh,lt,rank_two.mp w⟩
  · rintro ⟨x,xh,lt,w⟩
    exact ⟨x,xh,lt,rank_two.mpr w,rank_range.1⟩

theorem ht3 : 3 ≤ P.ht Y s y ↔ ∃ x, Y x ∧ P.lt x y ∧ P.FourIn Y s x y := by
  rw [ht, bar_iff (by decide) (by decide)]
  constructor
  · rintro ⟨x,xh,lt,w,_⟩
    exact ⟨x,xh,lt,rank_three.mp w⟩
  · rintro ⟨x,xh,lt,w⟩
    exact ⟨x,xh,lt,rank_three.mpr w,rank_range.1⟩

theorem EndsIn.past (h : P.EndsIn Y s y) : ∃ x, Y x ∧ P.lt x y ∧ 3 ≤ P.ht Y s x := by
  obtain ⟨a,b,c,d,f,ya,yb,yc,yd,_⟩ := h
  exact ⟨d,yd,f.de,ht3.mpr ⟨c,yc,f.cd,a,b,ya,yb,f.toFour⟩⟩

theorem EndsIn.tall (h : P.EndsIn Y s y) : 3 ≤ P.ht Y s y := by
  obtain ⟨a,b,c,d,f,_,yb,yc,yd,_⟩ := h
  exact ht3.mpr ⟨d,yd,f.de,b,c,yb,yc,f.tail⟩

theorem sign_cases (s t : Bool) : t=s ∨ t=(!s) := by
  cases s <;> cases t <;> decide

theorem both_short (yx : Y x) (p : P.ht Y s x ≤ 2) (q : P.ht Y (!s) x ≤ 2) :
    P.SmallIn Y x := by
  refine ⟨yx,?_⟩
  rintro ⟨t,h⟩
  rcases sign_cases s t with e|e <;> subst t <;> have := h.tall <;> omega

theorem sign_alt (s : Bool) (P : Packet α) (x y z : α) :
    P.turn s x y z ∨ P.turn (!s) x y z := by
  cases s <;> simp [turn] <;> first | exact Classical.em _ | exact (Classical.em _).symm

theorem turn_conflict (h : P.turn s i x y) (k : P.turn (!s) i x y) : False := by
  cases s <;> simp [turn] at * <;> contradiction

theorem prev_height (h : 3 ≤ P.ht Y s y) : ∃ x, Y x ∧ P.lt x y ∧ 2 ≤ P.ht Y s x := by
  obtain ⟨x,yx,lt,a,b,ya,yb,f⟩ := ht3.mp h
  exact ⟨x,yx,lt,ht2.mpr ⟨b,yb,f.bc,a,ya,f.ab,f.abc⟩⟩

def Mixed (P : Packet α) (Y : α → Prop) (x : α) := P.Box Y true x 2 2

theorem mixed_col (s : Bool) : P.Mixed Y x ↔ P.Box Y s x 2 2 := by
  cases s with
  | true => exact Iff.rfl
  | false => exact ⟨fun h => Box.swap h,fun h => Box.swap h⟩

theorem Mixed.edge (h : P.Mixed Y x) (s : Bool) :
    ∃ i, Y i ∧ P.lt i x ∧ P.TripleIn Y s i x ∧ P.TripleIn Y (!s) i x := by
  obtain ⟨i,yi,ix,a,b⟩ := (mixed_col s).mp h
  exact ⟨i,yi,ix,rank_two.mp a,rank_two.mp b⟩

theorem Mixed.high (h : P.Mixed Y x) (s : Bool) : 2 ≤ P.ht Y s x := by
  obtain ⟨i,yi,ix,a,_⟩ := h.edge s
  exact ht2.mpr ⟨i,yi,ix,a⟩

theorem no_mix (h : P.ht Y s x ≤ 1) : ¬P.Mixed Y x :=
  fun m => Nat.not_lt_of_ge h (m.high s)

theorem Listing.minimal (l : P.Listing L) {R : α → Prop} (ex : ∃ x, R x) :
    ∃ x, R x ∧ ∀ i, P.lt i x → ¬R i := by
  obtain ⟨v,e⟩ := ex
  have nn : 0 < (names L R).length := List.length_pos_iff_exists_mem.mpr
    ⟨v,member.mpr ⟨l.full v,e⟩⟩
  obtain ⟨w,tail,E⟩ := List.exists_cons_of_length_pos nn
  have hw : w ∈ names L R := E.symm ▸ List.mem_cons_self
  refine ⟨w,(member.mp hw).2,?_⟩
  have sorted : List.Pairwise P.lt (names L R) := l.sorted.sublist List.filter_sublist
  rw [E] at sorted
  intro i iw t
  have mi : i ∈ names L R := member.mpr ⟨l.full i,t⟩
  rw [E,List.mem_cons] at mi
  rcases mi with rfl|mi
  · exact P.asymm iw iw
  · exact P.asymm iw ((List.pairwise_cons.mp sorted).1 i mi)


structure Hook (P : Packet α) (Y : α → Prop) (s : Bool) (v : α) (a b : Nat) : Prop where
  small : P.SmallIn Y v
  width : P.ht Y s v = a
  height : P.ht Y (!s) v = b
  thin : ¬P.Mixed Y v

def Present (P : Packet α) (Y : α → Prop) (s : Bool) (a b : Nat) :=
  ∃ v, P.Hook Y s v a b

theorem Hook.flip (h : P.Hook Y s v a b) : P.Hook Y (!s) v b a :=
  ⟨h.small,h.height,by simpa using h.width,h.thin⟩

theorem Present.flip (h : P.Present Y s a b) : P.Present Y (!s) b a :=
  let ⟨v,hv⟩ := h
  ⟨v,hv.flip⟩

theorem absent_flip (h : ¬P.Present Y s a b) : ¬P.Present Y (!s) b a :=
  fun r => h (by simpa using r.flip)

theorem bar_one (p : 1 ≤ b) (q : b ≤ 3) :
    1 ≤ P.bar Y s x b ↔ b ≤ P.ht Y (!s) x := by
  rw [ht,bar_iff (by decide) (by decide),bar_iff p q]
  exact ⟨Box.swap,fun h => by simpa using h.swap⟩

theorem bar_thin (m : ¬P.Mixed Y x) (p : 2 ≤ b) : P.bar Y s x b ≤ 1 := by
  apply Classical.byContradiction
  intro h
  have v : 2 ≤ P.bar Y s x b := by omega
  exact m ((mixed_col s).mpr (((bar_iff (by decide) (by decide)).mp v).down (Nat.le_refl _) p))

theorem Hook.shape_eq (h : P.Hook Y s v a b) :
    P.shape Y s v = (a,if 2 ≤ b then 1 else 0,if 3 ≤ b then 1 else 0) := by
  have row (j : Nat) (p : 2 ≤ j) (q : j ≤ 3) :
      P.bar Y s v j = if j ≤ b then 1 else 0 := by
    have u := bar_thin (s:=s) h.thin p
    have w := bar_one (P:=P) (Y:=Y) (s:=s) (x:=v) (by omega : 1 ≤ j) q
    rw [h.height] at w
    split <;> omega
  exact Prod.ext h.width (Prod.ext (row _ (by decide) (by decide)) (row _ (by decide) (by decide)))

theorem Hook.excludes (h : P.Hook Y s v a b) (yx : Y x) (xv : P.lt x v)
    (pw : a ≤ P.ht Y s x) (ph : b ≤ P.ht Y (!s) x) : False := by
  have l (j : Nat) (p : 2 ≤ j) (q : j ≤ 3) : P.bar Y s v j ≤ P.bar Y s x j := by
    have r := bar_thin (s:=s) h.thin p
    by_cases t : 1 ≤ P.bar Y s v j
    · have z : 1 ≤ j := by omega
      exact Nat.le_trans r ((bar_one z q).mpr
        (Nat.le_trans ((bar_one z q).mp t) (by rw [h.height]; exact ph : P.ht Y (!s) v ≤ P.ht Y (!s) x)))
    · omega
  exact incomparable yx h.small xv s ⟨by rw [←h.width] at pw; exact pw,l 2 (by decide) (by decide),
    l 3 (by decide) (by decide)⟩

theorem Hook.bound (h : P.Hook Y s v 3 2) (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) (yx : Y x) (xv : P.lt x v) : P.ht Y s x ≤ 2 := by
  apply Classical.byContradiction
  intro big
  obtain ⟨w,⟨yw,wv,ge⟩,m⟩ := l.minimal
    (R:=fun i => Y i ∧ P.lt i v ∧ 3 ≤ P.ht Y s i) ⟨x,yx,xv,by omega⟩
  have z : P.ht Y (!s) w ≤ 1 := by
    apply Classical.byContradiction
    intro t
    exact h.excludes yw wv ge (by omega)
  have pos : 1 ≤ P.ht Y (!s) w := ht_pos.mpr (ht_pos.mp (by omega : 1 ≤ P.ht Y s w))
  have sm : P.SmallIn Y w := by
    refine ⟨yw,?_⟩
    rintro ⟨t,e⟩
    rcases sign_cases s t with eq|eq <;> subst t
    · obtain ⟨i,yi,iw,hi⟩ := e.past
      exact m i iw ⟨yi,P.trans iw wv,hi⟩
    · have := e.tall
      omega
  exact miss ⟨w,sm,Nat.le_antisymm bar_le ge,Nat.le_antisymm z pos,no_mix z⟩

end Heptagon.Packet
end

/- A hook splits its earlier names with predecessors into two classes. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

theorem turn_not (h : ¬P.turn (!s) i x y) : P.turn s i x y :=
  (sign_alt s P i x y).resolve_right h

theorem row_turn (s : Bool) (h : P.lt i x) (k : P.lt x y) (w : P.lt y z) :
    Row (P.turn s i x y) (P.turn s i x z) (P.turn s i y z) (P.turn s x y z) := by
  have r := P.packet h k w
  cases s with
  | true => exact r
  | false =>
    simp only [turn]
    exact ⟨r.nac,r.nad,r.nbd,
      fun a b n => n (r.ac (Classical.byContradiction a) (Classical.byContradiction b)),
      fun a b => by
        have h := r.ad (Classical.byContradiction a) (Classical.byContradiction b)
        exact ⟨fun n => n h.1,fun n => n h.2⟩,
      fun a b n => n (r.bd (Classical.byContradiction a) (Classical.byContradiction b))⟩

structure Column (P : Packet α) (Y : α → Prop) (s : Bool) (x v : α) : Prop where
  mem : Y x
  lt : P.lt x v
  prev : ∃ i, Y i ∧ P.lt i x
  turns : ∀ i, Y i → P.lt i x → P.turn s i x v

theorem Column.two (h : P.Column Y s x v) : 2 ≤ P.ht Y s v := by
  obtain ⟨i,yi,ix⟩ := h.prev
  exact ht2.mpr ⟨x,h.mem,h.lt,i,yi,ix,h.turns i yi ix⟩

theorem Column.three (h : P.Column Y s x v) (big : 2 ≤ P.ht Y s x) : 3 ≤ P.ht Y s v := by
  obtain ⟨j,yj,jx,i,yi,ij,t⟩ := ht2.mp big
  exact ht3.mpr ⟨x,h.mem,h.lt,i,j,yi,yj,ij,jx,h.lt,t,h.turns j yj jx⟩

theorem Column.grow (h : P.Column Y s x v) (small : P.SmallIn Y v) :
    P.ht Y s x < P.ht Y s v := by
  have pos : 1 ≤ P.ht Y s x := ht_pos.mpr h.prev
  obtain ⟨i,yi,ix,top,_⟩ := (bar_iff pos bar_le).mp (Nat.le_refl _)
  have lower := rank_grow yi h.mem small ix h.lt (h.turns i yi ix)
  have upper : P.rank3 Y s x v ≤ P.ht Y s v :=
    (bar_iff rank_range.1 rank_range.2).mpr ⟨x,h.mem,h.lt,Nat.le_refl _,rank_range.1⟩
  omega

theorem Column.not_both (h : P.Column Y s x v) (k : P.Column Y (!s) x v) : False := by
  obtain ⟨i,yi,ix⟩ := h.prev
  exact turn_conflict (h.turns i yi ix) (k.turns i yi ix)

theorem Column.cross (h : P.Column Y s x v) (k : P.Column Y (!s) y v) (xy : P.lt x y) :
    P.Column Y s x y := by
  refine ⟨h.mem,xy,h.prev,?_⟩
  intro i yi ix
  have r := row_turn s ix xy k.lt
  exact Classical.byContradiction (fun z => r.nac z
    (fun n => turn_conflict n (k.turns i yi (P.trans ix xy))) (h.turns i yi ix))

theorem Column.cross' (h : P.Column Y (!s) x v) (k : P.Column Y s y v) (xy : P.lt x y) :
    P.Column Y (!s) x y := h.cross (by simpa using k) xy

theorem Hook.columnOf (h : P.Hook Y s v a b) (yx : Y x) (xv : P.lt x v)
    (any : P.TripleIn Y t x v) : P.Column Y t x v := by
  obtain ⟨i,yi,ix,r⟩ := any
  refine ⟨yx,xv,⟨i,yi,ix⟩,?_⟩
  intro j yj jx
  exact turn_not fun u => h.thin ((mixed_col t).mpr
    ⟨x,yx,xv,rank_two.mpr ⟨i,yi,ix,r⟩,rank_two.mpr ⟨j,yj,jx,u⟩⟩)

theorem Hook.classes (h : P.Hook Y s v a b) (yx : Y x) (xv : P.lt x v)
    (prev : ∃ i, Y i ∧ P.lt i x) : P.Column Y s x v ∨ P.Column Y (!s) x v := by
  obtain ⟨i,yi,ix⟩ := prev
  rcases sign_alt s P i x v with r|r
  · exact Or.inl (h.columnOf yx xv ⟨i,yi,ix,r⟩)
  · exact Or.inr (h.columnOf yx xv ⟨i,yi,ix,r⟩)

theorem Hook.two (h : P.Hook Y s v a b) (size : 2 ≤ a) : ∃ i, P.Column Y s i v := by
  rw [←h.width] at size
  obtain ⟨i,yi,iv,tr⟩ := ht2.mp size
  exact ⟨i,h.columnOf yi iv tr⟩

theorem Hook.three (h : P.Hook Y s v 3 b) :
    ∃ i, P.Column Y s i v ∧ P.ht Y s i = 2 := by
  obtain ⟨j,yj,jv,i,k,yi,yk,f⟩ := ht3.mp (Nat.le_of_eq h.width.symm)
  have c := h.columnOf (t:=s) yj jv ⟨k,yk,f.bc,f.bcd⟩
  have up := c.grow h.small
  have low : 2 ≤ P.ht Y s j := ht2.mpr ⟨k,yk,f.bc,i,yi,f.ab,f.abc⟩
  rw [h.width] at up
  exact ⟨j,c,by omega⟩


structure Both (P : Packet α) (Y : α → Prop) (s : Bool) (i x : α) : Prop where
  mem : Y i
  lt : P.lt i x
  fst : P.TripleIn Y s i x
  snd : P.TripleIn Y (!s) i x

def HasTurn (P : Packet α) (Y : α → Prop) (s : Bool) (i : α) :=
  2 ≤ P.ht Y s i ∨ 2 ≤ P.ht Y (!s) i

theorem Both.flip (h : P.Both Y s i x) : P.Both Y (!s) i x :=
  ⟨h.mem,h.lt,h.snd,by simpa using h.fst⟩

theorem Both.ordered (h : P.Both Y s i x) : ∃ j k, Y j ∧ Y k ∧ P.lt j k ∧ P.lt k i := by
  obtain ⟨j,yj,ji,t⟩ := h.fst
  obtain ⟨k,yk,ki,u⟩ := h.snd
  rcases P.tri j k with jk|rfl|kj
  · exact ⟨j,k,yj,yk,jk,ki⟩
  · exact False.elim (turn_conflict t u)
  · exact ⟨k,j,yk,yj,kj,ji⟩

theorem Both.has (h : P.Both Y s i x) : P.HasTurn Y s i := by
  obtain ⟨j,k,yj,yk,jk,ki⟩ := h.ordered
  rcases sign_alt s P j k i with w|w
  · exact Or.inl (ht2.mpr ⟨k,yk,ki,j,yj,jk,w⟩)
  · exact Or.inr (ht2.mpr ⟨k,yk,ki,j,yj,jk,w⟩)

theorem Both.before (h : P.Both Y s i x) (c : P.Column Y s x v)
    (thin : ¬P.Mixed Y v) : P.Column Y s i v := by
  obtain ⟨g,yg,gi,t⟩ := h.fst
  have iv := P.trans h.lt c.lt
  have z := ((row_turn s gi h.lt c.lt).ad t (c.turns i h.mem h.lt)).1
  refine ⟨h.mem,iv,⟨g,yg,gi⟩,?_⟩
  intro j yj ji
  exact turn_not fun u => thin ((mixed_col s).mpr
    ⟨i,h.mem,iv,rank_two.mpr ⟨g,yg,gi,z⟩,rank_two.mpr ⟨j,yj,ji,u⟩⟩)

theorem Mixed.both (h : P.Mixed Y x) (s : Bool) : ∃ i, P.Both Y s i x := by
  obtain ⟨i,yi,ix,l,r⟩ := h.edge s
  exact ⟨i,yi,ix,l,r⟩

theorem Hook.highClass (h : P.Hook Y s v 3 2) (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) (c : P.Column Y s x v) (size : 2 ≤ P.ht Y s x) :
    2 ≤ P.ht Y (!s) x := by
  obtain ⟨i,ci⟩ := h.flip.two (by decide)
  rcases P.tri i x with ix|eq|xi
  · exact (ci.cross' c ix).two
  · subst i
    exact False.elim (c.not_both ci)
  · have up := (c.cross ci xi).three size
    have low := h.bound l miss ci.mem ci.lt
    omega

end Heptagon.Packet
end

/- Cuts 3 and 4 apply to a target with one short arm. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

theorem Hook.colForced (h : P.Hook Y s v 3 2) (yx : Y x) (xv : P.lt x v)
    (r : 2 ≤ P.ht Y (!s) x) : P.Column Y s x v := by
  have prev := ht_pos.mp (by omega : 1 ≤ P.ht Y (!s) x)
  rcases h.classes yx xv prev with t|t
  · exact t
  · have sz := t.grow h.small
    rw [h.height] at sz
    omega

theorem Hook.larger (h : P.Hook Y s v 3 2) (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) (c : P.Column Y s x v) (has : P.HasTurn Y s x) :
    2 ≤ P.ht Y (!s) x :=
  Or.elim has (h.highClass l miss c) id

theorem Hook.hinge (h : P.Hook Y s v 3 2) (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) :
    ∃ x, Y x ∧ P.lt x v ∧ P.ht Y (!s) x = 2 ∧ 1 ≤ P.ht Y s x ∧ ¬P.Mixed Y x := by
  obtain ⟨i,ci,sz⟩ := h.three
  obtain ⟨x,⟨yx,xv,dx⟩,m⟩ := l.minimal
    (R:=fun x => Y x ∧ P.lt x v ∧ 2 ≤ P.ht Y (!s) x)
    ⟨i,ci.mem,ci.lt,h.highClass l miss ci (by omega)⟩
  have c := h.colForced yx xv dx
  refine ⟨x,yx,xv,?_,ht_pos.mpr c.prev,?_⟩
  · by_cases t : 3 ≤ P.ht Y (!s) x
    · obtain ⟨j,yj,jx,hi⟩ := prev_height t
      exact False.elim (m j jx ⟨yj,P.trans jx xv,hi⟩)
    · omega
  · intro mix
    obtain ⟨j,b⟩ := mix.both s
    exact m j b.lt ⟨b.mem,P.trans b.lt xv,h.larger l miss (b.before c h.thin) b.has⟩

theorem ruleFour (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) (use : P.Present Y s 3 2) :
    P.Present Y s 1 2 ∨ P.Present Y s 2 2 := by
  obtain ⟨v,h⟩ := use
  obtain ⟨x,yx,xv,dx,up,thin⟩ := h.hinge l miss
  have w := h.bound l miss yx xv
  have sm := both_short yx w (Nat.le_of_eq dx)
  by_cases z : P.ht Y s x = 1
  · exact Or.inl ⟨x,sm,z,dx,thin⟩
  · exact Or.inr ⟨x,sm,by omega,dx,thin⟩


theorem Hook.opposite (h : P.Hook Y s v 3 2) (k : P.Hook Y (!s) z 3 2)
    (vz : P.lt v z) (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) (other : ¬P.Present Y (!s) 3 1) :
    P.Present Y s 2 2 := by
  obtain ⟨i,ci,sz⟩ := h.three
  obtain ⟨x,⟨yx,xv,wx,dx⟩,m⟩ := l.minimal
    (R:=fun x => Y x ∧ P.lt x v ∧ 2 ≤ P.ht Y s x ∧ 2 ≤ P.ht Y (!s) x)
    ⟨i,ci.mem,ci.lt,by omega,h.highClass l miss ci (by omega)⟩
  have xz := P.trans xv vz
  have pw := h.bound l miss yx xv
  have ph := k.bound l other yx xz
  refine ⟨x,both_short yx pw ph,by omega,by omega,?_⟩
  intro mix
  obtain ⟨j,b⟩ := mix.both s
  have c := h.colForced yx xv dx
  have d := k.colForced yx xz (by simpa using wx)
  have lo := k.larger l other (b.flip.before d k.thin) b.flip.has
  exact m j b.lt ⟨b.mem,P.trans b.lt xv,by simpa using lo,
    h.larger l miss (b.before c h.thin) b.has⟩

theorem ruleThree (l : P.Listing L)
    (miss : ¬P.Present Y s 3 1) (other : ¬P.Present Y s 1 3)
    (u : P.Present Y s 3 2) (w : P.Present Y s 2 3) : P.Present Y s 2 2 := by
  obtain ⟨v,h⟩ := u
  obtain ⟨z,k⟩ := w
  rcases P.tri v z with vz|eq|zv
  · exact h.opposite k.flip vz l miss (absent_flip other)
  · subst z
    have := h.width
    have := k.width
    omega
  · exact k.flip.opposite (by simpa using h) zv l (absent_flip other)
      (by simpa using miss) |>.flip |>.elim fun i h => ⟨i,by simpa using h⟩

end Heptagon.Packet
end

/- The two longest cuts from a hook with both arms of length three. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

structure Fork (P : Packet α) (Y : α → Prop) (s : Bool) (v : α) : Prop where
  hook : P.Hook Y s v 3 3
  no110 : ¬P.Present Y s 1 2
  no300 : ¬P.Present Y s 3 1
  no111 : ¬P.Present Y s 1 3
  no310 : ¬P.Present Y s 3 2
  no211 : ¬P.Present Y s 2 3

structure FirstTurn (P : Packet α) (Y : α → Prop) (s : Bool) (x v : α) : Prop where
  col : P.Column Y s x v
  has : P.HasTurn Y s x
  early : ∀ i, P.lt i x → P.Column Y s i v → ¬P.HasTurn Y s i

structure SecondTurn (P : Packet α) (Y : α → Prop) (s : Bool) (y v : α) : Prop where
  col : P.Column Y (!s) y v
  has : 2 ≤ P.ht Y (!s) y ∨ 3 ≤ P.ht Y s y
  early : ∀ i, P.lt i y → P.Column Y (!s) i v →
      ¬(2 ≤ P.ht Y (!s) i ∨ 3 ≤ P.ht Y s i)

theorem Fork.first (f : P.Fork Y s v) (l : P.Listing L) : ∃ x, P.FirstTurn Y s x v := by
  obtain ⟨i,ci,sz⟩ := f.hook.three
  obtain ⟨x,⟨c,has⟩,e⟩ := l.minimal
    (R:=fun x => P.Column Y s x v ∧ P.HasTurn Y s x) ⟨i,ci,Or.inl (by omega)⟩
  exact ⟨x,c,has,fun j lt d z => e j lt ⟨d,z⟩⟩

theorem Fork.second (f : P.Fork Y s v) (l : P.Listing L) : ∃ y, P.SecondTurn Y s y v := by
  obtain ⟨i,ci,sz⟩ := f.hook.flip.three
  obtain ⟨y,⟨c,has⟩,e⟩ := l.minimal
    (R:=fun y => P.Column Y (!s) y v ∧ (2 ≤ P.ht Y (!s) y ∨ 3 ≤ P.ht Y s y))
    ⟨i,ci,Or.inl (by omega)⟩
  exact ⟨y,c,has,fun j lt d z => e j lt ⟨d,z⟩⟩

theorem Hook.opCol (h : P.Hook Y s v 3 3) (yx : Y x) (xv : P.lt x v)
    (r : 3 ≤ P.ht Y s x) : P.Column Y (!s) x v := by
  have prev := ht_pos.mp (by omega : 1 ≤ P.ht Y s x)
  rcases h.classes yx xv prev with t|t
  · have g := t.grow h.small
    rw [h.width] at g
    omega
  · exact t

theorem FirstTurn.small (p : P.FirstTurn Y s x v) (h : P.Hook Y s v 3 3) :
    P.SmallIn Y x := by
  refine ⟨p.col.mem,?_⟩
  rintro ⟨t,u⟩
  rcases sign_cases s t with eq|eq <;> subst t
  · have g := p.col.grow h.small
    rw [h.width] at g
    have := u.tall
    omega
  · obtain ⟨j,yj,jx,d⟩ := u.past
    have c := h.flip.opCol yj (P.trans jx p.col.lt) d
    exact p.early j jx (by simpa using c) (Or.inr (by omega))

theorem SecondTurn.small (p : P.SecondTurn Y s y v) (h : P.Hook Y s v 3 3) :
    P.SmallIn Y y := by
  refine ⟨p.col.mem,?_⟩
  rintro ⟨t,u⟩
  rcases sign_cases s t with eq|eq <;> subst t
  · obtain ⟨j,yj,jx,d⟩ := u.past
    exact p.early j jx (h.opCol yj (P.trans jx p.col.lt) d) (Or.inr d)
  · have g := p.col.grow h.small
    rw [h.height] at g
    have := u.tall
    omega

theorem FirstTurn.thin (p : P.FirstTurn Y s x v) (h : P.Hook Y s v 3 3) :
    ¬P.Mixed Y x := by
  intro mix
  obtain ⟨i,b⟩ := mix.both s
  exact p.early i b.lt (b.before p.col h.thin) b.has


theorem FirstTurn.dims (p : P.FirstTurn Y s x v) (f : P.Fork Y s v) :
    P.ht Y s x = 2 ∧ P.ht Y (!s) x ≤ 2 := by
  have g := p.col.grow f.hook.small
  rw [f.hook.width] at g
  have d := p.small f.hook
  have m := p.thin f.hook
  have l : 1 ≤ P.ht Y s x := ht_pos.mpr p.col.prev
  have u : P.ht Y (!s) x ≤ 3 := bar_le
  have has := p.has
  unfold HasTurn at has
  have w : P.ht Y s x = 2 := by
    by_cases w : P.ht Y s x = 1
    · by_cases z : P.ht Y (!s) x = 2
      · exact False.elim (f.no110 ⟨x,d,w,z,m⟩)
      · exact False.elim (f.no111 ⟨x,d,w,by omega,m⟩)
    · omega
  refine ⟨w,?_⟩
  by_cases r : P.ht Y (!s) x = 3
  · exact False.elim (f.no211 ⟨x,d,w,r,m⟩)
  · omega

theorem SecondTurn.high (p : P.SecondTurn Y s y v) (f : P.Fork Y s v) :
    P.ht Y (!s) y = 2 := by
  have d := p.small f.hook
  have g := p.col.grow f.hook.small
  rw [f.hook.height] at g
  have w : P.ht Y s y ≤ 3 := bar_le
  have h := p.has
  have l : 1 ≤ P.ht Y (!s) y := ht_pos.mpr p.col.prev
  by_cases s0 : P.ht Y (!s) y = 1
  · exact False.elim (f.no300 ⟨y,d,by omega,s0,
      no_mix (s:=(!s)) (by omega : P.ht Y (!s) y ≤ 1)⟩)
  · omega

theorem Fork.positions (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) : P.lt x y := by
  rcases P.tri x y with xy|eq|yx
  · exact xy
  · subst y
    exact False.elim (p.col.not_both q.col)
  · have w := (q.col.cross' p.col yx).three (Nat.le_of_eq (q.high f).symm)
    have z := (p.dims f).2
    omega

theorem Fork.wide (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) : P.ht Y s y = 3 :=
  Nat.le_antisymm bar_le ((p.col.cross q.col (f.positions p q)).three
    (Nat.le_of_eq (p.dims f).1.symm))

theorem Fork.mix (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) : P.Mixed Y y :=
  Classical.byContradiction fun n =>
    f.no310 ⟨y,q.small f.hook,f.wide p q,q.high f,n⟩


theorem Fork.source (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) (b : P.Both Y s i y) :
    P.Column Y (!s) i v ∧ P.ht Y (!s) i = 1 ∧ P.ht Y s i = 2 ∧ P.lt i x := by
  have c := b.flip.before q.col f.hook.thin
  have lo : 1 ≤ P.ht Y (!s) i := ht_pos.mpr c.prev
  have notBig := q.early i b.lt c
  have t := b.has
  unfold HasTurn at t
  refine ⟨c,by omega,by omega,?_⟩
  rcases P.tri i x with ix|eq|xi
  · exact ix
  · subst i
    exact False.elim (p.col.not_both c)
  · have k := (p.col.cross c xi).three (Nat.le_of_eq (p.dims f).1.symm)
    omega

theorem Fork.left (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) : P.Hook Y s x 2 2 := by
  obtain ⟨i,b⟩ := (f.mix p q).both s
  obtain ⟨c,_,_,ix⟩ := f.source p q b
  exact ⟨p.small f.hook,(p.dims f).1,
    Nat.le_antisymm (p.dims f).2 (c.cross' p.col ix).two,p.thin f.hook⟩

theorem heightOne (d : P.ht Y (!s) z ≤ 1) (yx : Y x) (yy : Y y)
    (xy : P.lt x y) (yz : P.lt y z) : P.turn s x y z :=
  turn_not fun h => Nat.not_lt_of_ge d (ht2.mpr ⟨y,yy,yz,x,yx,xy,h⟩)

theorem Fork.no32 (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) : ¬P.Box Y s y 3 2 := by
  rintro ⟨i,yi,iy,fw,neg⟩
  have b : P.Both Y s i y :=
    ⟨yi,iy,rank_two.mp (by omega : 2 ≤ P.rank3 Y s i y),rank_two.mp neg⟩
  obtain ⟨c,hi,wi,ix⟩ := f.source p q b
  obtain ⟨w,z,yw,yz,r⟩ := rank_three.mp fw
  obtain ⟨u,yu,ui,h⟩ := b.snd
  rcases P.tri u z with uz|eq|zu
  · have t := heightOne (Nat.le_of_eq hi) yu yz uz r.bc
    exact turn_conflict ((row_turn s uz r.bc iy).ad t r.bcd).2 h
  · subst u
    exact turn_conflict r.bcd h
  · have uv := P.trans ui c.lt
    have cu : P.Column Y (!s) u v := by
      rcases f.hook.classes yu uv ⟨z,yz,zu⟩ with d|d
      · exact False.elim (p.early u (P.trans ui ix) d
          (by rcases sign_alt s P w z u with t|t
              · exact Or.inl (ht2.mpr ⟨z,yz,zu,w,yw,r.ab,t⟩)
              · exact Or.inr (ht2.mpr ⟨z,yz,zu,w,yw,r.ab,t⟩)))
      · exact d
    have m := q.early u (P.trans ui iy) cu
    have a := heightOne (s:=s) (by omega : P.ht Y (!s) u ≤ 1) yw yz r.ab zu
    have d := heightOne (Nat.le_of_eq hi) yz yu zu ui
    have w3 : 3 ≤ P.ht Y s i := ht3.mpr
      ⟨u,yu,ui,w,z,yw,yz,r.ab,zu,ui,a,d⟩
    omega


def Occurs (P : Packet α) (Y : α → Prop) (s : Bool) (d : Nat × Nat × Nat) :=
  ∃ y, P.SmallIn Y y ∧ P.shape Y s y = d

theorem Fork.right (f : P.Fork Y s v) (p : P.FirstTurn Y s x v)
    (q : P.SecondTurn Y s y v) : P.shape Y s y = (3,2,0) := by
  have low : 2 ≤ P.bar Y s y 2 :=
    (bar_iff (by decide) (by decide)).mpr ((mixed_col s).mp (f.mix p q))
  have hi : ¬(3 ≤ P.bar Y s y 2) := fun g =>
    f.no32 p q ((bar_iff (by decide) (by decide)).mp g)
  have em : ¬(1 ≤ P.bar Y s y 3) := by
    rw [bar_one (by decide) (by decide),q.high f]
    decide
  have e : P.bar Y s y 2 = 2 := by omega
  have d : P.bar Y s y 3 = 0 := by omega
  exact Prod.ext (f.wide p q) (Prod.ext e d)

theorem rulesFiveSix (l : P.Listing L) (f : P.Fork Y s v) :
    P.Occurs Y s (2,1,0) ∧ P.Occurs Y s (3,2,0) := by
  obtain ⟨x,p⟩ := f.first l
  obtain ⟨y,q⟩ := f.second l
  exact ⟨⟨x,p.small f.hook,(f.left p q).shape_eq⟩,⟨y,q.small f.hook,f.right p q⟩⟩

end Heptagon.Packet
end

/- The first five points relative to the chosen subset. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b c d e : α}

structure Lead5 (P : Packet α) (Y : α → Prop) (a b c d e : α) : Prop where
  one : Y a
  two : Y b
  three : Y c
  four : Y d
  five : Y e
  ab : P.lt a b
  bc : P.lt b c
  cd : P.lt c d
  de : P.lt d e
  cut : ∀ i, Y i → P.lt i e → i=a ∨ i=b ∨ i=c ∨ i=d

theorem Listing.lead5 (l : P.Listing L) (size : 5 ≤ num L Y) :
    ∃ a b c d e, P.Lead5 Y a b c d e := by
  have take (M : List α) (h : 5 ≤ M.length) :
      ∃ a b c d e T, M = a::b::c::d::e::T := by
    match M with
    | a::b::c::d::e::T => exact ⟨a,b,c,d,e,T,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp at h
  obtain ⟨a,b,c,d,e,T,eq⟩ := take (names L Y) size
  have sorted : List.Pairwise P.lt (names L Y) := l.sorted.sublist List.filter_sublist
  rw [eq] at sorted
  simp only [List.pairwise_cons,List.forall_mem_cons] at sorted
  have mem (i : α) (h : i ∈ a::b::c::d::e::T) : Y i :=
    (member.mp (show i ∈ names L Y by rw [eq]; exact h)).2
  refine ⟨a,b,c,d,e,mem a (by simp),mem b (by simp),mem c (by simp),mem d (by simp),mem e (by simp),
    sorted.1.1,sorted.2.1.1,sorted.2.2.1.1,sorted.2.2.2.1.1,?_⟩
  intro i yi ie
  have mi : i ∈ names L Y := member.mpr ⟨l.full i,yi⟩
  rw [eq] at mi
  simp only [List.mem_cons] at mi
  rcases mi with h|h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact False.elim (lt_ne ie h)
  · exact False.elim (P.asymm ie (sorted.2.2.2.2.1 i h))


variable (p : P.Lead5 Y a b c d e)
include p

theorem Lead5.toD (yi : Y i) (t : P.lt i d) : i=a ∨ i=b ∨ i=c := by
  rcases p.cut i yi (P.trans t p.de) with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (lt_ne t h)

theorem Lead5.toC (yi : Y i) (t : P.lt i c) : i=a ∨ i=b := by
  rcases p.toD yi (P.trans t p.cd) with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (lt_ne t h)

theorem Lead5.toB (yi : Y i) (t : P.lt i b) : i=a :=
  (p.toC yi (P.trans t p.bc)).resolve_right (lt_ne t)

theorem Lead5.toA (yi : Y i) (t : P.lt i a) : False :=
  lt_ne t (p.toB yi (P.trans t p.ab))

theorem Lead5.pair (yi : Y i) (yj : Y j) (ij : P.lt i j) (jc : P.lt j c) :
    i=a ∧ j=b := by
  rcases p.toC yj jc with h|h
  · subst j; exact False.elim (p.toA yi ij)
  · subst j; exact ⟨p.toB yi ij,rfl⟩

theorem Lead5.triple (yi : Y i) (yj : Y j) (yk : Y k)
    (ij : P.lt i j) (jk : P.lt j k) (kd : P.lt k d) :
    i=a ∧ j=b ∧ k=c := by
  rcases p.toD yk kd with h|h|h
  · subst k; exact False.elim (p.toA yj jk)
  · subst k; have := p.toB yj jk; subst j; exact False.elim (p.toA yi ij)
  · subst k; exact ⟨(p.pair yi yj ij jk).1,(p.pair yi yj ij jk).2,rfl⟩


theorem Lead5.oneHt (s : Bool) : P.ht Y s a = 0 := by
  have hh : ¬1 ≤ P.ht Y s a := fun g => by
    obtain ⟨i,yi,ia⟩ := ht_pos.mp g
    exact p.toA yi ia
  omega

theorem Lead5.twoHt (s : Bool) : P.ht Y s b = 1 := by
  have pos : 1 ≤ P.ht Y s b := ht_pos.mpr ⟨a,p.one,p.ab⟩
  have z : ¬2 ≤ P.ht Y s b := fun g => by
    obtain ⟨i,yi,ib,j,yj,ji,_⟩ := ht2.mp g
    have := p.toB yi ib
    subst i
    exact p.toA yj ji
  omega

theorem Lead5.threeHt (s : Bool) : P.ht Y s c ≤ 2 := by
  have z : ¬3 ≤ P.ht Y s c := fun g => by
    obtain ⟨i,yi,ic,d⟩ := prev_height g
    rcases p.toC yi ic with t|t
    · rw [t,p.oneHt] at d; omega
    · rw [t,p.twoHt] at d; omega
  omega

theorem Lead5.firstSmall : P.SmallIn Y a :=
  both_short p.one (s:=true) (by rw [p.oneHt]; decide) (by rw [p.oneHt]; decide)

theorem Lead5.secondSmall : P.SmallIn Y b :=
  both_short p.two (s:=true) (by rw [p.twoHt]; decide) (by rw [p.twoHt]; decide)

theorem Lead5.base (s : Bool) : P.Occurs Y s (0,0,0) ∧ P.Occurs Y s (1,0,0) := by
  have a0 : P.Hook Y s a 0 0 := ⟨p.firstSmall,p.oneHt _,p.oneHt _,
    no_mix (s:=s) (by rw [p.oneHt]; decide)⟩
  have b0 : P.Hook Y s b 1 1 := ⟨p.secondSmall,p.twoHt _,p.twoHt _,
    no_mix (s:=s) (by rw [p.twoHt]; decide)⟩
  exact ⟨⟨a,p.firstSmall,a0.shape_eq⟩,⟨b,p.secondSmall,b0.shape_eq⟩⟩

theorem Lead5.thirdHook (abc : P.turn s a b c) : P.Hook Y s c 2 1 := by
  have w := ht2.mpr (show ∃ x, Y x ∧ P.lt x c ∧ P.TripleIn Y s x c from
    ⟨b,p.two,p.bc,a,p.one,p.ab,abc⟩)
  have d : ¬2 ≤ P.ht Y (!s) c := by
    intro g
    obtain ⟨j,yj,jc,i,yi,ij,t⟩ := ht2.mp g
    obtain ⟨rfl,rfl⟩ := p.pair yi yj ij jc
    exact turn_conflict abc t
  have l : 1 ≤ P.ht Y (!s) c := ht_pos.mpr ⟨b,p.two,p.bc⟩
  exact ⟨both_short p.three (p.threeHt s) (p.threeHt _),
    Nat.le_antisymm (p.threeHt s) w,by omega,no_mix (s:=(!s)) (by omega)⟩

theorem Lead5.ruleOne (s : Bool) : P.Occurs Y s (2,0,0) ∨ P.Occurs Y s (1,1,0) := by
  rcases sign_alt s P a b c with v|v
  · have q := p.thirdHook v
    exact Or.inl ⟨c,q.small,q.shape_eq⟩
  · have q : P.Hook Y s c 1 2 := by simpa using (p.thirdHook v).flip
    exact Or.inr ⟨c,q.small,q.shape_eq⟩


theorem Lead5.notHigh (s : Bool) (yi : Y i) (id : P.lt i d) : P.ht Y s i ≤ 2 := by
  rcases p.toD yi id with t|t|t
  · rw [t,p.oneHt]; decide
  · rw [t,p.twoHt]; decide
  · rw [t]; exact p.threeHt _

theorem Lead5.fourthSmall : P.SmallIn Y d := by
  refine ⟨p.four,?_⟩
  rintro ⟨s,v⟩
  obtain ⟨i,yi,id,g⟩ := v.past
  have := p.notHigh s yi id
  omega

theorem Lead5.pairD (yi : Y i) (yj : Y j) (ij : P.lt i j) (jd : P.lt j d) :
    i=a ∧ j=b ∨ i=a ∧ j=c ∨ i=b ∧ j=c := by
  rcases p.toD yj jd with t|t|t
  · subst j; exact False.elim (p.toA yi ij)
  · subst j; exact Or.inl ⟨p.toB yi ij,rfl⟩
  · subst j
    rcases p.toC yi ij with v|v
    · exact Or.inr (Or.inl ⟨v,rfl⟩)
    · exact Or.inr (Or.inr ⟨v,rfl⟩)

theorem Lead5.highD (hi : 3 ≤ P.ht Y s d) :
    P.Four s a b c d ∧ P.Hook Y s d 3 1 := by
  obtain ⟨k,yk,kd,i,j,yi,yj,r⟩ := ht3.mp hi
  obtain ⟨rfl,rfl,rfl⟩ := p.triple yi yj yk r.ab r.bc kd
  have h : ¬2 ≤ P.ht Y (!s) d := by
    intro g
    obtain ⟨y,yy,yd,x,yx,xy,t⟩ := ht2.mp g
    rcases p.pairD yx yy xy yd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact turn_conflict r.drop.1 t
    · exact turn_conflict r.drop.2 t
    · exact turn_conflict r.bcd t
  have l : 1 ≤ P.ht Y (!s) d := ht_pos.mpr ⟨k,yk,kd⟩
  exact ⟨r,p.fourthSmall,Nat.le_antisymm bar_le hi,by omega,no_mix (s:=(!s)) (by omega)⟩

omit p in
theorem shortShape (w : P.ht Y s x ≤ 2) (h : P.ht Y (!s) x ≤ 2)
    (filled : 2 ≤ P.ht Y s x) :
    P.shape Y s x = (2,0,0) ∨ P.shape Y s x = (2,1,0) ∨ P.shape Y s x = (2,2,0) := by
  have z : ¬1 ≤ P.bar Y s x 3 := by rw [bar_one (by decide) (by decide)]; omega
  have m := bar_mono (P:=P) (Y:=Y) (s:=s) (x:=x) (by decide : 1 ≤ 2)
  change P.bar Y s x 2 ≤ P.ht Y s x at m
  have eq : P.bar Y s x 3 = 0 := by omega
  have eqw : P.bar Y s x 1 = 2 := Nat.le_antisymm w filled
  simp only [shape,eqw,eq,Prod.mk.injEq,and_true,true_and]
  omega


theorem Lead5.initial (abc : P.turn s a b c)
    (no300 : ¬P.Occurs Y s (3,0,0))
    (no210 : ¬P.Occurs Y s (2,1,0)) (no220 : ¬P.Occurs Y s (2,2,0)) :
    P.Hook Y s d 1 2 := by
  have below : P.ht Y s d ≤ 2 := by
    by_cases h : 3 ≤ P.ht Y s d
    · exact False.elim (no300 ⟨d,p.fourthSmall,(p.highD h).2.shape_eq⟩)
    · omega
  have high : P.ht Y (!s) d ≤ 2 := by
    by_cases h : 3 ≤ P.ht Y (!s) d
    · exact False.elim (turn_conflict abc (p.highD h).1.abc)
    · omega
  have w : ¬2 ≤ P.ht Y s d := by
    intro t
    rcases shortShape below high t with e1|e1|e1
    · exact shape_ne p.three p.fourthSmall p.cd s
        ((p.thirdHook abc).shape_eq.trans e1.symm)
    · exact no210 ⟨d,p.fourthSmall,e1⟩
    · exact no220 ⟨d,p.fourthSmall,e1⟩
  have d0 : 1 ≤ P.ht Y s d := ht_pos.mpr ⟨c,p.three,p.cd⟩
  have turn : P.turn (!s) b c d :=
    (sign_alt s P _ _ _).resolve_left (fun t => w (ht2.mpr
      ⟨c,p.three,p.cd,b,p.two,p.bc,t⟩))
  have dg : 2 ≤ P.ht Y (!s) d := ht2.mpr ⟨c,p.three,p.cd,b,p.two,p.bc,turn⟩
  exact ⟨p.fourthSmall,by omega,by omega,no_mix (s:=s) (by omega)⟩

theorem Lead5.ruleTwoB (s : Bool)
    (no300 : ¬P.Occurs Y s (3,0,0))
    (no210 : ¬P.Occurs Y s (2,1,0)) (no220 : ¬P.Occurs Y s (2,2,0)) :
    P.Occurs Y s (1,1,0) := by
  rcases sign_alt s P a b c with v|v
  · exact ⟨d,p.fourthSmall,(p.initial v no300 no210 no220).shape_eq⟩
  · have q : P.Hook Y s c 1 2 := by simpa using (p.thirdHook v).flip
    exact ⟨c,q.small,q.shape_eq⟩

end Heptagon.Packet
end

/- In the exceptional opening the fifth shape contains the entire 2 by 3 rectangle. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b c d e : α}

theorem sameEnd (sm : P.SmallIn Y e) (l : ∃ i, Y i ∧ P.lt i e)
    (ge : 3 ≤ P.ht Y s e)
    (all : ∀ {i j}, Y i → Y j → P.lt i j → P.lt j e → P.turn s i j e) :
    P.Hook Y s e 3 1 := by
  have k : 1 ≤ P.ht Y (!s) e := ht_pos.mpr l
  have m : ¬2 ≤ P.ht Y (!s) e := by
    intro r
    obtain ⟨j,yj,je,i,yi,ij,t⟩ := ht2.mp r
    exact turn_conflict (all yi yj ij je) t
  exact ⟨sm,Nat.le_antisymm bar_le ge,by omega,no_mix (s:=(!s)) (by omega)⟩

variable (p : P.Lead5 Y a b c d e)
include p

theorem Lead5.lessD (yi : Y i) (ie : P.lt i e) : P.lt i d ∨ i=d := by
  rcases p.cut i yi ie with h|h|h|h
  · exact Or.inl (h.symm ▸ P.trans p.ab (P.trans p.bc p.cd))
  · exact Or.inl (h.symm ▸ P.trans p.bc p.cd)
  · exact Or.inl (h.symm ▸ p.cd)
  · exact Or.inr h

theorem Lead5.earlyBound (h : P.Hook Y s d 1 2) (yi : Y i) (ie : P.lt i e)
    (t : Bool) : P.ht Y t i ≤ 2 := by
  rcases p.lessD yi ie with lt|eq
  · exact p.notHigh t yi lt
  · subst i
    rcases sign_cases s t with eq|eq <;> subst t
    · rw [h.width]; decide
    · rw [h.height]; decide

theorem Lead5.fifthSmall (h : P.Hook Y s d 1 2) : P.SmallIn Y e := by
  refine ⟨p.five,?_⟩
  rintro ⟨t,u⟩
  obtain ⟨i,yi,ie,r⟩ := u.past
  have := p.earlyBound h yi ie t
  omega

omit p in
theorem Hook.allD (h : P.Hook Y s d 1 2) (yi : Y i) (yj : Y j) (ij : P.lt i j)
    (jd : P.lt j d) : P.turn (!s) i j d := by
  refine (sign_alt s P _ _ _).resolve_left ?_
  intro bad
  have t : 2 ≤ P.ht Y s d := ht2.mpr ⟨j,yj,jd,i,yi,ij,bad⟩
  rw [h.width] at t
  omega

theorem Lead5.noWide (h : P.Hook Y s d 1 2) (no300 : ¬P.Occurs Y s (3,0,0)) :
    P.ht Y s e ≤ 2 := by
  by_cases hi : 3 ≤ P.ht Y s e
  · obtain ⟨k,yk,ke,i,j,yi,yj,r⟩ := ht3.mp hi
    rcases p.lessD yk ke with kd|eq
    · obtain ⟨rfl,rfl,rfl⟩ := p.triple yi yj yk r.ab r.bc kd
      have all3 : ∀ {x y}, Y x → Y y → P.lt x y → P.lt y d → P.turn s x y e := by
        intro x y yx yy xy yd
        rcases p.pairD yx yy xy yd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact r.drop.1
        · exact r.drop.2
        · exact r.bcd
      have across {x y : α} (yx : Y x) (yy : Y y) (xy : P.lt x y) (yd : P.lt y d) :=
        (row_turn s xy yd p.de).ab (fun t => turn_conflict t (h.allD yx yy xy yd))
          (all3 yx yy xy yd)
      apply False.elim
      apply no300
      refine ⟨e,p.fifthSmall h,?_⟩
      have sm : P.Hook Y s e 3 1 := by
        apply sameEnd (p.fifthSmall h) ⟨d,p.four,p.de⟩ hi
        intro x y yx yy xy ye
        rcases p.lessD yy ye with yd|eq
        · exact all3 yx yy xy yd
        · subst y
          rcases p.toD yx xy with u|u|u
          · subst x; exact (across yi yj r.ab (P.trans r.bc kd)).1
          · subst x; exact (across yj yk r.bc kd).1
          · subst x; exact (across yj yk r.bc kd).2
      exact sm.shape_eq
    · subst k
      exact False.elim (turn_conflict r.abc (h.allD yi yj r.ab r.bc))
  · omega


theorem Lead5.tallE (abc : P.turn s a b c) (h : P.Hook Y s d 1 2)
    (no300 : ¬P.Occurs Y s (3,0,0)) (no210 : ¬P.Occurs Y s (2,1,0))
    (no220 : ¬P.Occurs Y s (2,2,0)) : 3 ≤ P.ht Y (!s) e := by
  have w := p.noWide h no300
  have u := p.fifthSmall h
  by_cases h₂ : P.ht Y (!s) e ≤ 2
  · have g : 2 ≤ P.ht Y s e := by
      by_cases z : P.ht Y s e ≤ 1
      · have v : P.Hook Y s e (P.ht Y s e) (P.ht Y (!s) e) := ⟨u,rfl,rfl,no_mix z⟩
        exact False.elim (v.excludes p.four p.de (by rw [h.width]; exact z)
          (by rw [h.height]; exact h₂))
      · omega
    rcases shortShape w h₂ g with ep|ep|ep
    · exact False.elim (shape_ne p.three u (P.trans p.cd p.de) s
        ((p.thirdHook abc).shape_eq.trans ep.symm))
    · exact False.elim (no210 ⟨e,u,ep⟩)
    · exact False.elim (no220 ⟨e,u,ep⟩)
  · omega

theorem Lead5.mixedE (abc : P.turn s a b c) (h : P.Hook Y s d 1 2)
    (hi : 3 ≤ P.ht Y (!s) e) (no111 : ¬P.Occurs Y s (1,1,1)) :
    P.Box Y s e 2 3 := by
  obtain ⟨k,yk,ke,i,j,yi,yj,r⟩ := ht3.mp hi
  rcases p.lessD yk ke with kd|eq
  · obtain ⟨rfl,rfl,rfl⟩ := p.triple yi yj yk r.ab r.bc kd
    exact False.elim (turn_conflict abc r.abc)
  · subst k
    by_cases u : P.TripleIn Y s d e
    · exact ⟨d,p.four,p.de,rank_two.mpr u,rank_three.mpr ⟨i,j,yi,yj,r⟩⟩
    · have ev {z} (yz : Y z) (zd : P.lt z d) : P.turn (!s) z d e :=
        (sign_alt s P z d e).resolve_left fun t => u ⟨z,yz,zd,t⟩
      have sm : P.Hook Y (!s) e 3 1 := by
        apply sameEnd (p.fifthSmall h) ⟨d,p.four,p.de⟩ hi
        intro x y yx yy xy ye
        rcases p.lessD yy ye with yd|eq
        · exact ((row_turn (!s) xy yd p.de).ad (h.allD yx yy xy yd) (ev yy yd)).1
        · subst y; exact ev yx xy
      have hook : P.Hook Y s e 1 3 := by simpa using sm.flip
      exact False.elim (no111 ⟨e,hook.small,hook.shape_eq⟩)


theorem Lead5.ruleTwoC (abc : P.turn s a b c)
    (no300 : ¬P.Occurs Y s (3,0,0)) (no111 : ¬P.Occurs Y s (1,1,1))
    (no210 : ¬P.Occurs Y s (2,1,0)) (no220 : ¬P.Occurs Y s (2,2,0)) :
    ¬(P.Occurs Y s (2,2,1) ∨ P.Occurs Y s (2,1,1)) := by
  have h := p.initial abc no300 no210 no220
  have box := p.mixedE abc h (p.tallE abc h no300 no210 no220) no111
  have row : 2 ≤ P.bar Y s e 3 := (bar_iff (by decide) (by decide)).mpr box
  have r1 := Nat.le_trans row (bar_mono (by decide : 1 ≤ 3))
  have r2 := Nat.le_trans row (bar_mono (by decide : 2 ≤ 3))
  have impossible (i : α) (sm : P.SmallIn Y i)
      (w : P.bar Y s i 1 = 2) (g : P.bar Y s i 2 ≤ 2) (j : P.bar Y s i 3 = 1) : False := by
    rcases P.tri i e with ie|eq|ei
    · have u : 3 ≤ P.ht Y (!s) i :=
        (bar_one (by decide) (by decide)).mp (Nat.le_of_eq j.symm)
      have v := p.earlyBound h sm.1 ie (!s)
      omega
    · subst i; omega
    · exact incomparable p.five sm ei s ⟨by omega,by omega,by omega⟩
  rintro (⟨i,t,u⟩|⟨i,t,u⟩) <;> simp only [shape,Prod.mk.injEq] at u <;>
    exact impossible i t u.1 (by omega) u.2.2

end Heptagon.Packet
end

/- Order duality of diagrams, including all occurrence witnesses. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

abbrev Diagram := Nat × Nat × Nat

def level (d : Diagram) (j : Nat) :=
  if j ≤ d.2.2 then 3 else if j ≤ d.2.1 then 2 else if j ≤ d.1 then 1 else 0

def transpose (d : Diagram) : Diagram := (level d 1,level d 2,level d 3)

theorem bar_swap (h : 1 ≤ a) (k : a ≤ 3) :
    P.bar Y (!s) x a = level (P.shape Y s x) a := by
  have swap (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 3) :
      n ≤ P.bar Y (!s) x a ↔ a ≤ P.bar Y s x n := by
    rw [bar_iff lo hi,bar_iff h k]
    exact ⟨fun t => by simpa using t.swap, Box.swap⟩
  have m := swap 1 (by decide) (by decide)
  have n := swap 2 (by decide) (by decide)
  have r := swap 3 (by decide) (by decide)
  have u : P.bar Y (!s) x a ≤ 3 := bar_le
  unfold level shape
  simp only
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem shape_swap : P.shape Y (!s) x = transpose (P.shape Y s x) :=
  Prod.ext (bar_swap (by decide) (by decide)) (Prod.ext (bar_swap (by decide) (by decide))
    (bar_swap (by decide) (by decide)))

theorem Occurs.swap {d : Diagram} (h : P.Occurs Y s d) : P.Occurs Y (!s) (transpose d) := by
  obtain ⟨x,sm,u⟩ := h
  exact ⟨x,sm,by rw [shape_swap,u]⟩

theorem Occurs.hook {d : Diagram} (h : P.Occurs Y s d) (thin : d.2.1 ≤ 1) :
    P.Present Y s d.1 (level d 1) := by
  obtain ⟨i,sm,eq⟩ := h
  have w : P.ht Y s i = d.1 := congrArg Prod.fst eq
  have z : P.ht Y (!s) i = level d 1 := by
    rw [ht,bar_swap (by decide) (by decide),eq]
  refine ⟨i,sm,w,z,?_⟩
  intro m
  have m2 : 2 ≤ P.bar Y s i 2 :=
    (bar_iff (by decide) (by decide)).mpr ((mixed_col s).mp m)
  have eq2 : P.bar Y s i 2 = d.2.1 := congrArg (fun t : Diagram => t.2.1) eq
  omega

theorem Present.asShape (h : P.Present Y s a b) :
    P.Occurs Y s (a,if 2 ≤ b then 1 else 0,if 3 ≤ b then 1 else 0) := by
  obtain ⟨i,k⟩ := h
  exact ⟨i,k.small,k.shape_eq⟩


structure Admissible (r : Diagram → Prop) : Prop where
  base : r (0,0,0) ∧ r (1,0,0)
  one : r (2,0,0) ∨ r (1,1,0)
  two : ¬r (2,2,0) → ¬r (2,1,0) →
    (r (2,0,0) ∨ r (1,1,1)) ∧ (r (1,1,0) ∨ r (3,0,0)) ∧
      (¬r (3,0,0) → ¬r (1,1,1) →
        ¬((r (3,2,0) ∨ r (3,1,0)) ∧ (r (2,2,1) ∨ r (2,1,1))))
  three : ¬r (3,0,0) → ¬r (1,1,1) → r (3,1,0) → r (2,1,1) → r (2,1,0)
  four : ¬r (1,1,1) → ¬r (2,0,0) → r (2,1,1) → r (2,1,0)
  fiveSix : ¬r (3,1,0) → ¬r (2,1,1) → ¬r (3,0,0) → ¬r (1,1,1) → ¬r (1,1,0) →
    r (3,1,1) → r (2,1,0) ∧ r (3,2,0)

theorem Listing.admissible (l : P.Listing L) (size : 5 ≤ num L Y) (s : Bool) :
    Admissible (P.Occurs Y s) := by
  obtain ⟨a,b,c,d,e,p⟩ := l.lead5 size
  refine ⟨p.base s,p.ruleOne s,?_,?_,?_,?_⟩
  · intro n220 n210
    have v : ∀ {d : Diagram}, P.Occurs Y (!s) d → P.Occurs Y s (transpose d) := by
      intro d r
      simpa using r.swap
    have h220 : ¬P.Occurs Y (!s) (2,2,0) := fun t => n220 (v t)
    have h210 : ¬P.Occurs Y (!s) (2,1,0) := fun t => n210 (v t)
    refine ⟨?_,?_,?_⟩
    · by_cases k : P.Occurs Y s (1,1,1)
      · exact Or.inr k
      · exact Or.inl (v (p.ruleTwoB (!s) (fun t => k (v t)) h210 h220))
    · by_cases k : P.Occurs Y s (3,0,0)
      · exact Or.inr k
      · exact Or.inl (p.ruleTwoB s k n210 n220)
    · rintro n300 n111 ⟨hi,lo⟩
      rcases sign_alt s P a b c with u|u
      · exact p.ruleTwoC u n300 n111 n210 n220 lo
      · apply p.ruleTwoC u (fun t => n111 (v t)) (fun t => n300 (v t)) h210 h220
        exact hi.imp (fun t => t.swap) (fun t => t.swap)
  · intro n300 n111 k g
    exact (ruleThree (s:=s) (Y:=Y) l (fun t => n300 t.asShape)
      (fun t => n111 t.asShape) (k.hook (by decide)) (g.hook (by decide))).asShape
  · intro n111 n200 u
    have z : P.Present Y s 2 3 := u.hook (by decide)
    rcases ruleFour l (absent_flip (s:=s) (Y:=Y) (a:=1) (b:=3)
        (fun t => n111 t.asShape)) z.flip with h|h
    · have t : P.Present Y s 2 1 := by simpa using h.flip
      exact False.elim (n200 t.asShape)
    · have t : P.Present Y s 2 2 := by simpa using h.flip
      exact t.asShape
  · intro n310 n211 n300 n111 n110 u
    have r : P.Present Y s 3 3 := u.hook (by decide)
    obtain ⟨i,t⟩ := r
    exact rulesFiveSix (s:=s) (v:=i) (Y:=Y) l
      ⟨t,fun h => n110 h.asShape,fun h => n300 h.asShape,fun h => n111 h.asShape,
        fun h => n310 h.asShape,fun h => n211 h.asShape⟩

end Heptagon.Packet
end

/- Rounding the diagram list after the first few missing diagrams. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

def area (d : Diagram) := d.1 + d.2.1 + d.2.2

/-- Undecided small diagrams may be treated as present.
    Within an area layer any tie order is allowed. -/
structure Rounds (r w : Diagram → Prop) : Prop where
  keeps : ∀ {d}, r d → w d
  order : ∀ {d k}, k ∈ twenty → ¬w k → w d → ¬r d → area d ≤ area k

variable {r w : Diagram → Prop} {q d : Diagram}

theorem Rounds.absent (h : Rounds r w) (t : ¬w d) : ¬r d := fun u => t (h.keeps u)
theorem Rounds.known (h : Rounds r w) (t : ¬w q) (u : w d) (high : area q < area d) (legal : q ∈ twenty) :
    r d := Classical.byContradiction (fun x => Nat.not_lt_of_ge (h.order legal t u x) high)

theorem Admissible.round (r0 : Admissible r) (h : Rounds r w) : Admissible w := by
  refine ⟨r0.base.imp h.keeps h.keeps,r0.one.imp h.keeps h.keeps,?_,?_,?_,?_⟩
  · intro n220 n210
    obtain ⟨a,b,c⟩ := r0.two (h.absent n220) (h.absent n210)
    refine ⟨a.imp h.keeps h.keeps,b.imp h.keeps h.keeps,?_⟩
    rintro n300 n111 ⟨hi,lo⟩
    exact c (h.absent n300) (h.absent n111) ⟨hi.imp
      (fun t => h.known n300 t (by decide) (by decide)) (fun t => h.known n300 t (by decide) (by decide)),
      lo.imp (fun t => h.known n300 t (by decide) (by decide)) (fun t => h.known n300 t (by decide) (by decide))⟩
  · intro n300 n111 k g
    exact h.keeps (r0.three (h.absent n300) (h.absent n111)
      (h.known n300 k (by decide) (by decide)) (h.known n300 g (by decide) (by decide)))
  · intro n111 n200 u
    exact h.keeps (r0.four (h.absent n111) (h.absent n200)
      (h.known n200 u (by decide) (by decide)))
  · intro n310 n211 n300 n111 n110 u
    exact (r0.fiveSix (h.absent n310) (h.absent n211) (h.absent n300)
      (h.absent n111) (h.absent n110) (h.known n110 u (by decide) (by decide))).imp h.keeps h.keeps

theorem Listing.pruned (l : P.Listing L) (size : 5 ≤ num L Y) (s : Bool)
    (h : Rounds (P.Occurs Y s) w) : Admissible w :=
  (l.admissible size s).round h

end Heptagon.Packet
end

#print axioms Heptagon.Packet.Listing.admissible
#print axioms Heptagon.Packet.Listing.pruned

/- Lean 4.37.1, Init only.
   All finite evidence and all geometry are represented by precise assumptions
   in Rows41 and Transfer. The lists and the reductions are defined here.
   No evaluation result is used to establish a theorem. -/

/- The 18 optional small diagrams and the missing prefix of an actual display. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

def slots : List Diagram :=
  [(3,3,3),(3,3,2),(3,3,1),(3,2,2),(3,3,0),(3,2,1),(2,2,2),(3,2,0),(3,1,1),
   (2,2,1),(3,1,0),(2,2,0),(2,1,1),(3,0,0),(2,1,0),(1,1,1),(2,0,0),(1,1,0)]

theorem slot_sort : slots.Pairwise (fun x y => area y ≤ area x) := by decide
theorem slot_nodup : slots.Nodup := by decide
theorem slot_size : slots.length = 18 := rfl

theorem slot_subset : slots ⊆ twenty := by
  have h : slots.all (fun d => decide (d ∈ twenty)) = true := by decide
  intro d t
  exact of_decide_eq_true ((List.all_eq_true.mp h) d t)

theorem slot_complete {d : Diagram} (ok : d ∈ twenty) :
    d ∈ slots ∨ d = (0,0,0) ∨ d = (1,0,0) := by
  have h : twenty.all (fun k => decide (k ∈ slots ∨ k = (0,0,0) ∨ k = (1,0,0))) = true :=
    by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) d ok)

theorem transpose_facts {d : Diagram} (ok : d ∈ twenty) :
    transpose d ∈ twenty ∧ transpose (transpose d) = d ∧ area (transpose d) = area d := by
  have h : twenty.all (fun k => decide
    (transpose k ∈ twenty ∧ transpose (transpose k) = k ∧ area (transpose k) = area k)) = true :=
      by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) d ok)

def holes (P : Packet α) (Y : α → Prop) := names slots (fun d => ¬P.Occurs Y true d)
def unlisted (F : List Diagram) (d : Diagram) := d ∈ twenty ∧ d ∉ F
def reflected (F : List Diagram) (d : Diagram) := d ∈ twenty ∧ transpose d ∉ F

theorem Occurs.valid {d : Diagram} (u : P.Occurs Y s d) : d ∈ twenty := by
  obtain ⟨v,_,eq⟩ := u
  rw [←eq]; exact shape_mem

theorem dead (F : List Diagram) (good : F ⊆ P.holes Y)
    {d : Diagram} (a : d ∈ F) : ¬P.Occurs Y true d := (member.mp (good a)).2


theorem Rounds.dual {F : List Diagram} (h : Rounds (P.Occurs Y true) (unlisted F)) :
    Rounds (P.Occurs Y false) (reflected F) := by
  constructor
  · intro d t
    exact ⟨t.valid,(h.keeps t.swap).2⟩
  · intro d k kh hole ok miss
    obtain ⟨dk,eq,area1⟩ := transpose_facts ok.1
    obtain ⟨kk,_,area2⟩ := transpose_facts kh
    rw [←area1,←area2]
    refine h.order kk (fun u => hole ⟨kh,u.2⟩) ⟨dk,ok.2⟩ ?_
    intro z
    have y : P.Occurs Y false (transpose (transpose d)) := z.swap
    exact miss (eq ▸ y)

theorem Listing.holeCut (l : P.Listing L) (size : 5 ≤ num L Y) (k : Nat) :
    Rounds (P.Occurs Y true) (unlisted ((P.holes Y).take k)) := by
  have real := l.admissible size true
  constructor
  · intro d m
    exact ⟨m.valid,fun t => dead _ (List.take_sublist _ _).subset t m⟩
  · intro d q qh miss ok no
    have mq : q ∈ (P.holes Y).take k := Classical.byContradiction (fun w => miss ⟨qh,w⟩)
    have ds : d ∈ slots := by
      rcases slot_complete ok.1 with x|eq|eq
      · exact x
      · exact False.elim (no (eq.symm ▸ real.base.1))
      · exact False.elim (no (eq.symm ▸ real.base.2))
    have md : d ∈ P.holes Y := member.mpr ⟨ds,no⟩
    have ht : d ∈ (P.holes Y).take k ++ (P.holes Y).drop k := by
      rw [List.take_append_drop]; exact md
    have sorted : ((P.holes Y).take k ++ (P.holes Y).drop k).Pairwise
        (fun x y => area y ≤ area x) := by
      rw [List.take_append_drop]; exact slot_sort.sublist List.filter_sublist
    exact (List.pairwise_append.mp sorted).2.2 q mq d
      ((List.mem_append.mp ht).resolve_left ok.2)

def Survives (F : List Diagram) := Admissible (unlisted F) ∧ Admissible (reflected F)

theorem Listing.survives (l : P.Listing L) (size : 5 ≤ num L Y) (k : Nat) :
    Survives ((P.holes Y).take k) :=
  ⟨l.pruned size true (l.holeCut size k),l.pruned size false (l.holeCut size k).dual⟩


def table : List Diagram := (0,0,0)::(1,0,0)::slots
theorem table_nodup : table.Nodup := by decide
theorem table_size : table.length = 20 := rfl

theorem Occurs.in_table {d : Diagram} (h : P.Occurs Y s d) : d ∈ table := by
  simp only [table,List.mem_cons]
  rcases slot_complete h.valid with t|t|t
  · exact Or.inr (Or.inr t)
  · exact Or.inl t
  · exact Or.inr (Or.inl t)

theorem Listing.equalSize (l : P.Listing L) (Y : α → Prop) :
    num table (P.Occurs Y true) = num L (P.SmallIn Y) := by
  let K := names L (P.SmallIn Y)
  let A := K.map (P.shape Y true)
  let B := names table (P.Occurs Y true)
  have ord : K.Pairwise P.lt := l.sorted.sublist List.filter_sublist
  have na : A.Nodup := List.pairwise_map.mpr (ord.imp_of_mem (fun hx hy lt =>
      shape_ne (member.mp hx).2.1 (member.mp hy).2 lt true))
  have nb : B.Nodup := table_nodup.sublist List.filter_sublist
  have hb : B ⊆ A := by
    intro d md
    obtain ⟨v,hv,dv⟩ := (member.mp md).2
    exact List.mem_map.mpr ⟨v,member.mpr ⟨l.full v,hv⟩,dv⟩
  have ha : A ⊆ B := by
    intro d md
    obtain ⟨v,hv,dv⟩ := List.mem_map.mp md
    have u : P.Occurs Y true d := ⟨v,(member.mp hv).2,dv⟩
    exact member.mpr ⟨u.in_table,u⟩
  have eq : B.length = A.length :=
    Nat.le_antisymm (nb.length_le_of_subset hb) (na.length_le_of_subset ha)
  rw [show A.length = K.length from List.length_map _] at eq
  exact eq

theorem Listing.holeCount (l : P.Listing L) (size : 5 ≤ num L Y) :
    num L (P.SmallIn Y) + (P.holes Y).length = 20 := by
  have b := (l.admissible size true).base
  have miss : num table (fun d => ¬P.Occurs Y true d) = (P.holes Y).length := by
    simp [num,table,names,b.1,b.2,holes]
  rw [←l.equalSize,←miss,←complement,table_size]

end Heptagon.Packet
end

/- Actual finite obligations after the six cuts. The combinations are in lexicographic order. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

def combos : Nat → List Diagram → List (List Diagram)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,x::xs => (combos k xs).map (List.cons x) ++ combos (k+1) xs

theorem in_combos {F M : List Diagram} (sub : F.Sublist M) :
    F ∈ combos F.length M := by
  induction sub with
  | slnil => exact List.mem_cons_self
  | @cons l n x _ ih =>
    cases l with
    | nil => exact List.mem_cons_self
    | cons y r =>
      exact List.mem_append.mpr (Or.inr ih)
  | @cons_cons l n x _ ih =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l,ih,rfl⟩))

def Allowed (k : Nat) (F : List Diagram) := F ∈ combos k slots ∧ Survives F

theorem Listing.allowed (l : P.Listing L) (size : 5 ≤ num L Y)
    (k : Nat) (fits : num L (P.SmallIn Y) + k ≤ 20) :
    Allowed k ((P.holes Y).take k) := by
  have len : ((P.holes Y).take k).length = k := by
    have z := l.holeCount size
    exact List.length_take.trans (Nat.min_eq_left (by omega))
  have sub : ((P.holes Y).take k).Sublist slots :=
    (List.take_sublist _ _).trans List.filter_sublist
  exact ⟨by simpa only [len] using in_combos sub,l.survives size k⟩

structure Numerical (P : Packet α) (L : List α) : Prop where
  old : ∀ {Y y s}, P.Display Y y s →
    num L (fun x => Y x ∧ ¬P.EndsIn Y false x) +
    num L (fun x => Y x ∧ ¬P.EndsIn Y true x) ≤
      max 42 (num L (P.SmallIn Y) + 26)
  w41 : ∀ F, Allowed 6 F → ∀ {Y y s}, P.Display Y y s → 27 ≤ num L Y →
    41 ≤ num L Y + num L (P.SmallIn Y) → (P.holes Y).take 6 = F → False
  w42 : ∀ F, Allowed 5 F → ∀ {Y y s}, P.Display Y y s → num L Y = 27 →
    num L (P.SmallIn Y) = 15 → P.holes Y = F → False
  cells : P.ShortExclusions L

theorem Numerical.side (l : P.Listing L) (h : P.Numerical L) : P.Uniform L := by
  refine ⟨h.old,?_,?_⟩
  · intro Y y s d yn w u
    exact h.w41 _ (l.allowed (Y:=Y) (by omega) 6 (by omega)) d yn w rfl
  · intro Y y s d yn u
    have z := l.holeCount (Y:=Y) (by omega)
    exact h.w42 _ (l.allowed (Y:=Y) (by omega) 5 (by omega)) d yn u
      (List.take_of_length_le (by omega)).symm

theorem fortyCases (l : P.Listing L) (size : L.length=41) (ok : P.NoSix)
    (f : P.Numerical L) (g : P.rev.Numerical L.reverse) : False :=
  balance40 l size ok (f.side l) (g.side l.rev) f.cells g.cells

end Heptagon.Packet
end

/- Executable selection, separate from the proof of soundness. -/
set_option autoImplicit false
namespace Heptagon.Packet
open Heptagon.Forty


set_option synthInstance.maxSize 4096

def accepts (r : Diagram → Prop) [DecidablePred r] : Bool := decide (
  (r (0,0,0) ∧ r (1,0,0)) ∧
  (r (2,0,0) ∨ r (1,1,0)) ∧
  (¬r (2,2,0) → ¬r (2,1,0) →
    (r (2,0,0) ∨ r (1,1,1)) ∧ (r (1,1,0) ∨ r (3,0,0)) ∧
      (¬r (3,0,0) → ¬r (1,1,1) →
        ¬((r (3,2,0) ∨ r (3,1,0)) ∧ (r (2,2,1) ∨ r (2,1,1))))) ∧
  (¬r (3,0,0) → ¬r (1,1,1) → r (3,1,0) → r (2,1,1) → r (2,1,0)) ∧
  (¬r (1,1,1) → ¬r (2,0,0) → r (2,1,1) → r (2,1,0)) ∧
  (¬r (3,1,0) → ¬r (2,1,1) → ¬r (3,0,0) → ¬r (1,1,1) → ¬r (1,1,0) →
    r (3,1,1) → r (2,1,0) ∧ r (3,2,0)))

theorem accepts_iff (r : Diagram → Prop) [DecidablePred r] :
    accepts r = true ↔ Admissible r := by
  unfold accepts
  rw [decide_eq_true_iff]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

instance listedDec (F : List Diagram) : DecidablePred (unlisted F) :=
  fun _ => inferInstanceAs (Decidable (_ ∈ twenty ∧ _ ∉ F))

instance reflectedDec (F : List Diagram) : DecidablePred (reflected F) :=
  fun _ => inferInstanceAs (Decidable (_ ∈ twenty ∧ transpose _ ∉ F))

def valid (F : List Diagram) : Bool := accepts (unlisted F) && accepts (reflected F)
def positions (k : Nat) : List (List Diagram) := (combos k slots).filter valid

theorem positions_iff (k : Nat) (F : List Diagram) : F ∈ positions k ↔ Allowed k F := by
  simp only [positions,List.mem_filter,valid,Bool.and_eq_true,accepts_iff]
  exact Iff.rfl

end Heptagon.Packet

/- The interface requires S2 only on the balanced carrier. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace Heptagon.Packet
open Heptagon.Forty

variable {α : Type} {P : Packet α} {Y : α → Prop} {s t : Bool} {L : List α}
variable {x y z v i j k : α} {a b : Nat}

/-- In the absence of six-chains, common-end violations reduce to 5 vs 4. -/
def Compatible (P : Packet α) : Prop :=
  ∀ {s : Bool} {a b c d e f g : α},
    P.Five s a b c d e → P.Four (!s) a f g e → False

theorem Compatible.rev (h : P.Compatible) : P.rev.Compatible := fun f g => h f.rev g.rev

/-- Numerical hypotheses. Neither the choice of display nor its colours are canonical. -/
structure CheckedRows (P : Packet α) (L : List α) : Prop where
  b5 : ∀ {Y y s}, P.Display Y y s →
    num L (fun x => Y x ∧ ¬P.EndsIn Y false x) +
    num L (fun x => Y x ∧ ¬P.EndsIn Y true x) ≤
      max 42 (num L (P.SmallIn Y) + 26)
  w41 : ∀ F ∈ positions 6, ∀ {Y y s}, P.Display Y y s → 27 ≤ num L Y →
    41 ≤ num L Y + num L (P.SmallIn Y) → num L Y + num L (P.SmallIn Y) ≤ 42 →
    num L (P.SmallIn Y) ≤ 14 → (P.holes Y).take 6 = F → False
  w42 : ∀ F ∈ positions 5, ∀ {Y y s}, P.Display Y y s → num L Y = 27 →
    num L (P.SmallIn Y) = 15 → P.holes Y = F → False
  cells : P.ShortExclusions L

theorem CheckedRows.side (l : P.Listing L) (h : P.CheckedRows L) : P.Uniform L := by
  refine ⟨h.b5,?_,?_⟩
  · intro Y y s d yn w u
    have prior := h.b5 d
    rw [d.weight] at prior
    exact h.w41 _ ((positions_iff _ _).mpr (l.allowed (Y:=Y) (by omega) 6 (by omega)))
      d yn w (by omega) u rfl
  · intro Y y s d yn u
    have z := l.holeCount (Y:=Y) (by omega)
    exact h.w42 _ ((positions_iff _ _).mpr (l.allowed (Y:=Y) (by omega) 5 (by omega)))
      d yn u (List.take_of_length_le (by omega)).symm

def Rows41 : Prop := ∀ {α : Type} {P : Packet α} {L : List α},
    P.Listing L → L.length = 41 → P.NoSix → P.Compatible → P.CheckedRows L

theorem no41 (checked : Rows41) (l : P.Listing L) (size : L.length=41)
    (ok : P.NoSix) (ch : P.Compatible) : False := by
  have f := checked l size ok ch
  have g := checked l.rev (by simpa using size) ok.rev ch.rev
  exact balance40 l size ok (f.side l) (g.side l.rev) f.cells g.cells


def induced (P : Packet α) (T : List α) : Packet {x // x ∈ T} where
  lt i j := P.lt i.val j.val
  pos i j k := P.pos i.val j.val k.val
  trans a b := P.trans a b
  asymm a b := P.asymm a b
  tri a b := (P.tri a.val b.val).imp_right (Or.imp_left Subtype.ext)
  packet a b c := P.packet a b c

theorem induced_listing (ord : L.Pairwise P.lt) : (P.induced L).Listing L.attach := by
  refine ⟨?_,List.mem_attach L⟩
  have eq : L.attach.map Subtype.val = L := by
    change L.attach.map (fun i => id i.val) = _
    rw [List.attach_map_val,List.map_id]
  exact (List.pairwise_map (R:=P.lt) (f:=Subtype.val)).mp (eq.symm ▸ ord :
    (L.attach.map Subtype.val).Pairwise P.lt)

theorem induced_turn {a b c : {i // i ∈ L}} (h : (P.induced L).turn s a b c) :
    P.turn s a.val b.val c.val := by cases s <;> exact h

theorem induced_four {a b c d : {i // i ∈ L}} (h : (P.induced L).Four s a b c d) :
    P.Four s a.val b.val c.val d.val :=
  ⟨h.ab,h.bc,h.cd,induced_turn h.abc,induced_turn h.bcd⟩

theorem induced_five {a b c d e : {i // i ∈ L}} (h : (P.induced L).Five s a b c d e) :
    P.Five s a.val b.val c.val d.val e.val :=
  ⟨induced_four h.toFour,h.de,induced_turn h.cde⟩

theorem NoSix.induced (no : P.NoSix) (T : List α) : (P.induced T).NoSix := by
  intro s a b c d e f h
  exact no (s:=s) (f:=f.val) ⟨induced_five h.toFive,h.ef,induced_turn h.def'⟩

theorem Compatible.induced (h : P.Compatible) (T : List α) : (P.induced T).Compatible :=
  fun u v => h (induced_five u) (induced_four v)

theorem balancedLimit (checked : Rows41) (l : P.Listing L)
    (ok : P.NoSix) (ch : P.Compatible) : L.length ≤ 40 := by
  by_cases k : 41 ≤ L.length
  · have sub := induced_listing (P:=P) (l.sorted.sublist (List.take_sublist 41 L))
    exact False.elim (no41 checked sub
      (by rw [List.length_attach,List.length_take,Nat.min_eq_left k]) (ok.induced _) (ch.induced _))
  · omega


/-- The earlier geometric argument supplies this data for an n-point avoider.
    The order has already been changed. The names in `special` are the at most eleven points that
    meet all six-cups. They can occur at any cup position. -/
structure Transfer (P : Packet α) (L : List α) (special : α → Prop) (n : Nat) : Prop where
  listed : P.Listing L
  retained : n ≤ 3 + 1 + L.length
  ends : P.Compatible
  noCap : ∀ {a b c d e f}, P.Six false a b c d e f → False
  hits : ∀ {a b c d e f}, P.Six true a b c d e f →
    special a ∨ special b ∨ special c ∨ special d ∨ special e ∨ special f
  cost : num L special ≤ 11

theorem Transfer.avoid {n : Nat} {special : α → Prop} (q : P.Transfer L special n)
    (checked : Rows41) : n ≤ 55 := by
  let K := names L (fun x => ¬special x)
  have sub : K.Pairwise P.lt := q.listed.sorted.sublist List.filter_sublist
  have safe (a : {x // x ∈ K}) : ¬special a.val := (member.mp a.property).2
  have no : (P.induced K).NoSix := by
    intro s a b c d e f h
    have outer : P.Six s a.val b.val c.val d.val e.val f.val :=
      ⟨induced_five h.toFive,h.ef,induced_turn h.def'⟩
    cases s with
    | false => exact q.noCap outer
    | true =>
      rcases q.hits outer with t|t|t|t|t|t
      · exact safe a t
      · exact safe b t
      · exact safe c t
      · exact safe d t
      · exact safe e t
      · exact safe f t
  have b := balancedLimit checked (induced_listing sub) no (Compatible.induced q.ends K)
  rw [List.length_attach] at b
  change num L (fun x => ¬special x) ≤ 40 at b
  have c := q.cost
  have d := q.retained
  have e := complement L special
  omega

theorem noAvoider56 {special : α → Prop} (checked : Rows41)
    (q : P.Transfer L special 56) : False := by
  have := q.avoid checked
  omega

end Heptagon.Packet
end


#print axioms Heptagon.Packet.positions_iff
#print axioms Heptagon.Packet.balancedLimit
#print axioms Heptagon.Packet.noAvoider56
#eval (Heptagon.Packet.positions 6).length
#eval (Heptagon.Packet.positions 5).length
