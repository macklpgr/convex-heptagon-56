/- Lean 4.37.1, import of Reduction56.lean.
   1. `Rows41` follows from the same statements for ONE sign only (`CupRows41`): the chain after y is a five-cup, and the first list of
      middle points has no five-cap. The formulas term44 and twosided speak about this sign only. The exchange of all signs is done here.
   2. `Rows41` is equivalent to: no order with 41 points exists. So as one proposition it is as strong as the bound 40.
   3. `Transfer` can be satisfied (n = 4), so it is not contradictory by a slip. -/
import Reduction56
set_option autoImplicit false
open Classical
namespace Heptagon.Packet
open Heptagon.Forty
variable {α : Type} {P : Packet α} {L K U Z M N : List α} {Y : α → Prop} {s : Bool} {x y a b c d e f : α}

theorem Row.neg {A B C D : Prop} (r : Row A B C D) : Row (¬A) (¬B) (¬C) (¬D) :=
  ⟨r.nac, r.nad, r.nbd,
   fun p q => fun nb => nb (r.ac (not_not.mp p) (not_not.mp q)),
   fun p q => ⟨fun n => n (r.ad (not_not.mp p) (not_not.mp q)).1, fun n => n (r.ad (not_not.mp p) (not_not.mp q)).2⟩,
   fun p q => fun nc => nc (r.bd (not_not.mp p) (not_not.mp q))⟩

def neg (P : Packet α) : Packet α where
  lt := P.lt
  pos a b c := ¬P.pos a b c
  trans := P.trans
  asymm := P.asymm
  tri := P.tri
  packet h k m := Row.neg (P.packet h k m)

theorem neg_rev : P.neg.rev = P.rev.neg := rfl

theorem turn_neg : P.neg.turn s a b c ↔ P.turn (!s) a b c := by
  cases s
  · exact not_not
  · exact Iff.rfl
theorem four_neg : P.neg.Four s a b c d ↔ P.Four (!s) a b c d :=
  ⟨fun r => ⟨r.ab,r.bc,r.cd,turn_neg.mp r.abc,turn_neg.mp r.bcd⟩, fun r => ⟨r.ab,r.bc,r.cd,turn_neg.mpr r.abc,turn_neg.mpr r.bcd⟩⟩
theorem five_neg : P.neg.Five s a b c d e ↔ P.Five (!s) a b c d e :=
  ⟨fun r => ⟨four_neg.mp r.toFour,r.de,turn_neg.mp r.cde⟩, fun r => ⟨four_neg.mpr r.toFour,r.de,turn_neg.mpr r.cde⟩⟩
theorem six_neg : P.neg.Six s a b c d e f ↔ P.Six (!s) a b c d e f :=
  ⟨fun r => ⟨five_neg.mp r.toFive,r.ef,turn_neg.mp r.def'⟩, fun r => ⟨five_neg.mpr r.toFive,r.ef,turn_neg.mpr r.def'⟩⟩
theorem ends_neg : P.neg.EndsIn Y s x ↔ P.EndsIn Y (!s) x :=
  ⟨fun ⟨a,b,c,d,r,q⟩ => ⟨a,b,c,d,five_neg.mp r,q⟩, fun ⟨a,b,c,d,r,q⟩ => ⟨a,b,c,d,five_neg.mpr r,q⟩⟩
theorem begins_neg : P.neg.Begins s x ↔ P.Begins (!s) x :=
  ⟨fun ⟨a,b,c,d,r⟩ => ⟨a,b,c,d,five_neg.mp r⟩, fun ⟨a,b,c,d,r⟩ => ⟨a,b,c,d,five_neg.mpr r⟩⟩
theorem small_neg : P.neg.SmallIn Y = P.SmallIn Y := by
  funext x
  apply propext
  refine and_congr_right fun _ => not_congr ⟨fun ⟨t,h⟩ => ⟨!t,ends_neg.mp h⟩, fun ⟨t,h⟩ => ⟨!t,ends_neg.mpr (by simpa using h)⟩⟩
theorem noSix_neg (h : P.NoSix) : P.neg.NoSix := fun r => h (six_neg.mp r)
theorem compatible_neg (h : P.Compatible) : P.neg.Compatible := fun r q => h (five_neg.mp r) (four_neg.mp q)
theorem listing_neg (h : P.Listing L) : P.neg.Listing L := ⟨h.sorted,h.full⟩
theorem display_neg (h : P.Display Y y false) : P.neg.Display Y y true :=
  ⟨h.terminal, begins_neg.mpr h.tail, h.last, fun x yx p q => h.noDouble x yx (ends_neg.mp q) (ends_neg.mp p)⟩
theorem tag_neg (h : P.TagRules K U M s) : P.neg.TagRules K U M (!s) := by
  refine ⟨fun x m t => h.noFive x m ?_, fun a b c d r => h.noFour a b c d ?_⟩
  · simpa using ends_neg.mp t
  · simpa using four_neg.mp r
theorem type_neg (h : P.TypeRules L U Z M N false) : P.neg.TypeRules L U Z M N true :=
  ⟨h.unique,h.inside,h.first,h.last,fun x m t r => h.left x m _ (ends_neg.mp r),
   fun x m t r => h.right x m _ (ends_neg (P:=P.rev).mp r),tag_neg h.plus,tag_neg (P:=P.rev) h.plusRev,tag_neg h.minus,tag_neg (P:=P.rev) h.minusRev⟩

/-- What the formulas say: the sign of the chain after y is +, and the first list of middle points avoids five-caps. -/
structure CupRows (P : Packet α) (L : List α) : Prop where
  b5 : ∀ {Y y}, P.Display Y y true → num L Y + num L (P.SmallIn Y) ≤ max 42 (num L (P.SmallIn Y) + 26)
  w41 : ∀ F ∈ positions 6, ∀ {Y y}, P.Display Y y true → 27 ≤ num L Y →
    41 ≤ num L Y + num L (P.SmallIn Y) → num L (P.SmallIn Y) ≤ 14 → (P.holes Y).take 6 = F → False
  w42 : ∀ F ∈ positions 5, ∀ {Y y}, P.Display Y y true → num L Y = 27 → num L (P.SmallIn Y) = 15 → P.holes Y = F → False
  cells : ∀ {U Z M N : List α}, Cell U.length Z.length M.length N.length → P.TypeRules L U Z M N true → False
def CupRows41 : Prop := ∀ {α : Type} {P : Packet α} {L : List α}, P.Listing L → L.length = 41 → P.NoSix → P.Compatible → P.CupRows L

theorem rows_of_cup (h : CupRows41) : Rows41 := by
  intro α P L l size ok ch
  have p := h l size ok ch
  have q := h (listing_neg l) size (noSix_neg ok) (compatible_neg ch)
  have b5 : ∀ {Y y s}, P.Display Y y s → num L Y + num L (P.SmallIn Y) ≤ max 42 (num L (P.SmallIn Y) + 26) := by
    intro Y y s D
    cases s
    · simpa only [small_neg] using q.b5 (display_neg D)
    · exact p.b5 D
  refine ⟨fun D => by rw [D.weight]; exact b5 D,?_,?_,?_⟩
  · intro F mF Y y s D big w _ u hF
    cases s
    · exact q.w41 _ ((positions_iff _ _).mpr ((listing_neg l).allowed (Y:=Y) (by omega) 6 (by rw [small_neg]; omega))) (display_neg D) big
        (by rw [small_neg]; exact w) (by rw [small_neg]; exact u) rfl
    · exact p.w41 F mF D big w u hF
  · intro F mF Y y s D big u hF
    cases s
    · have z := (listing_neg l).holeCount (Y:=Y) (by omega)
      rw [small_neg] at z
      exact q.w42 _ ((positions_iff _ _).mpr ((listing_neg l).allowed (Y:=Y) (by omega) 5 (by rw [small_neg]; omega))) (display_neg D) big
        (by rw [small_neg]; exact u) (List.take_of_length_le (by omega)).symm
    · exact p.w42 F mF D big u hF
  · intro U Z M N s ce t
    cases s
    · exact q.cells ce (type_neg t)
    · exact p.cells ce t

theorem rows_iff_no41 : Rows41 ↔
    ∀ {α : Type} {P : Packet α} {L : List α}, P.Listing L → L.length = 41 → P.NoSix → P.Compatible → False :=
  ⟨fun h _ _ _ l size ok ch => no41 h l size ok ch, fun h _ _ _ l size ok ch => (h l size ok ch).elim⟩

theorem noAvoider56_of_cup {special : α → Prop} (h : CupRows41) (q : P.Transfer L special 56) : False := noAvoider56 (rows_of_cup h) q

example : ∃ (α : Type) (P : Packet α) (L : List α) (special : α → Prop), P.Transfer L special 4 :=
  ⟨Empty,⟨fun _ _ => False,fun _ _ _ => False,fun h => h.elim,fun h => h.elim,fun a => a.elim,fun h => h.elim⟩,[],fun _ => True,
   ⟨⟨List.Pairwise.nil,fun a => a.elim⟩,by decide,fun {_ a} => a.elim,fun {a} => a.elim,fun {a} => a.elim,by simp [num,names]⟩⟩
end Heptagon.Packet
#print axioms Heptagon.Packet.rows_of_cup
#print axioms Heptagon.Packet.rows_iff_no41
#print axioms Heptagon.Packet.noAvoider56_of_cup
