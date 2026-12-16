import Zodiac.Forward.Ending
import Zodiac.Forward.Cuts

namespace Zodiac.Forward

open Rotation Runs Counting Window Inverse Terms
open Grammar (Expr choices term)

set_option maxRecDepth 8192
set_option maxHeartbeats 94000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend : Bool} {u v w x y z : Word} {i j n : Nat} {a b : Char}
variable {q p : Expr} {d : String}

abbrev LastPart := Nat × Bool × Word
def bases : List LastPart := [
  (12,false,"RA IAN".toList),(15,false,"RADI N".toList),(16,false,"RAD AN".toList),
  (16,false,"RADI AN".toList),(9,true,"RAD ANS".toList),(14,true,"R DIANS".toList),
  (14,true,"RA DIANS".toList),(16,true,"RADI NS".toList)]

theorem noSide : ∀ j ∈ leftEnd, ∀ b ∈ [true,false],
    let t := (ending false b).tail
    t.length ≤ j → j-t.length ∉ locations false t := by decide +kernel

theorem certify : ∀ j ∈ leftEnd, ∀ b ∈ [true,false], ∀ m ∈ edits (ending false b),
    m.length ≤ j → testMask m (j-m.length) → (j,b,m) ∈ bases := by decide +kernel

theorem lowerLocated (s : simultaneous pad extend x y) (h : Terms.position y u i) :
    i ∈ locations false u :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (by have := h.1; omega),decide_eq_true ⟨h.1,Grammar.lowerBand s h⟩⟩

theorem flagList (b : Bool) : b ∈ [true,false] := by cases b <;> decide +kernel

theorem earlier (s : simultaneous pad extend x y) (h : Terms.position y u i)
    (e : Near (front q) u) (m : i+u.length ∈ leftEnd) :
    ∃ w a, u = q.1.toList ++ fill w a ∧ (i+u.length,q.2,w) ∈ bases := by
  rw [firstForm] at e
  have inv : ¬ ∃ r, u = r ++ (ending false q.2).tail ∧ q.1.toList.length ≤ r.length := by
    rintro ⟨r,rfl,_⟩
    have f := lowerLocated s (splitPos h).2
    refine noSide _ m _ (flagList q.2) ?_ ?_ <;> simp only [List.length_append] <;> try omega
    simpa [← Nat.add_assoc] using f
  obtain ⟨w,mw,c,rfl⟩ := decompose e inv
  have test := (validMask s (splitPos h).2).2
  refine ⟨w,c,rfl,certify _ m _ (flagList _) _ mw ?_ ?_⟩
  · simp only [List.length_append,fill,List.length_map]
    omega
  simpa [fill,← Nat.add_assoc] using test

abbrev First := Nat × Expr × Word

def corrections : List First := [
  (14,("FIVE",true),"R DIANS".toList),(14,("SIX",true),"RA DIANS".toList),
  (14,("TWO",true),"RA DIANS".toList),(14,("ZERO",true),"RA DIANS".toList),
  (16,("A",false),"RAD AN".toList),(16,("HALF",false),"RAD AN".toList),
  (16,("TWO",true),"RADI NS".toList),(16,("ZERO",true),"RADI NS".toList)]

theorem checkStart : ∀ t ∈ bases, ∀ q ∈ choices "A",
    q.2 = t.2.1 → q.1.length + t.2.2.length ≤ t.1 →
    tests false q.1.toList (t.1-(q.1.length + t.2.2.length)) →
    (t.1,q,t.2.2) ∈ corrections := by decide +kernel

theorem completeFirst (s : simultaneous pad extend x y) (h : Terms.position y u i)
    (e : Near (front q) u) (m : i+u.length ∈ leftEnd) (hq : q ∈ choices "A") :
    ∃ w a, u = q.1.toList ++ fill w a ∧ (i+u.length,q,w) ∈ corrections := by
  obtain ⟨w,a,rfl,mw⟩ := earlier s h e m
  refine ⟨w,a,rfl,checkStart _ mw q hq rfl ?_ ?_⟩ <;>
    simp only [fill,List.length_append,List.length_map,String.length_toList,Nat.add_sub_cancel]
  · omega
  exact Grammar.lowerBand s (splitPos h).1

end Zodiac.Forward
