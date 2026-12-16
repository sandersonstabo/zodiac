import Zodiac.Grammar.Statements

namespace Zodiac.Grammar

open Rotation Runs Counting Window Inverse Terms

set_option maxRecDepth 8192
set_option maxHeartbeats 44000000
set_option synthInstance.maxSize 2048

variable {k l : Key Char} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {m : Shape} {q : Expr} {o : Option String} {s : String} {d : Bool}

def verified (pad : Bool) (y : Word) :=
  let a := atPos y 30
  let k := fromY y a
  copiesAgree y ∧ y ⊆ Partial.alphabet ∧ a ∈ Partial.alphabet ∧
  (signs.map k).Nodup ∧ atPos y 8 = atPos y 0 ∧
  cycles (small pad) y ∧ cycles (large pad) y ∧
  ∀ b ∈ (distinctSigns.map k).eraseDups, (distinctSigns.map k).count b ≤ sharedSize pad b

instance (pad : Bool) (y : Word) : Decidable (verified pad y) := by
  unfold verified copiesAgree cycles
  infer_instance

theorem valid (h : verified pad y) : signature pad extend y (atPos y 30) := by
  obtain ⟨cy,alpha,real,nd,eq,c,g,cap⟩ := h
  refine ⟨cy,alpha,real,nd,eq,fun _ => rfl,c,g,?_⟩
  intro b
  by_cases mem : b ∈ distinctSigns.map (fromY y (atPos y 30))
  · exact cap b (List.mem_eraseDups.mpr mem)
  rw [List.count_eq_zero_of_not_mem mem]
  exact Nat.zero_le _

def accepts (pad : Bool) (row : Case × String) :=
  let m := row.1.1
  let y := row.2.toList
  fitting m ∧ present m y ∧ linkage m y row.1.2 ∧ verified pad y

instance (m : Shape) (y : Word) (o : Option String) : Decidable (linkage m y o) := by
  cases o
  · unfold linkage
    infer_instance
  unfold linkage connects Terms.position
  infer_instance

instance (pad : Bool) (row : Case × String) : Decidable (accepts pad row) := by
  unfold accepts fitting present Terms.position
  infer_instance

theorem attained {c : Case} (h : accepts pad (c,s)) : found pad extend c := by
  obtain ⟨fit,a,g,v⟩ := h
  exact ⟨_,s.toList,⟨(Inverse.decode ..).mpr ⟨_,valid v,rfl⟩,fit,a⟩,g⟩

def records (pad : Bool) (examples : List String) := (results pad).zip examples

def attest (pad : Bool) (examples : List String) :=
  (records pad examples).map Prod.fst = results pad ∧ ∀ row ∈ records pad examples, accepts pad row

instance (pad : Bool) (examples : List String) : Decidable (attest pad examples) := by
  unfold attest
  infer_instance

theorem supply {l : List String} {c : Case} (h : attest pad l) (mem : c ∈ results pad) :
    found pad extend c := by
  rw [← h.1] at mem
  obtain ⟨⟨_,_⟩,hr,rfl⟩ := List.mem_map.mp mem
  exact attained (h.2 _ hr)

end Zodiac.Grammar
