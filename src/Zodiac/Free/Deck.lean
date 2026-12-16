import Zodiac.Free.Lap
import Zodiac.Only.Closest
import Zodiac.Free.Statements

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns

def front := "J|#Ok[AMf8?".toList
def back := "RTGX6FDVj%H".toList
def ending := "ELzPW".toList
def core := front ++ back
def pack := ['C','9'] ++ core ++ ending ++ ['K','N','0']
def deck (delay : Bool) := if delay then pack.filter (· != 'k') ++ ['k'] else pack
def schedule (k : Key Char) : Schedule := ⟨k,deck (k 'k' == 'S')⟩

theorem order (b : Bool) : (deck b).Nodup ∧ deck b ⊆ stock ∧ stock ⊆ deck b := by
  cases b <;> decide +kernel

theorem covers {k : Key Char} {r : Nat} (h : conforms k r) : CoversAll (schedule k) :=
  let info := order (k 'k' == 'S')
  ⟨info.1,info.2.1,info.2.2,h.2.1⟩

theorem fixed {k : Key Char} {r : Nat} (h : conforms k r) :
    Matches k (Only.form 'I') ∧ Matches k (pins (r,9)) :=
  ⟨fun q hq => h.2.2.1 q (List.mem_append_left _ hq),
    fun q hq => h.2.2.1 q (List.mem_append_right _ hq)⟩

theorem signO {k : Key Char} {r : Nat} (h : conforms k r) : k 'O' = 'S' :=
  (fixed h).2 ('O','S') (List.mem_append_right _ (by change ('O','S') ∈ (z32.drop 8).zip "INCHES".toList; decide +kernel))

theorem ordinaryWheel (k : Key Char) {a : Char} (ha : a ∉ restricted) :
    wheel (schedule k) a = project k a pack := by
  have notS : 'S' ≠ a := by intro e; subst a; exact ha (by decide +kernel)
  change project k a (deck (k 'k' == 'S')) = _
  by_cases moved : k 'k' = 'S'
  · unfold deck project
    simp only [moved,beq_self_eq_true,ite_true,List.filter_append,List.filter_filter,
      List.filter_cons,List.filter_nil,notS,decide_false,Bool.false_eq_true,ite_false,List.append_nil]
    apply List.filter_congr
    intro c _
    by_cases eq : c = 'k'
    · simp [eq,moved,notS]
    simp [eq]
  simp [deck,moved]

theorem singles {k : Key Char} {r : Nat} (h : conforms k r)
    {a : Char} (ha : a ∉ restricted) : skips (schedule k) a z13 = 0 := by
  obtain ⟨j,e,n,z,o,t,m,y⟩ := Only.keys (fixed h).1
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  have i : 'I' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  have d : 'N' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  have u : 'O' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  have v : 'M' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  change (gaps _ (project k a z13)).sum = 0
  by_cases ca : 'A' = a
  · subst a
    simp [project,printed,j,e,n,z,o,t,m,y,gaps]
  by_cases ct : 'T' = a
  · subst a
    simp [project,printed,j,e,n,z,o,t,m,y,gaps]
  by_cases cy : 'Y' = a
  · subst a
    simp [project,printed,j,e,n,z,o,t,m,y,gaps]
  simp [project,printed,j,e,n,z,o,t,m,y,i,d,u,v,ca,ct,cy,gaps]

end Zodiac.Free
