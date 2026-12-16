import Zodiac.Attestation.Chart

namespace Zodiac.Attestation

open Rotation Runs Window Inverse
open Conjunction (short matchesKey)
open Forward (Near edits clean)

set_option maxRecDepth 32768
set_option maxHeartbeats 84000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {pad extend two : Bool} {p q u v w x y z : Word} {i j n : Nat} {a b c : Char}
variable {form : Option Char} {ws : List Word}

theorem skipping (two : Bool) (q : Word) (i : Nat) :
    pick (chart two (p ++ q)) p.length i = pick (chart two q) 0 i := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [List.cons_append,chart,List.length_cons]
    exact ih

theorem pieces (two : Bool) (p : Word) (c : Char) (i : Nat) (cap : i ≤ 1) :
    pick (chart two (c::p)) 0 i = join two (c::p) (chart two p) i := by
  have split : i = 0 ∨ i = 1 := by omega
  rcases split with rfl|rfl <;> rfl

theorem complete (nd : (signs.map k).Nodup) (f : covers two k) (s : safe p)
    (limit : i ≤ 1) (shorts : (ws.filter little).length ≤ i)
    (m : ws ⊆ lexicon) (e : ws.flatten = p.map (extra k b)) :
    ws ∈ pick (chart two p) 0 i := by
  induction ws generalizing i p with
  | nil =>
    have empty : p = [] := List.map_eq_nil_iff.mp e.symm
    subst p
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl|rfl <;> exact List.mem_cons_self
  | cons w ws ih =>
    obtain ⟨hw,t⟩ := List.cons_subset.mp m
    rw [List.flatten_cons] at e
    obtain ⟨r,q,eq,a,g⟩ := List.map_eq_append_iff.mp e.symm
    have sr : safe r := fun _ l => s _ (eq ▸ List.mem_append_left _ l)
    have sq : safe q := fun _ l => s _ (eq ▸ List.mem_append_right _ l)
    have size : r.length = w.length := by rw [← a,List.length_map]
    have cap : quota w + (ws.filter little).length ≤ i := by
      unfold quota
      rw [List.filter_cons] at shorts
      cases hv : little w <;> simp only [hv,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at shorts ⊢ <;> omega
    have good : w ∈ words two p :=
      List.mem_filter.mpr ⟨hw,by rw [eq,← a]; exact goodPrefix nd f sr _ _⟩
    have keep : accepts two p (w::ws).flatten = true := by
      rw [List.flatten_cons,e]
      simpa only [List.append_nil] using goodPrefix nd f s b []
    have rest := ih sq (i:=i-quota w) (by omega) (by omega) t g.symm
    subst p
    cases r with
    | nil =>
      have ne := nonemptyWords w hw
      simp at size
      omega
    | cons c r =>
      rw [List.length_cons] at size
      rw [List.cons_append,pieces _ _ _ _ limit,join]
      refine List.mem_flatMap.mpr ⟨w,good,?_⟩
      simp only [ite_eq_left (show quota w ≤ i by omega),← size,Nat.add_sub_cancel,skipping]
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ws,rest,rfl⟩,keep⟩

theorem picked (h : present pad extend form ws x) (m : form ∈ Conjunction.menu pad) :
    ∃ k, matchesKey pad extend form k ∧ z13.map k = x ∧
    ∃ p ∈ edits z13, ws ∈ parse form.isSome p ∧ ∃ b, ws.flatten = p.map (extra k b) := by
  obtain ⟨short,⟨sup,num⟩,near⟩ := h
  obtain ⟨k,h,rfl⟩ := (Conjunction.criterion _ _ _ m _).mp short
  obtain ⟨p,mem,b,eq⟩ := lift near rfl (by unfold clean; decide +kernel)
  refine ⟨k,h,rfl,p,mem,?_,b,eq⟩
  exact complete h.1.2.1 (covered m h) (safeMasks p mem) (by omega) num sup eq

end Zodiac.Attestation
