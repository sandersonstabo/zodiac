import Zodiac.Pruning.Completion
import Zodiac.Multiplicity.Letters

namespace Zodiac.Pruning

open Rotation Turns Partial

def style (c : Char) : Fin 4 :=
  if c = 'C' then 0 else if c = '9' then 1 else if c = 'O' then 2 else 3

def fresh (w : Schedule) (s : Word) (g : Fin 4 → Char) :=
  Function.Injective g ∧ ∀ j, g j ∈ alphabet ∧ ∀ c ∈ s, w.key c ≠ g j

theorem chooseAvoiding {w : Schedule} {s ban : Word} (len : ban.length ≤ 22)
    (cover : ∀ c ∈ s, w.key c ∈ ban) : ∃ g, fresh w s g := by
  let spare := (Multiplicity.unused ban).take 4
  have four : spare.length = 4 := by
    have enough := Multiplicity.left ban
    rw [List.length_take]
    omega
  let g : Fin 4 → Char := fun i => spare[i.val]'(by omega)
  refine ⟨g,?_,?_⟩
  · have nd : spare.Nodup := Multiplicity.distinct _ _
    intro i j eq
    apply Fin.ext
    exact nd.getElem_inj.mp eq
  intro j
  have here : g j ∈ spare := List.getElem_mem _
  obtain ⟨upper,gone⟩ := Multiplicity.outside here
  exact ⟨upper,fun c hc e => gone (e ▸ cover c hc)⟩

theorem choose {w : Schedule} {s : Word} (hs : Assigned w s) (len : w.deck.length ≤ 22) :
    ∃ g, fresh w s g :=
  chooseAvoiding (ban:=w.deck.map w.key) (by simpa using len)
    (fun c hc => List.mem_map.mpr ⟨c,hs.2.2.2.2.1 hc,rfl⟩)

def whole := z32.eraseDups

def remain (s : Word) (c : Char) := !s.contains c

def expand (w : Schedule) (s : Word) (g : Fin 4 → Char) : Schedule :=
  ⟨fun c => if c ∈ s then w.key c else g (style c),w.deck ++ whole.filter (remain s)⟩

theorem agreed (w : Schedule) (s : Word) (g : Fin 4 → Char) :
    ∀ c ∈ s, (expand w s g).key c = w.key c := fun _ mem => ite_eq_left mem

theorem covered {w : Schedule} {s : Word} {g : Fin 4 → Char} (hs : Assigned w s) (ok : fresh w s g) :
    CoversAll (expand w s g) := by
  obtain ⟨before,after,nd,inside,all,upper⟩ := hs
  refine ⟨List.nodup_append.mpr ⟨nd,?_,?_⟩,?_,?_,?_⟩
  · exact List.Nodup.sublist List.filter_sublist (by decide +kernel : whole.Nodup)
  · intro a ha b hb same
    subst b
    have off := (List.mem_filter.mp hb).2
    simp [remain,inside ha] at off
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact after (inside h)
    exact List.mem_append_right _ (List.mem_eraseDups.mp (List.mem_filter.mp h).1)
  · intro a ha
    by_cases here : a ∈ s
    · exact List.mem_append_left _ (all here)
    have later := (List.mem_append.mp ha).resolve_left (fun x => here (before x))
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_eraseDups.mpr later,by simp [remain,here]⟩)
  intro a _
  simp only [expand]
  split
  · exact upper _ (by assumption)
  exact (ok.2 _).1

end Zodiac.Pruning
