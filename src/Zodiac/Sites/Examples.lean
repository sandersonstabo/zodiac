import Zodiac.Sites.Witness

namespace Zodiac.Sites

def substitutions : List Witness :=
  [⟨0,"BIFERARGREFBG",(12,19)⟩,
   ⟨1,"BARCFGFDFRRBD",(8,1)⟩,
   ⟨2,"BFGBDIDRDIGBR",(10,17)⟩,
   ⟨3,"BRFNGAGIGSFBI",(16,10)⟩,
   ⟨4,"IIDCBFBGBDDIG",(6,27)⟩,
   ⟨5,"NEBRFGFCFIBNC",(15,8)⟩,
   ⟨6,"BASFGCGJGSSBJ",(15,3)⟩,
   ⟨7,"NIBNFGFCFNBNC",(24,8)⟩,
   ⟨8,"CBFEGAGHGIFCH",(14,7)⟩,
   ⟨9,"SSECBHBFBEESF",(21,4)⟩,
   ⟨10,"HEBIFHFGFGBHG",(1,11)⟩,
   ⟨11,"ONTHEDEFEATOF",(14,2)⟩,
   ⟨12,"BASSFGFJFKSBJ",(23,1)⟩]

def deletions : List Witness :=
  [⟨0,"BIFERARGREFBG",(13,19)⟩,
   ⟨1,"RBFAGBGDGAFRD",(9,1)⟩,
   ⟨2,"IIBCFCFAFABIA",(7,27)⟩,
   ⟨3,"DBFGJEJAJAFDA",(7,1)⟩,
   ⟨4,"ABFGJIJDJRFAD",(8,15)⟩,
   ⟨5,"NEBRFGFCFIBNC",(15,8)⟩,
   ⟨6,"RRDDBSBFBGDRF",(27,11)⟩,
   ⟨7,"NIBNFGFCFNBNC",(24,9)⟩,
   ⟨8,"CBFEGAGHGIFCH",(14,8)⟩,
   ⟨9,"HIBBFBFEFNBHE",(12,7)⟩,
   ⟨10,"CBFRGIGEGNFCE",(12,7)⟩,
   ⟨11,"ONTHEDEFEATOF",(14,1)⟩,
   ⟨12,"BASSFGFJFKSBJ",(23,1)⟩]

def exhibits : Edit → List Witness
  | .replace => substitutions
  | .omit => deletions

set_option maxRecDepth 12000
set_option maxHeartbeats 80000000

theorem first : substitutions.all (tested .replace) := by decide +kernel

theorem second : deletions.all (tested .omit) := by decide +kernel

theorem listed (op : Edit) : (exhibits op).map Witness.site = List.range 13 := by
  cases op <;> decide +kernel

theorem verified (op : Edit) : (exhibits op).all (tested op) := by
  cases op
  · exact first
  exact second

theorem examples (op : Edit) (i : Nat) (hi : i < 13) :
    ∃ k, Required k op i ∧ (i ∈ forced op ∨ value i ∉ "AN0M".toList.map k) := by
  have found : i ∈ (exhibits op).map Witness.site := (listed op).symm ▸ List.mem_range.mpr hi
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp found
  exact ⟨_,(witness (List.all_eq_true.mp (verified op) x mem)).2⟩

theorem defeat : Defeat := by
  have a := witness (List.all_eq_true.mp first ⟨11,"ONTHEDEFEATOF",(14,2)⟩ (by decide +kernel))
  have b := witness (List.all_eq_true.mp second ⟨11,"ONTHEDEFEATOF",(14,1)⟩ (by decide +kernel))
  exact ⟨_,a.1,a.2.1,b.2.1⟩

end Zodiac.Sites
