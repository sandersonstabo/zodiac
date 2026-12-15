import Zodiac.Rotation.Statements

namespace Zodiac.Catalog

open Rotation

def frame := "AENz0KM[CO".toList
def outside := "9J|#kf8?RTGX6FDVj%HLPW".toList
def glyphs := frame ++ outside

def cycles := ["0","NM","AM[","NK[","NzK","AEzK[","[f8?Ok",
    "EzK[f8?RTGX6FDVj%H","zK[f8?RTGX6FDVj%HL","K[f8?RTGX6FDVj%HLPW",
    "J|#kf8?RTGX6FDVj%HEzK","J|#kf8?RTGX6FDVj%HLzK","[f8?RTGX6FDVj%HC9J|#k",
    "KJ|#kf8?RTGX6FDVj%HLPW","ELPW9J|#kf8?RTGX6FDVj%H","EzPW9J|#kf8?RTGX6FDVj%H",
    "[f8?RTGX6FDVj%HLPW9J|#k","zPW9J|#kf8?RTGX6FDVj%HL"].map String.toList

def internal := ["0C","0K","0M","0O","0[","A0","AC","AN","AO","CO","E0","EC","EM","EN",
    "EO","KC","KM","KO","MC","MO","N0","NC","NO","z0","zC","zM","zO"].map String.toList

def pairs := internal ++
    ("AN0M".toList.flatMap fun k => outside.map fun s => [k,s]) ++
    [['K','9']] ++ "LPW".toList.map (fun c => ['C',c]) ++
    "9J|#RTGX6FDVj%HLPW".toList.map (fun c => ['O',c])

def forward := ["EKL","EKP","EKW","E[9","E[L","E[P","E[W","EzL","[NM","[Nz",
    "zKP","zKW","z[9","z[P","z[W"].map String.toList

def backward := "EKz".toList.flatMap fun a => "#Jk|".toList.map fun b => ['[',a,b]

def triples := forward ++ backward
def forbidden := pairs ++ triples

def Allowed (s : Word) := Common (retain s z13) (retain s z32)
def Clear (s : Word) := ∀ e ∈ forbidden, ¬e ⊆ s
def Inside (s : Word) := ∃ c ∈ cycles, s ⊆ c

def Classification : Prop :=
  pairs.length = 137 ∧ triples.length = 27 ∧ cycles.length = 18 ∧
  ∀ s ⊆ glyphs, (Allowed s ↔ Clear s) ∧ (Allowed s ↔ Inside s)

def Facets : Prop :=
  cycles.Nodup ∧ (∀ c ∈ cycles, c.Nodup ∧ c ⊆ glyphs ∧ Allowed c ∧
    ∀ d ⊆ glyphs, Allowed d → c ⊆ d → d ⊆ c)

def Minimal : Prop :=
  forbidden.Nodup ∧ ∀ e ∈ forbidden, e.Nodup ∧ e ⊆ glyphs ∧ ¬Allowed e ∧
    ∀ s ⊆ e, ¬e ⊆ s → Allowed s

def Splits (t : Word) := ∀ s ⊆ glyphs,
  Allowed (retain t s) → (∀ i ∈ s, Allowed (i :: retain t s)) → Allowed s

def Least : Prop :=
  frame.length = 10 ∧ frame.Nodup ∧ Splits frame ∧
  ∀ s : Word, Splits s → frame ⊆ s ∨ 12 ≤ s.length

end Zodiac.Catalog
