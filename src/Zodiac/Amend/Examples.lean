import Zodiac.Amend.Place

namespace Zodiac.Amend

open Rotation Runs Counting Window Inverse Terms Projection
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 58000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}
variable {side : Bool} {b : Char} {l : Key Char}

namespace Form

variable {u : Form} {q d : Char} {i₁ i₂ : Nat} {hasH : Bool}

def secondLany0 : Form := ⟨'L',"EEE","IHES","TTORADIANSO",false⟩

theorem secondLany0Checked : secondLany0.free 'L' 0 false := by decide +kernel

def secondOany0 : Form := ⟨'O',"OEE","IHES","ETTRADIANSL",false⟩

theorem secondOany0Checked : secondOany0.free 'O' 0 false := by decide +kernel

def secondSany0 : Form := ⟨'S',"EEE","IHES","TTOOLRADIAN",false⟩

theorem secondSany0Checked : secondSany0.free 'S' 0 false := by decide +kernel

def earlyLany0 : Form := ⟨'L',"EEE","IESN","TTORADIANSO",false⟩

theorem earlyLany0Checked : earlyLany0.free 'L' 0 true := by decide +kernel

def earlyOany0 : Form := ⟨'O',"OEE","IESN","ETTRADIANSL",false⟩

theorem earlyOany0Checked : earlyOany0.free 'O' 0 true := by decide +kernel

def earlySany0 : Form := ⟨'S',"EEE","IESN","TTOOLRADIAN",false⟩

theorem earlySany0Checked : earlySany0.free 'S' 0 true := by decide +kernel

def lateLany0 : Form := ⟨'L',"EEE","TOOS","ETRADIANSIN",false⟩

theorem lateLany0Checked : lateLany0.free 'L' 0 true := by decide +kernel

def lateOany0 : Form := ⟨'O',"OEE","TTLS","EERADIANSIN",false⟩

theorem lateOany0Checked : lateOany0.free 'O' 0 true := by decide +kernel

def missingLany0 : Form := ⟨'L',"EET","OOIN","EESRADIANST",false⟩

theorem missingLany0Checked : missingLany0.free 'L' 0 true := by decide +kernel

def missingOany0 : Form := ⟨'O',"OEE","TLIN","EESRADIANST",false⟩

theorem missingOany0Checked : missingOany0.free 'O' 0 true := by decide +kernel

def missingSany0 : Form := ⟨'S',"EET","OLIN","EESTORADIAN",false⟩

theorem missingSany0Checked : missingSany0.free 'S' 0 true := by decide +kernel

def thirdLO1 : Form := ⟨'L',"EEE","OOIN","HESRADIANST",false⟩

theorem thirdLO1Checked : thirdLO1.correct 'L' 'O' 1 0 false := by decide +kernel

def thirdOL0 : Form := ⟨'O',"OEE","LLIN","HESRADIANSE",false⟩

theorem thirdOL0Checked : thirdOL0.correct 'O' 'L' 0 0 false := by decide +kernel

def thirdOL1 : Form := ⟨'O',"OEE","LTIN","HESRADIANSE",false⟩

theorem thirdOL1Checked : thirdOL1.correct 'O' 'L' 1 0 false := by decide +kernel

def thirdSL0 : Form := ⟨'S',"EEE","LLIN","HESTTRADIAN",false⟩

theorem thirdSL0Checked : thirdSL0.correct 'S' 'L' 0 0 false := by decide +kernel

def thirdSL1 : Form := ⟨'S',"EEE","LOIN","HESTTRADIAN",false⟩

theorem thirdSL1Checked : thirdSL1.correct 'S' 'L' 1 0 false := by decide +kernel

def thirdSO1 : Form := ⟨'S',"EEE","OOIN","HESTTRADIAN",false⟩

theorem thirdSO1Checked : thirdSO1.correct 'S' 'O' 1 0 false := by decide +kernel

def fourthSO0 : Form := ⟨'S',"SIN","HOOO","EEEETRADIAN",false⟩

theorem fourthSO0Checked : fourthSO0.correct 'S' 'O' 0 0 false := by decide +kernel

def lastLany0 : Form := ⟨'S',"SSL","TOOI","RADIANSEEET",true⟩

theorem lastLany0Checked : lastLany0.free 'L' 0 true := by decide +kernel

def lastLany1 : Form := ⟨'S',"SLE","OOII","RADIANSEETT",true⟩

theorem lastLany1Checked : lastLany1.free 'L' 1 true := by decide +kernel

def lastLO0 : Form := ⟨'S',"SSL","OOOT","RADIANSEEET",true⟩

theorem lastLO0Checked : lastLO0.correct 'L' 'O' 0 0 true := by decide +kernel

def lastOany0 : Form := ⟨'S',"SSO","TTLI","RADIANSOEEE",true⟩

theorem lastOany0Checked : lastOany0.free 'O' 0 true := by decide +kernel

def lastOany1 : Form := ⟨'S',"SOO","TLII","RADIANSEEET",true⟩

theorem lastOany1Checked : lastOany1.free 'O' 1 true := by decide +kernel

def lastOL0 : Form := ⟨'S',"SSO","LLTT","RADIANSOEEE",true⟩

theorem lastOL0Checked : lastOL0.correct 'O' 'L' 0 0 true := by decide +kernel

def lastSany0 : Form := ⟨'S',"EEE","LIIN","RADIANSTTOO",true⟩

theorem lastSany0Checked : lastSany0.free 'S' 0 true := by decide +kernel

def lastSL0 : Form := ⟨'S',"EEE","LLII","RADIANSTTOO",true⟩

theorem lastSL0Checked : lastSL0.correct 'S' 'L' 0 0 true := by decide +kernel

def lastSO0 : Form := ⟨'S',"EEE","OOOI","RADIANSTTLI",true⟩

theorem lastSO0Checked : lastSO0.correct 'S' 'O' 0 0 true := by decide +kernel

end Form

end Zodiac.Amend
