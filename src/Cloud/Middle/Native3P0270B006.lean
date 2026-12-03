import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 3, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,1207,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,1266,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR02RLL : native3View.lookup (270,1266,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1266,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (270,1266,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1266,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,1266,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨36028797018964224,[12, 9, 2, 5, 1, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨36028797018963712,[2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-9518938776799475,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,1277,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(7074237752028440,9432317002704587),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR04L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨7985046782375424,[5, 1, 11, 6, 4, 7, 12, 9, 2]⟩,(.cut 1 5 true (.side 11 true) .terminal (.cut 1 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨43703026128111872,[6, 4, 7, 2, 5, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10405180115195392,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7191813501172736,[7, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2772527511072512,[1, 6, 4, 7, 9, 2]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,1385,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR05LRR : native3View.lookup (270,1388,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1388,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨50901714781282816,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21155879256645120,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,1388,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR06LLL : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR06LLR : native3View.lookup (270,1388,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1388,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨50901714781282816,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21155879256645120,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,1388,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(127336279536511924,141484755040568805),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def boxR07LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 6, 4, 12, 9]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-23117422743655867,-21757574346970227),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,3229080932824645)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,1406,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08L : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 12, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR08LRL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

theorem exactR08LRL : native3View.lookup (270,1420,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1420,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(7074237752028440,9432317002704587),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-22437498545313047,-21757574346970227),(5381801554707742,6458161865649291),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,1420,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(9432317002704587,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,1441,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1441,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (270,1441,1,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1441,1,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,1441,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,1441,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-27196967933712784,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (270,1441,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1441,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (270,1441,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1441,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-27196967933712784,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,1441,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-25837119537027145,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-25837119537027145,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-25837119537027145,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-25837119537027145,-24477271140341506),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-25837119537027145,-24477271140341506),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,1457,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(11790396253380733,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(11790396253380733,14148475504056880),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (270,1473,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,1473,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done)) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,1473,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(11790396253380733,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,6458161865649291),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,1473,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 4, 12, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 11, 6, 4, 7, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,1480,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B006
