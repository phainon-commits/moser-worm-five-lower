import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0414B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR00LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR00LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR00LLR : native3View.lookup (414,967,6,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,6,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 9, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (414,967,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR01L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR01LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR01LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 9, 6, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR01RL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 6, 4, 0]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (414,967,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR02L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR02LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR02LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR02LLL : native3View.lookup (414,967,7,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,7,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 7, 4, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 10, 11]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (1,0) (.branch (2,1) (.branch (1,3) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done) .done) .done)) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (414,967,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR03LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR03LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR03LLL : native3View.lookup (414,967,8,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,8,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (414,967,7,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR04L : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,205152894808824767),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4, 7, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR04RRL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (414,1112,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR05L : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05LL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR05LRL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (414,1112,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1112,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RLL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) (.branch (0,3) .done .done) .done) .done) .done))

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(219301370312881648,226375608064910089),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (414,1112,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR06L : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR06LL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,205152894808824767),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]

def boxR06LLL : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,205152894808824767),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,205152894808824767),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(205152894808824767,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (414,1112,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07L : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,18864634005409174),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (414,1112,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08L : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 9, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (414,1124,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR09L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR09LL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 9, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-5439393586742557,0),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨12236390813715712,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨54242600564218624,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5578602659993600,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (414,1127,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR10LLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR10LLR : native3View.lookup (414,1150,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1150,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR10LRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

theorem exactR10LRR : native3View.lookup (414,1150,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1150,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-5439393586742557,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (414,1150,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR11LLL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (414,1150,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1150,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR11LLR : native3View.lookup (414,1150,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1150,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR11LRL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 4]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) (.branch (1,1) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-5439393586742557,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (414,1150,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR12L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-5439393586742557,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨65657561170723840,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6400032867204096,[0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (414,1155,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR13L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR13LL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR13LLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR13LLR : native3View.lookup (414,1155,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1155,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-5439393586742557,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨65657561170723840,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6400032867204096,[0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (414,1155,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR14L : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 9, 4, 10, 11]⟩,(.cut 3 8 true (.side 12 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (0,0) (.branch (2,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done) .done)) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-5439393586742557,0),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨65657561170723840,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6400032867204096,[0, 2, 5, 1, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (414,1155,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (414,1159,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0414B006
