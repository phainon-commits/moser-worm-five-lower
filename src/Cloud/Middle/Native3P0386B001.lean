import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0386B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(0,2152720621883097)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR00RL : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

def boxR00RLL : Box := [(56593902016227524,75458536021636699),(141484755040568805,155633230544625685),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (386,967,10,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,967,10,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,75458536021636699),(155633230544625685,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (386,967,11,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,967,11,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,75458536021636699),(141484755040568805,169781706048682566),(219301370312881648,222838489188895868),(-10878787173485114,0),(-8610882487532389,-6458161865649292),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 6, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (386,967,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 5, 1, 6, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 6, 7, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6, 7, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (386,975,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 6, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 7, 10]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (386,975,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (386,975,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(0,2152720621883097)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 6, 10]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,3) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,58951981266903670),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (386,975,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (386,979,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (386,979,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR05RRL : native3View.lookup (386,979,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR05RRR : native3View.lookup (386,979,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (386,979,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,0) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done))))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR06RRL : native3View.lookup (386,979,4,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,4,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR06RRR : native3View.lookup (386,979,5,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,5,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (386,979,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 5, 1, 10, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR07LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (386,979,6,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,6,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (386,979,7,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,7,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07RRL : native3View.lookup (386,979,8,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,8,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR07RRR : native3View.lookup (386,979,9,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,9,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (386,979,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 5, 1, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 10]⟩,.terminal⟩] (.branch (2,3) .done (.branch (1,0) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR08LRR : native3View.lookup (386,979,10,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,10,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR08RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR08RRL : native3View.lookup (386,979,11,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,11,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR08RRR : native3View.lookup (386,979,12,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,12,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (386,979,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR09LRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (386,979,13,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,13,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR09LRR : native3View.lookup (386,979,14,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,14,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (386,979,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10LRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR10LRL : native3View.lookup (386,979,15,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,15,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

theorem exactR10LRR : native3View.lookup (386,979,16,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,16,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (386,979,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 1, 10, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11LRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR11LRL : native3View.lookup (386,979,17,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,17,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR11LRR : native3View.lookup (386,979,18,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,18,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11RL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR11RRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR11RRL : native3View.lookup (386,979,19,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,19,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (386,979,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 1, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR12LRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (386,979,20,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,20,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (386,979,21,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,21,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR12RRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (386,979,22,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,979,22,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (386,979,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR13L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR13LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR13RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 6, 10]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (386,992,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR14L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR14LL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR14LRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (386,992,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,992,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 6, 10, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR14RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def boxR14RRL : Box := [(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (386,992,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(386,992,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (386,992,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR15L : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def boxR15RL : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (386,992,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0386B001
