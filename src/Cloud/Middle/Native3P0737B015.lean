import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0737B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 4, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00LRL : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,219301370312881648),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(219301370312881648,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (737,2188,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2188,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(328952055469322472,332489174345336692),(212227132560853208,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨29317526329404928,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨31573937854931968,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨11166129853591040,[0, 2, 7, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (737,2188,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,0) .done (.branch (1,0) (.branch (2,0) .done .done) .done)))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(0,5439393586742556),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (737,2210,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 4, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (1,0) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 10]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (737,2210,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 4, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03LRR : native3View.lookup (737,2236,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2236,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,219301370312881648),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RRR : native3View.lookup (737,2236,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2236,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (737,2236,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 3, 4, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 3, 4, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 4, 10]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (737,2236,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 5, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,219301370312881648),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 3, 5, 10]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (737,2301,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(212227132560853208,219301370312881648),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 5, 10]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR06RRL : native3View.lookup (737,2301,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2301,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (737,2301,1,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2301,1,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (737,2301,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 10]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨20574979138685952,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨26532233974153216,[0, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨24950380925088768,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (737,2380,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2380,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (737,2380,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 8, 4, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 8, 4, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (737,2383,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2383,0,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (737,2383,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 10]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09RRL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (737,2383,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 3, 4, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,0) (.branch (1,1) .done .done) .done) .done)) .done))

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (737,2385,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 1, 3, 4, 5, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (737,2392,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 8, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 3, 8, 5, 10]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 8, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (737,2394,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 3, 5, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 3, 8, 5, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR13RRL : native3View.lookup (737,2394,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2394,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR13RRR : native3View.lookup (737,2394,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2394,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (737,2394,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 1, 3, 4, 5, 10, 0]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(198078657056796327,212227132560853208),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 9, 1, 3, 8, 5, 10, 0]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (737,2403,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 12, 1, 3, 4, 5, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4, 5, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,1) (.branch (2,0) .done .done) .done) .done))

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 2 7 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

theorem exactR15RLR : native3View.lookup (737,2403,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2403,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 2 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(212227132560853208,219301370312881648),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15RRL : native3View.lookup (737,2403,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2403,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15RRR : native3View.lookup (737,2403,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(737,2403,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 2 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (737,2403,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0737B015
