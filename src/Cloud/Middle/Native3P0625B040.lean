import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B040
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRL : native3View.lookup (625,2101,2,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2101,2,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR00LRR : native3View.lookup (625,2101,3,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2101,3,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,2101,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,2101,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,2101,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (625,2102,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2102,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,2102,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRL : native3View.lookup (625,2102,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2102,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR04RRL : native3View.lookup (625,2102,2,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2102,2,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,2102,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,2102,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,2102,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨29573100585389056,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨42484493452538880,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (625,2105,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2105,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨29573100585389056,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨42484493452538880,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,2105,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,2105,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (625,2110,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2110,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR09LLR : native3View.lookup (625,2110,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2110,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨8917333981607168,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨19295456198843392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15207063162775552,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨28637740694701824,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (625,2110,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2110,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨8917333981607168,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨19295456198843392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15207063162775552,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨28637740694701824,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,2110,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨8917333981607168,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨19295456198843392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15207063162775552,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨28637740694701824,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR10RLL : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (625,2110,3,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2110,3,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,61310060517579817),(309497901651244261,311266461089251372),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨8917333981607168,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨19295456198843392,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨15207063162775552,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨28637740694701824,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 0 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,2110,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LLL : native3View.lookup (625,2127,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2127,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(13598483966856391,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 3, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR11LRL : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (625,2127,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2127,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (625,2127,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,2127,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,2127,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,2127,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨26011839423307776,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3159948105452288,[12, 0, 9, 2, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14826159920652288,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨14360222546297600,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨13699424042217984,[10, 11, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨26011839423307776,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3159948105452288,[12, 0, 9, 2, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14826159920652288,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨14360222546297600,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨13699424042217984,[10, 11, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,2203,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨26011839423307776,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3159948105452288,[12, 0, 9, 2, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14826159920652288,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨14360222546297600,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨13699424042217984,[10, 11, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨26011839423307776,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨3159948105452288,[12, 0, 9, 2, 3, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14826159920652288,[0, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨14360222546297600,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨13699424042217984,[10, 11, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(-13992684042240132,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 3 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,2203,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-11839963420357035),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-11839963420357035),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,0) .done .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,73100456770960552),(311266461089251372,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-11839963420357035),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,2237,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B040
