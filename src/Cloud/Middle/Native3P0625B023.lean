import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,1789,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,1789,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(309497901651244261,310382181370247816),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,1789,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR03L : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR03LL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LRL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR03LRR : native3View.lookup (625,1792,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1792,0,0),boxR03LRR,exactR03LRR,hit⟩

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

def boxR03R : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR03RL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done))

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,1792,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR04L : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,3537118876014220),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR04LRR : native3View.lookup (625,1792,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1792,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR04RL : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,1792,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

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

theorem source_R05 : hybridView.lookup (625,1792,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(60131020892241743,61310060517579817),(310382181370247816,311266461089251372),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,1792,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (625,1793,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1793,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR07RRR : native3View.lookup (625,1793,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1793,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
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

theorem source_R07 : hybridView.lookup (625,1793,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 1, 3, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)))) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (625,1793,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1793,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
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

theorem source_R08 : hybridView.lookup (625,1793,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,1794,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR10LRL : native3View.lookup (625,1794,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1794,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) .done (.branch (2,3) (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,1794,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨30952257568260352,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12625525776756992,[6, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11100834598291712,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨10605907849242112,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6773068245376768,[3, 5, 12, 0, 9, 6, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,1794,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨6996110720397056,[2, 7, 1, 3, 5, 4, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21179681807923712,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18277502918475776,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3862789390971392,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14909596143014912,[11, 5, 12, 0, 6, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6831913057145088,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,1795,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LLL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (625,1795,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1795,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨6996110720397056,[2, 7, 1, 3, 5, 4, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21179681807923712,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18277502918475776,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3862789390971392,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14909596143014912,[11, 5, 12, 0, 6, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6831913057145088,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨6996110720397056,[2, 7, 1, 3, 5, 4, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21179681807923712,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18277502918475776,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3862789390971392,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14909596143014912,[11, 5, 12, 0, 6, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6831913057145088,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,1795,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨6996110720397056,[2, 7, 1, 3, 5, 4, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨21179681807923712,[10, 1, 3, 4, 12, 0, 9, 2]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18277502918475776,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3862789390971392,[1, 5, 12, 0, 9, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14909596143014912,[11, 5, 12, 0, 6, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6831913057145088,[2, 1, 3, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,1795,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RLL : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (625,1796,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,1796,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨17364610603748096,[3, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9270119923986432,[2, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26964825136505600,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18458038373687808,[10, 1, 3, 4, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,1796,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B023
