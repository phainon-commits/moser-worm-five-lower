import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0000B030
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR00LL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 10, 1, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (0,8805,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21077650148627408,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21077650148627408,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨5443267206480384,[4, 5, 2, 10, 1]⟩,.terminal⟩,⟨⟨12902287545073152,[2, 10, 1, 11, 7, 4]⟩,.terminal⟩,⟨⟨9838360233636096,[6, 1, 11, 7, 4, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24928040069564672,[0, 5, 6, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18945638983173632,[10, 1, 11, 7, 4, 0, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-21077650148627408,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (0,8807,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (0,8835,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8835,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 10, 1, 7, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 0, 5, 2, 10, 1, 7, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR02RLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (0,8835,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8835,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (0,8835,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (0,8835,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-10225422953944712),(-19037877553598949,-17678029156913310),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-10225422953944712),(-19037877553598949,-17678029156913310),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨66549545712804352,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨5508048325123584,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-10225422953944712),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 7, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (0,8845,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨66549545712804352,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨5508048325123584,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (0,8845,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨66549545712804352,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨5508048325123584,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (0,8846,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07LL : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(3537118876014220,5305678314021330),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨41092704903903488,[0, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30964889134024448,[4, 0, 5, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(5305678314021330,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(5305678314021330,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-17678029156913310,-16998104958570491),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨41092704903903488,[0, 5, 2, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨30964889134024448,[4, 0, 5, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(5305678314021330,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-16998104958570491,-16318180760227671),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (0,8850,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8850,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(64847179393594037,66026219018932111),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(-10763603109415486,-10225422953944712),(-17678029156913310,-16318180760227671),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (0,8850,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-16318180760227671,-14958332363542032),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR08LL : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-16318180760227671,-14958332363542032),(-15069044353181680,-13992684042240132),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-16318180760227671,-14958332363542032),(-13992684042240132,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7, 4]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(63668139768255964,64847179393594037),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-10225422953944712),(-14958332363542032,-13598483966856393),(-15069044353181680,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (0,8858,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR09L : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR09RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (0,8885,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR10L : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR10LL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR10LRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

theorem exactR10LRR : native3View.lookup (0,8885,0,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8885,0,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def boxR10RL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R10 : hybridView.lookup (0,8885,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (0,8888,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8888,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (0,8888,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8888,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (0,8888,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8888,2,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (0,8888,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (0,8888,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8888,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RLR : native3View.lookup (0,8888,4,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8888,4,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (0,8888,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8888,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 7, 4]⟩,(.rotate 3 .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (0,8888,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-17221764975064777,-15069044353181680),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 6, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (0,8888,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 10, 1, 12, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (0,8889,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8889,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(63668139768255964,66026219018932111),(31834069884127981,35371188760142201),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (0,8889,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8889,1,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (0,8889,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 2, 10, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 12, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,66026219018932111),(35371188760142201,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(63668139768255964,66026219018932111),(35371188760142201,38908307636156421),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (0,8889,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,8889,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(63668139768255964,66026219018932111),(38908307636156421,42445426512170641),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-15069044353181680,-12916323731298583),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (0,8889,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0000B030
