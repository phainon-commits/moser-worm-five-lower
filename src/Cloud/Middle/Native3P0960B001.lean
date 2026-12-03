import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0960B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 12, 1, 10, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 10, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

theorem exactR00RLR : native3View.lookup (960,562,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(960,562,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 12, 1, 8, 10, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]

theorem exactR00RRR : native3View.lookup (960,562,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(960,562,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (960,562,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-3229080932824647)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-3229080932824647)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨2312713261915904,[10, 0, 11, 2, 12, 1]⟩,.terminal⟩,⟨⟨3652398048386048,[6, 2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32461239622566144,[2, 1, 4, 10, 0, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33631243105059840,[2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-3229080932824647)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,2719696793371278),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR01RLL : native3View.lookup (960,637,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(960,637,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR01RLR : native3View.lookup (960,637,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(960,637,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-3229080932824647)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨2312713261915904,[10, 0, 11, 2, 12, 1]⟩,.terminal⟩,⟨⟨3652398048386048,[6, 2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32461239622566144,[2, 1, 4, 10, 0, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33631243105059840,[2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done .done)))))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (960,637,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-3229080932824647)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-3229080932824647)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨2312713261915904,[10, 0, 11, 2, 12, 1]⟩,.terminal⟩,⟨⟨3652398048386048,[6, 2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32461239622566144,[2, 1, 4, 10, 0, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33631243105059840,[2, 12, 1, 4, 10, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(222838489188895868,226375608064910089),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,-3229080932824647)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 6, 2, 7, 12, 1, 8, 10]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (960,637,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,0) .done .done) .done))

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(219301370312881648,222838489188895868),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (960,654,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 10]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,66026219018932111),(346637649849393573,353711887601422013),(219301370312881648,222838489188895868),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (960,654,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨38127536301004288,[6, 2, 7, 12, 1, 5, 10, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32051997553745664,[0, 11, 6, 2, 7, 1, 8, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1878060183177984,[2, 1, 4, 10, 0, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨38127536301004288,[6, 2, 7, 12, 1, 5, 10, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32051997553745664,[0, 11, 6, 2, 7, 1, 8, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1878060183177984,[2, 1, 4, 10, 0, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR05RRL : native3View.lookup (960,710,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(960,710,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨38127536301004288,[6, 2, 7, 12, 1, 5, 10, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32051997553745664,[0, 11, 6, 2, 7, 1, 8, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1878060183177984,[2, 1, 4, 10, 0, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (960,710,0,0) = some boxR05 := by native_decide
end FifthStrict.CloudMiddle.Native3P0960B001
