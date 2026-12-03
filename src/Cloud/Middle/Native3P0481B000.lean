import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0481B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 2, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 2, 9, 3, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00LRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

theorem exactR00LRL : native3View.lookup (481,257,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,257,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

theorem exactR00LRR : native3View.lookup (481,257,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,257,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 7 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00RLL : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 1]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 9, 3, 1, 4]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR00RRL : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 8, 1]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

theorem exactR00RRR : native3View.lookup (481,257,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,257,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (481,257,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 1, 6]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 3, 1, 5, 6]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 3, 1, 5, 6]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 9, 3, 1, 5, 6]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (481,257,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def boxR02LL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

def boxR02LLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

theorem exactR02LLL : native3View.lookup (481,266,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,266,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 3, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

def boxR02LRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

theorem exactR02LRL : native3View.lookup (481,266,1,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,266,1,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-9687242798473938,-8610882487532389)]

theorem exactR02LRR : native3View.lookup (481,266,2,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,266,2,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(66026219018932111,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-9687242798473938,-8610882487532389)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 8, 3, 1]⟩,(.cut 0 5 true (.side 11 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (2,3) (.branch (0,0) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done))))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (481,266,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 9, 1, 10, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (481,401,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 9, 3, 1, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR04RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 9, 3, 1, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 10]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (481,401,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 9, 3, 1, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 10, 11]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 3, 1, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (481,401,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (481,401,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (481,401,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR08L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR08LL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 10, 11]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR08LRL : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,205152894808824767),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 10]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (481,401,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def boxR09L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 9, 1, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (481,418,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def boxR10L : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 9, 1, 5, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (481,418,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(-1359848396685640,0),(-8610882487532389,-7534522176590841)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(-1359848396685640,0),(-8610882487532389,-7534522176590841)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 9, 3, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(210458573122846097,212227132560853208),(16318180760227669,21757574346970226),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-8610882487532389,-7534522176590841)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 9, 3, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (481,433,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12LL : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR12LLL : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR12LLL : native3View.lookup (481,474,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(481,474,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 1, 6, 10]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨56081336461830400,[0, 11, 2, 1, 10]⟩,.terminal⟩,⟨⟨15976257576097536,[11, 2, 1, 4, 10]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (481,474,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(198078657056796327,205152894808824767),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 1, 6, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (481,493,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(56593902016227524,66026219018932111),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(56593902016227524,66026219018932111),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,13598483966856391),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 1, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(56593902016227524,66026219018932111),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 3, 1, 5, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (481,504,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR15L : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(169781706048682566,198078657056796327),(0,10878787173485113),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(169781706048682566,198078657056796327),(0,10878787173485113),(-12916323731298583,-8610882487532389),(0,10878787173485113),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 6]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (481,598,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0481B000
