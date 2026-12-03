import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B631
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR00LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR00LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR00LLR : native3View.lookup (768,34516,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34516,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR00RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,34516,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34516,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,34516,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (768,34516,4,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34516,4,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,34516,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02LLR : native3View.lookup (768,34516,5,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34516,5,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨34319431356576768,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11300006781251584,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10534340765548800,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6743562461779200,[6, 2, 7, 10, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩,⟨⟨5560191063127296,[6, 2, 7, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3600061609644288,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34516,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (768,34519,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34519,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,34519,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34519,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨30244079698131200,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨41813514339796736,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34519,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (768,34519,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34519,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨30244079698131200,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨41813514339796736,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34519,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (768,34519,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34519,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (768,34519,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34519,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨30244079698131200,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨41813514339796736,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34519,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (768,34519,5,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34519,5,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨30244079698131200,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨41813514339796736,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11558711371827934,-11218749272656524),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34519,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07RLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR07RLL : native3View.lookup (768,34520,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR07RLR : native3View.lookup (768,34520,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (768,34520,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,34520,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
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

theorem source_R07 : hybridView.lookup (768,34520,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (768,34520,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (768,34520,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,5,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (768,34520,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (768,34520,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (768,34520,7,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,7,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 7 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR09LRL : native3View.lookup (768,34520,8,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,8,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09LRR : native3View.lookup (768,34520,9,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,9,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,34520,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (768,34520,10,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,10,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

theorem exactR10LRL : native3View.lookup (768,34520,11,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,11,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR10LRR : native3View.lookup (768,34520,12,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34520,12,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-9687242798473938,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,34520,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR11LLL : native3View.lookup (768,34529,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34529,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨13578794992923648,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7591473056065280,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8042170881246976,[1, 12, 0, 9, 6, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨16920210042707456,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨4197003261937920,[2, 1, 8, 12, 0, 6]⟩,.terminal⟩,⟨⟨21727941803046656,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR11LRL : native3View.lookup (768,34529,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34529,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨13578794992923648,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7591473056065280,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8042170881246976,[1, 12, 0, 9, 6, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨16920210042707456,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨4197003261937920,[2, 1, 8, 12, 0, 6]⟩,.terminal⟩,⟨⟨21727941803046656,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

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

def boxR11R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR11RLL : native3View.lookup (768,34529,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34529,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨13578794992923648,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7591473056065280,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8042170881246976,[1, 12, 0, 9, 6, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨16920210042707456,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨4197003261937920,[2, 1, 8, 12, 0, 6]⟩,.terminal⟩,⟨⟨21727941803046656,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR11RRL : native3View.lookup (768,34529,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34529,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8610882487532389),(-11218749272656524,-10878787173485114),(-10763603109415486,-10225422953944712),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨13578794992923648,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7591473056065280,[6, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8042170881246976,[1, 12, 0, 9, 6, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨16920210042707456,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨4197003261937920,[2, 1, 8, 12, 0, 6]⟩,.terminal⟩,⟨⟨21727941803046656,[6, 2, 1, 11, 4, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (768,34529,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR12RLL : native3View.lookup (768,34530,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34530,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR12RRL : native3View.lookup (768,34530,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34530,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-9149062643003164,-8879972565267777),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34530,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def boxR13LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,4421398595017775),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(4421398595017775,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR13LLR : native3View.lookup (768,34532,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34532,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨22861834084162560,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨3088037474712832,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨13383504109850112,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨29277641836611072,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨3446576532591360,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR13RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,4421398595017775),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(4421398595017775,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨22861834084162560,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨3088037474712832,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨13383504109850112,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨29277641836611072,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨3446576532591360,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,34532,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def boxR14LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,6189958033024885),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

theorem exactR14LLL : native3View.lookup (768,34532,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34532,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(6189958033024885,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨22861834084162560,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨3088037474712832,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨13383504109850112,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨29277641836611072,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨3446576532591360,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR14RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,6189958033024885),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR14RLL : native3View.lookup (768,34532,2,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34532,2,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(6189958033024885,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-10225422953944712,-9956332876209325),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨22861834084162560,[6, 2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨3088037474712832,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨13383504109850112,[2, 1, 3, 12, 0, 6]⟩,.terminal⟩,⟨⟨29277641836611072,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨3446576532591360,[6, 2, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,34532,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨261523128212992,[12, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨11350756359669248,[6, 2, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨60445314550045696,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(3537118876014220,5305678314021330),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨261523128212992,[12, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨11350756359669248,[6, 2, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨60445314550045696,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-9518938776799475,-9178976677628066),(-8879972565267777,-8610882487532389),(-11218749272656524,-10878787173485114),(-9956332876209325,-9687242798473938),(-2039772595028460,-1359848396685640),(-1614540466412324,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨261523128212992,[12, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨11350756359669248,[6, 2, 1, 11, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨60445314550045696,[2, 1, 11, 8, 12, 0, 6]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34533,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B631
