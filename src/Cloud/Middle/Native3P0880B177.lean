import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B177
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨40652758193829632,[0, 2, 10, 3, 1]⟩,.terminal⟩,⟨⟨3958115675878912,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨4504869883840768,[0, 2, 10, 11]⟩,.terminal⟩,⟨⟨10397167064603392,[0, 6, 2, 11]⟩,.terminal⟩,⟨⟨3554925951241984,[10, 11, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8989757268533248,[10, 1, 8, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨40652758193829632,[0, 2, 10, 3, 1]⟩,.terminal⟩,⟨⟨3958115675878912,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨4504869883840768,[0, 2, 10, 11]⟩,.terminal⟩,⟨⟨10397167064603392,[0, 6, 2, 11]⟩,.terminal⟩,⟨⟨3554925951241984,[10, 11, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8989757268533248,[10, 1, 8, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 3, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-13454503886769358,-12916323731298583),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨40652758193829632,[0, 2, 10, 3, 1]⟩,.terminal⟩,⟨⟨3958115675878912,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨4504869883840768,[0, 2, 10, 11]⟩,.terminal⟩,⟨⟨10397167064603392,[0, 6, 2, 11]⟩,.terminal⟩,⟨⟨3554925951241984,[10, 11, 5, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8989757268533248,[10, 1, 8, 5, 0, 6, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done))) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,19720,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨35765005850208000,[6, 2, 7, 10, 11, 8, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17690536904591616,[6, 2, 7, 10, 11, 1, 5, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9785384714520832,[6, 2, 7, 10, 11, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5878907597045760,[6, 2, 7, 10, 1, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1561174554686720,[10, 11, 1, 12, 0, 6, 2]⟩,(.cut 3 6 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1376584416875008,[6, 2, 10, 11, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,19731,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (880,20162,2,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20162,2,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done))) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨66607770903412224,[7, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5449823134515712,[5, 0, 6, 2, 7, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,20162,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (880,20162,3,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20162,3,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR03LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (880,20162,4,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20162,4,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨66607770903412224,[7, 1, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5449823134515712,[5, 0, 6, 2, 7, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,20162,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 11, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,20175,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 1 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (2,0) (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)) .done) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,20175,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,20175,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (880,20175,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20175,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨9070504896384000,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16616639718822400,[5, 0, 6, 2, 7, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5996155808189184,[7, 10, 11, 3, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨577448672517888,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨9504297406867968,[10, 11, 3, 4, 12, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨3295624714967808,[7, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨26996922820178688,[7, 11, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 7 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,20175,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨9863837195447040,[7, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13910689138405888,[7, 11, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16323362933116672,[7, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨893627349048320,[7, 11, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25476549657727232,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5493702368920320,[7, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨95825395262464,[7, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (880,20183,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20183,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨9863837195447040,[7, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13910689138405888,[7, 11, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16323362933116672,[7, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨893627349048320,[7, 11, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25476549657727232,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5493702368920320,[7, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨95825395262464,[7, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨9863837195447040,[7, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13910689138405888,[7, 11, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16323362933116672,[7, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨893627349048320,[7, 11, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25476549657727232,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5493702368920320,[7, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨95825395262464,[7, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,20183,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨9863837195447040,[7, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13910689138405888,[7, 11, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16323362933116672,[7, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨893627349048320,[7, 11, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25476549657727232,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5493702368920320,[7, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨95825395262464,[7, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨9863837195447040,[7, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13910689138405888,[7, 11, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16323362933116672,[7, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨893627349048320,[7, 11, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25476549657727232,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5493702368920320,[7, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨95825395262464,[7, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,20183,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨9863837195447040,[7, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13910689138405888,[7, 11, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16323362933116672,[7, 11, 5, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨893627349048320,[7, 11, 4, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨25476549657727232,[6, 2, 7, 10, 11, 8, 4, 5, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5493702368920320,[7, 11, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨95825395262464,[7, 11, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,20183,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (880,20189,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (880,20189,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (880,20189,2,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,2,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (880,20189,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,20189,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,1) (.branch (0,3) .done .done) .done)))) .done) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (880,20189,4,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,4,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR12RLL : native3View.lookup (880,20189,5,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,5,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (880,20189,6,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,6,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,20189,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13LLL : native3View.lookup (880,20189,7,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,7,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13LRL : native3View.lookup (880,20189,8,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,8,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (880,20189,9,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,9,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (880,20189,10,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,10,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,20189,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (880,20189,11,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,11,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (880,20189,12,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,12,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(0,3537118876014220),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (880,20189,13,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,13,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14RRL : native3View.lookup (880,20189,14,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,14,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,20189,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (880,20189,15,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,15,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (880,20189,16,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,16,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (880,20189,17,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,17,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (880,20189,18,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,20189,18,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,18357953355256127),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨45241593467380480,[5, 0, 6, 2, 7, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6910378242925568,[5, 0, 6, 2, 7, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7400393269879040,[7, 11, 1, 8, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 11 true) (.cut 0 3 true (.side 11 true) .terminal .terminal) (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨8554013370040320,[6, 2, 7, 10, 11, 8, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨388501690084608,[6, 2, 7, 10, 11, 3, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨286458690351616,[6, 2, 7, 10, 11, 1, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨3276255307266304,[5, 0, 6, 2, 7, 10, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,20189,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B177
