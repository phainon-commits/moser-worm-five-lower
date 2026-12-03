import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0371B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (371,508,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (371,508,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR00RRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR00RRL : native3View.lookup (371,508,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR00RRR : native3View.lookup (371,508,3,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,3,0),boxR00RRR,exactR00RRR,hit⟩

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

theorem source_R00 : hybridView.lookup (371,508,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR01RLL : native3View.lookup (371,508,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR01RLR : native3View.lookup (371,508,5,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,5,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (371,508,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (371,508,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (371,508,6,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,6,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (371,508,7,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,7,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR03LRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (371,508,8,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,8,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 6]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (371,508,5,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (1,1) .done .done) .done)))

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR04LRL : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (371,508,6,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (371,508,9,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,9,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (371,508,10,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,10,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05LRL : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (371,508,11,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,11,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR05LRR : native3View.lookup (371,508,12,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,508,12,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 6]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (371,508,7,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR06LRL : native3View.lookup (371,517,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR06LRR : native3View.lookup (371,517,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (371,517,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR07LRL : native3View.lookup (371,517,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR07LRR : native3View.lookup (371,517,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,3,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (371,517,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR08LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR08LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 11, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (371,517,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (371,517,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09LL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR09LLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (371,517,5,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,5,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (371,517,6,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,517,6,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 5, 6]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (371,517,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (371,521,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR11L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) (.branch (1,3) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (371,521,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (371,521,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (371,521,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 3, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (371,521,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (371,521,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0371B002
