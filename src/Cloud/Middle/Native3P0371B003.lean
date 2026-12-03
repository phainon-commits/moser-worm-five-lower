import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0371B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (371,521,6,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨50609541423338752,[1, 11, 4, 12, 0, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19057394356768000,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1309629949249280,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨1081028308571904,[0, 2, 1, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (371,521,7,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR02LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨21443360166308608,[2, 10, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨23913223577105664,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨26701010294513664,[2, 10, 11, 3, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (371,542,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨21443360166308608,[2, 10, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨23913223577105664,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨26701010294513664,[2, 10, 11, 3, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (371,542,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR04LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR04LRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (371,542,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,542,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨21443360166308608,[2, 10, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨23913223577105664,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨26701010294513664,[2, 10, 11, 3, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (371,542,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR05LRL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR05LRL : native3View.lookup (371,542,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,542,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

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

def boxR05R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨21443360166308608,[2, 10, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨23913223577105664,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨26701010294513664,[2, 10, 11, 3, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (371,542,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def boxR06LLL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (371,542,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,542,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 6, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0),(5439393586742556,6799241983428195),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨21443360166308608,[2, 10, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨23913223577105664,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨26701010294513664,[2, 10, 11, 3, 12, 0]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (371,542,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(198078657056796327,205152894808824767),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 3, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (371,646,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (371,653,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

theorem exactR09RLL : native3View.lookup (371,653,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,653,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,2152720621883097)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 11, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (371,653,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

theorem exactR10LLR : native3View.lookup (371,696,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,696,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR10LRL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (371,696,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨61222451108131840,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4041694893250048,[0, 8, 11, 4, 12]⟩,.terminal⟩,⟨⟨6793448036546048,[0, 8, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨61222451108131840,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨4041694893250048,[0, 8, 11, 4, 12]⟩,.terminal⟩,⟨⟨6793448036546048,[0, 8, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,20397725950284586),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (371,712,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(198078657056796327,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12LL : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12LLL : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 11, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12LRL : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR12RRL : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (371,830,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(198078657056796327,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR13LL : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR13LLL : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 11, 4, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 6, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(70742377520284405,73100456770960552),(198078657056796327,205152894808824767),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(70742377520284405,73100456770960552),(205152894808824767,212227132560853208),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (371,830,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR14LLL : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

theorem exactR14LLR : native3View.lookup (371,830,0,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(371,830,0,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (371,830,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 11, 6]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(6799241983428195,8159090380113834),(0,1076360310941548)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (371,846,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0371B003
