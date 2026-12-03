import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0497B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨69193985414535168,[9, 1, 6, 10, 0, 11, 8]⟩,.terminal⟩,⟨⟨2863608623392768,[0, 2, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨69193985414535168,[9, 1, 6, 10, 0, 11, 8]⟩,.terminal⟩,⟨⟨2863608623392768,[0, 2, 9, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 9, 3, 1, 6, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (497,894,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-12916323731298583,-10763603109415486),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨69193985414535168,[9, 1, 6, 10, 0, 11, 8]⟩,.terminal⟩,⟨⟨2863608623392768,[0, 2, 9, 1, 6]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨69193985414535168,[9, 1, 6, 10, 0, 11, 8]⟩,.terminal⟩,⟨⟨2863608623392768,[0, 2, 9, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(222838489188895868,226375608064910089),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (497,894,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(205152894808824767,208690013684838987),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(205152894808824767,208690013684838987),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-13992684042240132),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨30047667927509504,[1, 6, 0, 7, 2, 8]⟩,.terminal⟩,⟨⟨12343920443958784,[1, 4, 0, 7, 2, 8]⟩,.terminal⟩,⟨⟨29666005666459648,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(69563337894946331,70742377520284405),(205152894808824767,208690013684838987),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (497,1018,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(205152894808824767,208690013684838987),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(205152894808824767,208690013684838987),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-15069044353181680,-13992684042240132),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨30047667927509504,[1, 6, 0, 7, 2, 8]⟩,.terminal⟩,⟨⟨12343920443958784,[1, 4, 0, 7, 2, 8]⟩,.terminal⟩,⟨⟨29666005666459648,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(69563337894946331,70742377520284405),(205152894808824767,208690013684838987),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-13992684042240132,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (497,1018,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨22509115097984768,[7, 8, 12, 9, 1, 5, 6, 10, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨32512524949171456,[7, 8, 12, 9, 1, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17035953990771712,[2, 12, 1, 6, 10, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(222838489188895868,226375608064910089),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (497,1071,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(198078657056796327,205152894808824767),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (497,1088,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,1088,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(66026219018932111,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨68178016965036288,[10, 0, 11, 2, 12, 9, 1]⟩,.terminal⟩,⟨⟨3879577072891648,[0, 2, 1, 10]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (497,1088,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 10]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (497,1102,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,1102,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (497,1102,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(198078657056796327,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(198078657056796327,205152894808824767),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (497,1102,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(212227132560853208,219301370312881648),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 5, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(222838489188895868,224607048626902978),(13598483966856391,16318180760227669),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 9, 1, 5, 6, 10]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (497,1102,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(198078657056796327,212227132560853208),(219301370312881648,222838489188895868),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(219301370312881648,222838489188895868),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 1, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,68384298269608258),(205152894808824767,212227132560853208),(219301370312881648,222838489188895868),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (497,1137,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(212227132560853208,219301370312881648),(219301370312881648,222838489188895868),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,68384298269608258),(219301370312881648,226375608064910089),(219301370312881648,222838489188895868),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 5, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (497,1137,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(198078657056796327,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,68384298269608258),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (497,1211,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(198078657056796327,212227132560853208),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨41484771554112768,[6, 10, 0, 11, 7, 2, 8, 12, 9, 1]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4785107636836352,[0, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨17533146534947584,[7, 8, 1, 6, 10, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8254568312031232,[0, 2, 12, 1, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-15069044353181680),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨41484771554112768,[6, 10, 0, 11, 7, 2, 8, 12, 9, 1]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4785107636836352,[0, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨17533146534947584,[7, 8, 1, 6, 10, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8254568312031232,[0, 2, 12, 1, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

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

def boxR12R : Box := [(66026219018932111,68384298269608258),(205152894808824767,212227132560853208),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨41484771554112768,[6, 10, 0, 11, 7, 2, 8, 12, 9, 1]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4785107636836352,[0, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨17533146534947584,[7, 8, 1, 6, 10, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8254568312031232,[0, 2, 12, 1, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (497,1212,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(198078657056796327,205152894808824767),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def boxR13RRL : Box := [(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(68384298269608258,70742377520284405),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 6, 10]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (497,1219,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(198078657056796327,212227132560853208),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(198078657056796327,205152894808824767),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 6, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,68384298269608258),(205152894808824767,212227132560853208),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(205152894808824767,212227132560853208),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 6, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(66026219018932111,68384298269608258),(205152894808824767,212227132560853208),(224607048626902978,226375608064910089),(14958332363542030,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 9, 1, 6, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (497,1257,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def boxR15LLL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 3, 1, 10]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-4305441243766195,-3229080932824647)]

theorem exactR15LLR : native3View.lookup (497,1404,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,1404,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-17221764975064777,-15069044353181680),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 9, 3, 1, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(205152894808824767,212227132560853208),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-4305441243766195,-3229080932824647)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (497,1404,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0497B002
