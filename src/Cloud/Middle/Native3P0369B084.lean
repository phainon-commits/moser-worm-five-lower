import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0369B084
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 11, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨33250775732945408,[8, 10, 11, 5, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36477969602073600,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2328848702908928,[8, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(10878787173485113,16318180760227669),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (369,4076,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨33250775732945408,[8, 10, 11, 5, 6, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36477969602073600,[0, 8, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2328848702908928,[8, 11, 5, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (369,4076,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 6]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 3, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (369,4110,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR03LL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR03LRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR03RRL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 6, 12]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (369,4125,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR04LLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR04LLR : native3View.lookup (369,4125,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4125,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (369,4125,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05LLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (369,4125,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4125,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def boxR05RLL : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (369,4125,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4125,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (369,4125,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06LLR : native3View.lookup (369,4128,2,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,2,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (369,4128,3,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,3,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06RLL : native3View.lookup (369,4128,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06RLR : native3View.lookup (369,4128,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06RRL : native3View.lookup (369,4128,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR06RRR : native3View.lookup (369,4128,7,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,7,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (369,4128,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 3, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (369,4128,8,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,8,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (369,4128,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (369,4128,9,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,9,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (369,4128,10,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,10,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (369,4128,11,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,11,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (369,4128,12,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4128,12,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (369,4128,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR09RLL : native3View.lookup (369,4142,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 11, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,3) .done (.branch (1,1) .done .done))

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (369,4142,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (369,4142,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (369,4142,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-17221764975064777,-15069044353181680),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 11]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-15069044353181680,-12916323731298583),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (369,4142,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (0,3) .done .done) .done))

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (369,4142,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 11, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (369,4142,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (369,4142,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (369,4142,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (369,4142,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (369,4142,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 11, 3, 4]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 11, 3, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 11, 3, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (369,4142,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 11, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13RLL : native3View.lookup (369,4142,8,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,8,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 11, 3, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR13RRL : native3View.lookup (369,4142,9,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4142,9,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,19037877553598947),(-17221764975064777,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 3, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (369,4142,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨19399447826009856,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19347821722892544,[3, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8348475466763264,[4, 0, 9, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6696573415875328,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16004967274473984,[11, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2260308331912960,[4, 0, 7, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨19399447826009856,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19347821722892544,[3, 6, 0, 7, 2, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8348475466763264,[4, 0, 9, 7, 8, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6696573415875328,[6, 0, 9, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16004967274473984,[11, 6, 12, 0, 9, 2, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2260308331912960,[4, 0, 7, 2, 8, 10, 3]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done) .done)))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(70742377520284405,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(20397725950284586,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (369,4148,0,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4148,0,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 0 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,75458536021636699),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(16318180760227669,17678029156913308),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (369,4148,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨7783753993816576,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨31614657180152320,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32659182863959040,[8, 10, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 11, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨7783753993816576,[0, 8, 10, 11, 6]⟩,.terminal⟩,⟨⟨31614657180152320,[11, 6, 12, 0, 9, 8]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32659182863959040,[8, 10, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,3) .done .done))) .done) .done)

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR15RRL : native3View.lookup (369,4182,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(369,4182,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(13598483966856391,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 3, 4]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (369,4182,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0369B084
