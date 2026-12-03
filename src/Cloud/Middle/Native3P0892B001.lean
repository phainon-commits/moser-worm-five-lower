import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0892B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 7, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,3) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨49130585360139008,[1, 4, 0, 9, 2, 10, 3]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1605847071532800,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨12991356722306816,[1, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8329804883949312,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (892,336,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(0,4716158501352293),(367860363105478894,374934600857507334),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) (.branch (2,1) .done .done) .done))) .done) .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (892,336,2,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(892,336,2,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨49130585360139008,[1, 4, 0, 9, 2, 10, 3]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1605847071532800,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨12991356722306816,[1, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8329804883949312,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (892,336,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 7, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (892,336,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨49130585360139008,[1, 4, 0, 9, 2, 10, 3]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1605847071532800,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨12991356722306816,[1, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8329804883949312,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (892,336,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(0,4716158501352293),(382008838609535774,389083076361564214),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (892,336,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(892,336,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,4716158501352293),(389083076361564214,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 7, 8]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(4305441243766194,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨49130585360139008,[1, 4, 0, 9, 2, 10, 3]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1605847071532800,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨12991356722306816,[1, 4, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8329804883949312,[0, 2, 3, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,7074237752028440),(16318180760227669,21757574346970226),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 3, 8]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (892,336,7,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-1076360310941549,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 3, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (892,460,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-1076360310941549,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 3, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (892,460,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,5439393586742556),(-1076360310941549,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]

def boxR07LLL : Box := [(4716158501352293,9432317002704587),(367860363105478894,374934600857507334),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(0,5439393586742556),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (892,460,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(0,5439393586742556),(-1076360310941549,0)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(0,5439393586742556),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 7, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(0,5439393586742556),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 1, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (892,460,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,7074237752028440),(382008838609535774,396157314113592655),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR09LL : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def boxR09LLL : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 3, 8]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(10763603109415485,12916323731298582),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 8]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,7074237752028440),(382008838609535774,389083076361564214),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(13598483966856391,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,7074237752028440),(389083076361564214,396157314113592655),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(5381801554707742,6458161865649291),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 3, 8]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (892,471,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10LL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨39058549310438912,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨12361668653941248,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨20637376073547776,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR10LRL : Box := [(0,4716158501352293),(367860363105478894,374934600857507334),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

theorem exactR10LRL : native3View.lookup (892,617,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(892,617,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (892,617,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR11L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR11LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,4305441243766194),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨39058549310438912,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨12361668653941248,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨20637376073547776,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 4, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 4 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (892,617,6,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR12LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨39058549310438912,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨12361668653941248,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨20637376073547776,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(13598483966856391,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (892,617,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR13L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) .done .done) .done)

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (892,624,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR14L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR14LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,4305441243766194),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨20637376073547776,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12361668653941248,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨39058549310438912,[0, 2, 10, 11, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(4305441243766194,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(10878787173485113,16318180760227669),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (892,624,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def boxR15L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 7, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(14958332363542030,16318180760227669),(0,8610882487532388),(16318180760227669,21757574346970226),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (892,624,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0892B001
