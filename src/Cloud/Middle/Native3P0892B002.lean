import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0892B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LL : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(0,4716158501352293),(367860363105478894,374934600857507334),(0,3537118876014220),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (892,629,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(892,629,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR00LRL : Box := [(0,4716158501352293),(367860363105478894,374934600857507334),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

theorem exactR00LRL : native3View.lookup (892,629,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(892,629,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(374934600857507334,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(367860363105478894,382008838609535774),(0,3537118876014220),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (892,629,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR01LL : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(19037877553598947,21757574346970226),(0,4305441243766194),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4, 8]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(19037877553598947,21757574346970226),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 11, 8]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(382008838609535774,396157314113592655),(0,3537118876014220),(19037877553598947,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (892,629,2,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0892B002
