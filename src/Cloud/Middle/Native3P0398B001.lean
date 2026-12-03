import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0398B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 12, 1, 6, 4, 7, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 12, 1, 6, 4, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(4716158501352293,9432317002704587),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 11]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (398,379,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR01LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR01LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

theorem exactR01LLR : native3View.lookup (398,413,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,413,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR01RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-27196967933712784,-24477271140341506),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 11]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (398,413,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR02LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR02LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

theorem exactR02LLL : native3View.lookup (398,417,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,417,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

theorem exactR02LLR : native3View.lookup (398,417,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,417,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR02LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

theorem exactR02LRL : native3View.lookup (398,417,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,417,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7, 11]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR02RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 6, 4, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 11]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (398,417,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR03L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4, 10, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (398,417,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR04L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def boxR04LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 6, 4, 10, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (398,417,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def boxR05L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 4, 7, 11]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def boxR05RL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 4, 10, 11]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R05 : hybridView.lookup (398,469,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def boxR06L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def boxR06LL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 7, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7, 11]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-23117422743655867,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6119317785085377,-5439393586742557),(8610882487532388,9687242798473936)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (398,469,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 4, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (2,0) .done (.branch (2,1) .done .done))) .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR07LRR : native3View.lookup (398,618,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,0,0),boxR07LRR,exactR07LRR,hit⟩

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

def boxR07R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR07RRL : native3View.lookup (398,618,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR07RRR : native3View.lookup (398,618,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (398,618,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR08LRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR08LRL : native3View.lookup (398,618,3,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,3,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR08LRR : native3View.lookup (398,618,4,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,4,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR08RRL : native3View.lookup (398,618,5,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,5,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 6, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (398,618,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR09LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR09LLL : native3View.lookup (398,618,6,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,6,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR09LLR : native3View.lookup (398,618,7,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,7,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 1 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR09RL : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR09RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR09RLL : native3View.lookup (398,618,8,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,8,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR09RLR : native3View.lookup (398,618,9,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,9,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (398,618,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR10LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR10LLL : native3View.lookup (398,618,10,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,10,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR10LLR : native3View.lookup (398,618,11,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,11,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 1 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR10RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR10RLL : native3View.lookup (398,618,12,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,12,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR10RLR : native3View.lookup (398,618,13,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,618,13,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 1 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 6 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (398,618,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 12, 1, 4, 7, 11]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 7, 11]⟩,(.rotate 3 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR11RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR11RRL : native3View.lookup (398,637,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,637,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (398,637,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 12, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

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

def boxR12R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def boxR12RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

theorem exactR12RLL : native3View.lookup (398,637,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,637,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 7, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,224607048626902978),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (398,637,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR13LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 6, 4, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-20397725950284588,-19037877553598949),(6458161865649291,7534522176590839),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 6, 4, 7, 10]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (398,657,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 9, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 9, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR14RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

theorem exactR14RRL : native3View.lookup (398,663,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(398,663,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 9, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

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

theorem source_R14 : hybridView.lookup (398,663,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 9, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 5, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def boxR15RRL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 5, 1, 9, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-20397725950284588,-19037877553598949),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 3, 1, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (398,663,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0398B001
