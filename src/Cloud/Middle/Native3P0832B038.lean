import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B038
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨45578576619596800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1643098161685504,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨771364695711744,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912333346749952,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10152221214183936,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,4322,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨45578576619596800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1643098161685504,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨771364695711744,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912333346749952,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10152221214183936,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (832,4322,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (832,4322,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (832,4322,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨45578576619596800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1643098161685504,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨771364695711744,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912333346749952,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10152221214183936,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (832,4322,2,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,2,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (832,4322,3,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,3,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR02RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 4 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (832,4322,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨45578576619596800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1643098161685504,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨771364695711744,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912333346749952,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10152221214183936,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (832,4322,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (832,4322,5,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,5,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 4 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR03RRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRL : native3View.lookup (832,4322,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (832,4322,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 4 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (832,4322,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨45578576619596800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1643098161685504,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨771364695711744,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912333346749952,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10152221214183936,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) .done .done)))) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,4322,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨45578576619596800,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1643098161685504,[2, 1, 11, 8, 4, 5, 12, 0, 6]⟩,(.cut 3 8 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨771364695711744,[2, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13912333346749952,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨10152221214183936,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (832,4322,8,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4322,8,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 4 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,4322,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,4324,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (832,4324,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4324,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (832,4324,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4324,1,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,4324,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (832,4324,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4324,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR08LLR : native3View.lookup (832,4324,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4324,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR08LRL : native3View.lookup (832,4324,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4324,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR08LRR : native3View.lookup (832,4324,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4324,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,68384298269608258),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (832,4324,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,4325,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,4325,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,4325,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (832,4325,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4325,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR12RRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 0 3 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (832,4325,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4325,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,4325,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,4325,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR14RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,4325,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,4325,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B038
