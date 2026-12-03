import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B494
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,29982,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,29982,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR01RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR01RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (768,29982,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,29982,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (768,29982,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,29982,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,29982,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (768,29982,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (768,29982,5,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,5,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,29982,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (768,29982,6,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29982,6,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,29982,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR05RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR05RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (768,29985,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,29985,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR05RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (768,29985,2,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,2,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (768,29985,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,3,0),boxR05RRR,exactR05RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,29985,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,5305678314021330),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨40372452489436928,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19028977488577024,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨6866001929604608,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5790162130309376,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (768,29985,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR06RLR : native3View.lookup (768,29985,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06RRL : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (768,29985,6,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29985,6,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-12238635570170754,-11558711371827934),(-8610882487532389,-8072702332061615),(-11558711371827934,-10878787173485114),(-10225422953944712,-9687242798473938),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨40372452489436928,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19028977488577024,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩,⟨⟨6866001929604608,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5790162130309376,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,29985,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,29988,0,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,0,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,29988,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR08RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR08RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (768,29988,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,29988,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09LLL : native3View.lookup (768,29988,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (768,29988,5,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,5,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (768,29988,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,29988,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (768,29988,7,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,7,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (768,29988,8,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29988,8,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-12238635570170754,-11558711371827934),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,29988,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (768,29993,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29993,0,0),boxR11RRR,exactR11RRR,hit⟩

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

theorem source_R11 : hybridView.lookup (768,29993,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR12RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def boxR12RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

def boxR12RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (768,29993,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29993,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (768,29993,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,29993,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29993,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done)))

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,29993,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (768,29993,3,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29993,3,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,29993,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(0,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,71921417145622478),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,29994,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,29994,0,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (768,29994,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B494
