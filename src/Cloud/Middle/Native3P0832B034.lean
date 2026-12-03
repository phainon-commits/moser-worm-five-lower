import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,4239,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01L : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RL : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (832,4239,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (832,4243,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4243,0,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (832,4243,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03LL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03LLL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03LRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (832,4243,1,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4243,1,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (832,4243,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4243,2,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (832,4243,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04LRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR04LRR : native3View.lookup (832,4243,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4243,3,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,4243,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05LL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05LRL : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (832,4243,4,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4243,4,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,4243,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨61580915760120576,[6, 2, 7, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1947340555804416,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7330199116069376,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1199138605933568,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨61580915760120576,[6, 2, 7, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1947340555804416,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7330199116069376,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1199138605933568,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨61580915760120576,[6, 2, 7, 1, 3, 8, 5, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1947340555804416,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7330199116069376,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1199138605933568,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,4267,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨39326450291751680,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32731143746176256,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨39326450291751680,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32731143746176256,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (832,4269,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4269,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨39326450291751680,[2, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨32731143746176256,[2, 1, 3, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 9 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,4269,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨37016204140419328,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4213293213915392,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨713911166571264,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1708322521112832,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨28405862995909120,[5, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR08LRR : native3View.lookup (832,4278,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4278,0,0),boxR08LRR,exactR08LRR,hit⟩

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

def boxR08R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨37016204140419328,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4213293213915392,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨713911166571264,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1708322521112832,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨28405862995909120,[5, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨37016204140419328,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4213293213915392,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨713911166571264,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1708322521112832,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨28405862995909120,[5, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done))) .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (832,4278,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4278,1,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (832,4278,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨37016204140419328,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4213293213915392,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨713911166571264,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1708322521112832,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨28405862995909120,[5, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨37016204140419328,[6, 2, 7, 1, 3, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4213293213915392,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨713911166571264,[5, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1708322521112832,[0, 6, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨28405862995909120,[5, 0, 9, 6, 2, 7, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (832,4278,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4278,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (832,4278,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10LL : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨10000653545102592,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51252657021445888,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9754474668914432,[6, 2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨1049808802465024,[6, 2, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,0) (.branch (2,0) .done .done) .done)

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨10000653545102592,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨51252657021445888,[2, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9754474668914432,[6, 2, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨1049808802465024,[6, 2, 10, 1, 3, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,4286,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (832,4294,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LLR : native3View.lookup (832,4294,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11LRL : native3View.lookup (832,4294,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (832,4294,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (832,4294,4,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,4,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (832,4294,5,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,5,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (832,4294,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (832,4294,7,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,7,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,4294,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (832,4294,8,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,8,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (832,4294,9,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,9,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (832,4294,10,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,10,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (832,4294,11,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,11,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR12RRL : native3View.lookup (832,4294,12,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,12,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR12RRR : native3View.lookup (832,4294,13,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,13,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,4294,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13LLL : native3View.lookup (832,4294,14,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,14,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13LLR : native3View.lookup (832,4294,15,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,15,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (832,4294,16,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,16,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (832,4294,17,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,17,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (832,4294,18,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,18,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (832,4294,19,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,19,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13RRL : native3View.lookup (832,4294,20,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,20,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13RRR : native3View.lookup (832,4294,21,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,21,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,4294,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14LLL : native3View.lookup (832,4294,22,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,22,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR14LLR : native3View.lookup (832,4294,23,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,23,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (832,4294,24,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,24,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR14LRR : native3View.lookup (832,4294,25,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,25,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (832,4294,26,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,26,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,3537118876014220),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR14RLR : native3View.lookup (832,4294,27,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,27,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (832,4294,28,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,28,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (832,4294,29,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,29,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,4294,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (832,4294,30,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,30,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (832,4294,31,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,31,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (832,4294,32,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,32,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (832,4294,33,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,33,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15RLL : native3View.lookup (832,4294,34,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,34,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (832,4294,35,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,35,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4759469388399738,-4079545190056918),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (832,4294,36,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4294,36,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,4294,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B034
