import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B088
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR00LRL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨26641948512302848,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45415645525625088,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (848,2634,0,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2634,0,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨26641948512302848,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45415645525625088,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,2634,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR01LL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR01LLL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨26641948512302848,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45415645525625088,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR01LLR : native3View.lookup (848,2634,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2634,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨26641948512302848,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨45415645525625088,[6, 2, 7, 10, 1, 3, 8, 4, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,2634,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨33805836773339136,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨28595502883454720,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7957773489139200,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨1698480891994880,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (848,2636,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨33805836773339136,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨28595502883454720,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7957773489139200,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨1698480891994880,[6, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (848,2636,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨31662955607905792,[9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12683508993218304,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12017940203499520,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11701517190746368,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2590819354663424,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1400852687894528,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,2637,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨31662955607905792,[9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12683508993218304,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12017940203499520,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11701517190746368,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2590819354663424,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1400852687894528,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,2637,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨31662955607905792,[9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12683508993218304,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12017940203499520,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11701517190746368,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2590819354663424,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1400852687894528,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,2637,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨31662955607905792,[9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12683508993218304,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12017940203499520,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11701517190746368,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2590819354663424,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1400852687894528,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,2637,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR08LL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨28409437925662976,[2, 10, 1, 11, 3, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23847911480963584,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15900824420716032,[3, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3899420210585344,[3, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨28409437925662976,[2, 10, 1, 11, 3, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23847911480963584,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15900824420716032,[3, 4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨3899420210585344,[3, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (848,2639,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR09LRL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨40727478865024768,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31330115172903168,[4, 0, 9, 6, 2, 10, 1, 3]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,0) .done .done))

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR09LRR : native3View.lookup (848,2640,0,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2640,0,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨40727478865024768,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31330115172903168,[4, 0, 9, 6, 2, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (848,2640,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (848,2640,1,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2640,1,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (848,2640,2,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2640,2,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨40727478865024768,[2, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31330115172903168,[4, 0, 9, 6, 2, 10, 1, 3]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,2640,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨23740079343568640,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4444244662291712,[9, 6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13266471599404544,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13736146837852672,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14169726091340800,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2700925503469568,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (848,2642,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨23740079343568640,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4444244662291712,[9, 6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13266471599404544,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13736146837852672,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14169726091340800,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2700925503469568,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (848,2642,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨23740079343568640,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4444244662291712,[9, 6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13266471599404544,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13736146837852672,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14169726091340800,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2700925503469568,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (848,2642,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨23740079343568640,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4444244662291712,[9, 6, 2, 7, 10, 1, 11, 3, 4, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13266471599404544,[3, 4, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13736146837852672,[11, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14169726091340800,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨2700925503469568,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(10611356628042660,14148475504056880),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (848,2642,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]

def boxR15L : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR15LL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (848,2645,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2645,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR15LRL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (848,2645,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2645,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR15RL : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,2645,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B088
