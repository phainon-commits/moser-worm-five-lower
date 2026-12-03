import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0848B081
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨22807007003872768,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4371350598886144,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19803934669294080,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13811859220449792,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11263442545425152,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (848,2456,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨22807007003872768,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨4371350598886144,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19803934669294080,[6, 2, 7, 10, 1, 11, 8, 4, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13811859220449792,[6, 2, 7, 1, 5, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11263442545425152,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (848,2456,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR02RLR : native3View.lookup (848,2465,0,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2465,0,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (848,2465,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def boxR03RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (848,2465,1,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2465,1,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (848,2465,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR04LL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR04LLR : native3View.lookup (848,2466,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2466,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨11815039937650176,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12412478087558912,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19209099237184512,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28620976775534336,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨11815039937650176,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12412478087558912,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19209099237184512,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28620976775534336,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (848,2466,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨11815039937650176,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12412478087558912,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19209099237184512,[5, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28620976775534336,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (848,2466,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,3) .done .done))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (848,2467,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨32365587667562752,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨23181876140758016,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨14876782425357824,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1633347804249344,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (0,0) .done (.branch (2,3) (.branch (1,1) (.branch (1,0) .done .done) (.branch (1,0) .done .done)) .done))))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (848,2467,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR08RLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR08RLR : native3View.lookup (848,2468,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2468,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08RRL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-3229080932824647)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (848,2468,1,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2468,1,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (848,2468,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09LRL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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

def boxR09R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR09RL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def boxR09RLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR09RLL : native3View.lookup (848,2468,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2468,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR09RRL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR09RRL : native3View.lookup (848,2468,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2468,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (848,2468,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,14148475504056880),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR10LLR : native3View.lookup (848,2468,4,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2468,4,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(7074237752028440,10611356628042660),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(10611356628042660,14148475504056880),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (848,2468,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR11RLR : native3View.lookup (848,2469,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2469,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨32204108558846720,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3195915845710848,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17905239724247296,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17044201827134976,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1158067349137408,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨550060732850688,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (848,2469,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]

def boxR12RLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (848,2469,1,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2469,1,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨32204108558846720,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3195915845710848,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17905239724247296,[6, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨17044201827134976,[2, 7, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1158067349137408,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨550060732850688,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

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

theorem source_R12 : hybridView.lookup (848,2469,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (848,2473,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2473,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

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

theorem source_R13 : hybridView.lookup (848,2473,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,0)]

def boxR14RLL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR14RLL : native3View.lookup (848,2473,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2473,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (848,2473,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-4305441243766195,-3229080932824647)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def boxR15LRL : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨27970251933781248,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨29343286059090944,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12691905256382720,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨2052150788673024,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (848,2474,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(848,2474,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨27970251933781248,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨29343286059090944,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12691905256382720,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨2052150788673024,[6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (848,2474,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0848B081
