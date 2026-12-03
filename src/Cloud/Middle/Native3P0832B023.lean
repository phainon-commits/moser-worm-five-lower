import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,0)]

def boxR00L : Box := [(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,3745,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (832,3746,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done))

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (832,3746,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (832,3746,1,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,1,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨28403826633927680,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨16508088470059264,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨12057050206900992,[6, 2, 7, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8521476858610432,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6567151868429568,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02LRL : native3View.lookup (832,3746,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,5305678314021330),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨28403826633927680,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨16508088470059264,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨12057050206900992,[6, 2, 7, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8521476858610432,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6567151868429568,[3, 4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩] (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done))

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLL : native3View.lookup (832,3746,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(1359848396685639,2039772595028458),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (832,3746,4,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,4,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RRL : native3View.lookup (832,3746,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(69563337894946331,70742377520284405),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(2039772595028458,2719696793371278),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RRR : native3View.lookup (832,3746,6,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3746,6,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (832,3746,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-4305441243766195,-3229080932824647)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (832,3748,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,0)]

def boxR04L : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,3748,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨40914227464292096,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13833736546752256,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6719033912881920,[12, 0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6670996036176128,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3919600077825536,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,5439393586742556),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨40914227464292096,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13833736546752256,[2, 1, 4, 5, 12, 0, 9, 6]⟩,(.cut 4 7 true (.side 0 true) .terminal (.cut 0 2 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6719033912881920,[12, 0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6670996036176128,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3919600077825536,[6, 2, 7, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,3751,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR06RLR : native3View.lookup (832,3753,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3753,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (832,3753,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,3754,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR08L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR08RL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨3241413082713856,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨62896638918072320,[7, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5919542037141760,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2690900777353873)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2690900777353873,-2152720621883098)]

theorem exactR08RRR : native3View.lookup (832,3757,0,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3757,0,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (832,3757,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨3241413082713856,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨62896638918072320,[7, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5919542037141760,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) (.branch (0,1) .done .done) .done)))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09RL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨3241413082713856,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨62896638918072320,[7, 1, 8, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5919542037141760,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR09RRL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

theorem exactR09RRL : native3View.lookup (832,3757,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3757,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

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

theorem source_R09 : hybridView.lookup (832,3757,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨17167864328392960,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨38629636878155008,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨16260092831379968,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (832,3759,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3759,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨17167864328392960,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨38629636878155008,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨16260092831379968,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] (.branch (2,0) .done (.branch (0,3) .done (.branch (1,3) .done .done)))

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,3759,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (832,3761,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3761,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (832,3761,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 12]⟩,.terminal⟩] (.branch (1,0) .done (.branch (0,1) .done .done))

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (832,3761,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3761,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (832,3761,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

theorem exactR13LLL : native3View.lookup (832,3763,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3763,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨27309014068036864,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20693124773861888,[6, 2, 7, 1, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13480503431173120,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10574951764856064,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

theorem exactR13LRL : native3View.lookup (832,3763,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3763,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨27309014068036864,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20693124773861888,[6, 2, 7, 1, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13480503431173120,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10574951764856064,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

theorem exactR13RLL : native3View.lookup (832,3763,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3763,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨27309014068036864,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20693124773861888,[6, 2, 7, 1, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13480503431173120,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10574951764856064,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

theorem exactR13RRL : native3View.lookup (832,3763,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3763,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨27309014068036864,[6, 2, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20693124773861888,[6, 2, 7, 1, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13480503431173120,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10574951764856064,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (832,3763,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨5307960007892480,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40011953699815936,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10984142788551424,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15753537541668096,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (832,3766,0,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3766,0,0),boxR14RRR,exactR14RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,3766,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨5307960007892480,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40011953699815936,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10984142788551424,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15753537541668096,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (832,3766,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3766,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨5307960007892480,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40011953699815936,[6, 2, 7, 10, 1, 11, 3, 4, 5, 12, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10984142788551424,[6, 2, 7, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15753537541668096,[6, 2, 7, 1, 11, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (832,3766,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3766,2,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-3399620991714099,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,3766,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B023
