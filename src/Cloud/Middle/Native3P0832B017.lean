import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B017
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR00LRL : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR00LRR : native3View.lookup (832,3505,7,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3505,7,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 8 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (832,3505,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR01RRL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RRL : native3View.lookup (832,3507,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3507,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (832,3507,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3507,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (832,3507,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR02LL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (832,3507,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03RLL : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (832,3507,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3507,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03RLR : native3View.lookup (832,3507,3,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3507,3,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (832,3507,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR04RRL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR04RRL : native3View.lookup (832,3508,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3508,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR04RRR : native3View.lookup (832,3508,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3508,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,3508,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR05LL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR05RL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,1768559438007110),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(1768559438007110,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR05RLR : native3View.lookup (832,3508,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3508,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 12]⟩,.terminal⟩] .done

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

theorem source_R05 : hybridView.lookup (832,3508,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR06RLL : native3View.lookup (832,3508,3,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3508,3,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR06RLR : native3View.lookup (832,3508,4,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3508,4,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (832,3508,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR07RLL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,8842797190035550),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR07RRL : native3View.lookup (832,3508,5,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3508,5,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(69563337894946331,70742377520284405),(343984810692382908,344869090411386463),(8842797190035550,10611356628042660),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (832,3508,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR08RRL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (832,3509,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,1768559438007110),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR09RLL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,1768559438007110),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR09RLR : native3View.lookup (832,3509,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3509,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,3509,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-8072702332061615),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (832,3509,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨51088018938483712,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨20969575099444224,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRR : native3View.lookup (832,3511,0,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3511,0,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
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

theorem source_R11 : hybridView.lookup (832,3511,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨51088018938483712,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨20969575099444224,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(68384298269608258,69563337894946331),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (832,3511,2,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3511,2,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (832,3511,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR13LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨41169142540934912,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨1185665704783616,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨29702785792209408,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR13LRR : native3View.lookup (832,3513,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3513,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,3513,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨41169142540934912,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨1185665704783616,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨29702785792209408,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (832,3513,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3513,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,3513,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨41169142540934912,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨1185665704783616,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨29702785792209408,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (832,3513,6,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3513,6,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨41169142540934912,[6, 2, 1, 4, 5, 0]⟩,.terminal⟩,⟨⟨1185665704783616,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨29702785792209408,[6, 2, 1, 3, 5, 0]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (832,3513,7,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,3513,7,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8072702332061615,-7534522176590841),(-4079545190056918,-3399620991714099),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (832,3513,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B017
