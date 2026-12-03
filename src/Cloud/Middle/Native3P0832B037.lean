import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0832B037
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (832,4313,5,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4313,5,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RRL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00RRR : native3View.lookup (832,4313,6,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4313,6,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (832,4313,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR01LRL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR01LRR : native3View.lookup (832,4313,7,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4313,7,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (832,4313,8,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4313,8,0),boxR01RRR,exactR01RRR,hit⟩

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

theorem source_R01 : hybridView.lookup (832,4313,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR02L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) .done .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02RL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (832,4313,9,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4313,9,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 4 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R02 : hybridView.lookup (832,4313,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨27776072479537152,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40090343220896000,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4191178337494784,[5, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (832,4315,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR04L : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨27776072479537152,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨40090343220896000,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4191178337494784,[5, 0, 9, 6, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,69563337894946331),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,1) (.branch (0,0) (.branch (2,0) .done .done) .done) .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (832,4315,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR05RRR : native3View.lookup (832,4316,0,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4316,0,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 4 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (832,4316,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 4 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 4 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR06RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(0,3537118876014220),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (832,4316,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR07L : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR07LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (832,4316,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4316,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (832,4316,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4316,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 4 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(0,679924198342819),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (832,4316,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4316,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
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

theorem source_R07 : hybridView.lookup (832,4316,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨4907405859033088,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨30067020537982976,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24702453019745280,[9, 6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12380714621166592,[6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08RL : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR08RLL : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-5381801554707744),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨4907405859033088,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨30067020537982976,[12, 0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24702453019745280,[9, 6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12380714621166592,[6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-5381801554707744,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(69563337894946331,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (832,4317,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 4 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 4 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (832,4318,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (832,4318,0,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4318,0,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 8 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (832,4318,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4318,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 4 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (832,4318,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 4 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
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

theorem source_R11 : hybridView.lookup (832,4318,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 4 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (832,4318,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4318,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-8610882487532389,-7534522176590841),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (832,4318,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4318,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 4 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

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

theorem source_R12 : hybridView.lookup (832,4318,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 4 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨28928563454505216,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5059978653965312,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19177236852007680,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨369067210737408,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14713757020658688,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3808990846053632,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (832,4320,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LLL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (832,4320,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4320,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (832,4320,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4320,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (832,4320,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4320,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (832,4320,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(832,4320,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨28928563454505216,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5059978653965312,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19177236852007680,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨369067210737408,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14713757020658688,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3808990846053632,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (832,4320,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(69563337894946331,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨28928563454505216,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 2 5 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5059978653965312,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19177236852007680,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨369067210737408,[2, 1, 11, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14713757020658688,[8, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨3808990846053632,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (832,4320,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0832B037
