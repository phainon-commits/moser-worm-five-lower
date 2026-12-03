import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B082
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨2209186479003392,[1, 4, 0, 9, 2, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨52250541468589312,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13427097972086016,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨2613315404041984,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1557452714207232,[9, 2, 7, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,18226,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR01LLL : native3View.lookup (768,18226,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18226,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨2209186479003392,[1, 4, 0, 9, 2, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨52250541468589312,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13427097972086016,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨2613315404041984,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1557452714207232,[9, 2, 7, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 5 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨2209186479003392,[1, 4, 0, 9, 2, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨52250541468589312,[9, 2, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13427097972086016,[2, 1, 11, 4, 0, 9]⟩,.terminal⟩,⟨⟨2613315404041984,[9, 2, 7, 1, 8, 4, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1557452714207232,[9, 2, 7, 1, 8, 5, 0]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done (.branch (1,0) (.branch (0,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,18226,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR02LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR02LRL : native3View.lookup (768,18252,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18252,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,18252,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR03LLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (768,18342,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18342,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (768,18342,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18342,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR03LRL : native3View.lookup (768,18342,2,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18342,2,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR03LRR : native3View.lookup (768,18342,3,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18342,3,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,18342,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR04LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,18342,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,18342,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06L : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR06RL : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,18349,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07L : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07LL : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR07LLL : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(64847179393594037,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,7958517471031995),(-8159090380113836,-7479166181771017),(-7534522176590841,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,18349,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,18372,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18372,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLR : native3View.lookup (768,18372,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18372,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,18372,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,18372,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,0),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR10LRL : native3View.lookup (768,18388,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18388,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR10LRR : native3View.lookup (768,18388,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18388,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,66026219018932111),(339563412097365133,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (768,18388,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18388,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,18388,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18388,3,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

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

theorem source_R10 : hybridView.lookup (768,18388,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,0),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (768,18388,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18388,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RL : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RLL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 1 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,66026219018932111),(367860363105478894,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11RRL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (768,18388,5,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18388,5,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,66026219018932111),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(-10878787173485114,0),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (2,1) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,18388,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (768,18421,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18421,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,18421,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (768,18421,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18421,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(350174768725407793,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,18421,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR14RLL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR14RLR : native3View.lookup (768,18424,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18424,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (768,18424,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (768,18427,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18427,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,18427,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B082
