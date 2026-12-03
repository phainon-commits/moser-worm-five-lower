import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B081
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR00L : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR00RL : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (768,18107,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨9232990926921216,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨46024888781533184,[9, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨11624695646406912,[9, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨5175018683066624,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (768,18109,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18109,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨9232990926921216,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨46024888781533184,[9, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨11624695646406912,[9, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨5175018683066624,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] (.branch (0,3) .done (.branch (2,3) (.branch (1,1) (.branch (2,1) .done (.branch (2,0) .done .done)) .done) .done))

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(-16318180760227671,-14958332363542032),(-7534522176590841,-6458161865649292),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨9232990926921216,[1, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨46024888781533184,[9, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨11624695646406912,[9, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨5175018683066624,[1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done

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

theorem source_R01 : hybridView.lookup (768,18109,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (768,18131,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR02RRR : native3View.lookup (768,18131,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,18131,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 2, 7, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,18131,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR04RLL : native3View.lookup (768,18131,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR04RLR : native3View.lookup (768,18131,3,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,3,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,18131,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (768,18131,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (768,18131,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,18131,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR06LLL : native3View.lookup (768,18131,6,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,6,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) (.branch (2,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done) .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06LRL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR06LRL : native3View.lookup (768,18131,7,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,7,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR06LRR : native3View.lookup (768,18131,8,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18131,8,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,18131,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 7, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07RLL : Box := [(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 11, 8, 4, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 2 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 6, 2, 1, 11, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,18152,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(367860363105478894,374934600857507334),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR08LRL : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (768,18152,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18152,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,66026219018932111),(374934600857507334,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,18152,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(61310060517579817,66026219018932111),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(61310060517579817,66026219018932111),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (768,18152,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18152,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,66026219018932111),(382008838609535774,389083076361564214),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LLR : native3View.lookup (768,18152,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18152,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 5 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,66026219018932111),(389083076361564214,396157314113592655),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09LRL : Box := [(61310060517579817,66026219018932111),(389083076361564214,396157314113592655),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,66026219018932111),(389083076361564214,396157314113592655),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 11, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(10611356628042660,14148475504056880),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,18152,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,18163,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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

theorem source_R11 : hybridView.lookup (768,18163,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,18165,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(360786125353450453,367860363105478894),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,18218,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18218,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,18218,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 10, 1, 8, 5, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,18218,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (768,18218,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18218,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (768,18218,2,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18218,2,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (768,18218,3,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,18218,3,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,66026219018932111),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,18218,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B081
