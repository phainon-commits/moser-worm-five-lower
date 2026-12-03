import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0010B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

theorem exactR00LLR : native3View.lookup (10,211,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,211,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00LRL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 5, 6, 1, 11, 3]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

theorem exactR00LRR : native3View.lookup (10,211,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,211,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00RL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00RLL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

theorem exactR00RLL : native3View.lookup (10,211,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,211,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

theorem exactR00RLR : native3View.lookup (10,211,3,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,211,3,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR00RRL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 11, 3]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done) .done) .done) .done))

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11, 7]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (2,3) (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done) .done) .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (10,211,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-10878787173485114,0),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-10878787173485114,0),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 6, 1, 11, 3, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 5, 6, 1, 11, 8]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,7074237752028440),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-10878787173485114,0),(-8610882487532389,0),(-8159090380113836,-5439393586742557),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (10,211,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨20971992188422912,[4, 0, 5, 2, 1]⟩,.terminal⟩,⟨⟨17993292735949312,[0, 2, 6, 1, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3544931557172480,[4, 0, 5, 1, 7]⟩,.terminal⟩,⟨⟨12359135277407488,[4, 0, 5, 6, 1]⟩,.terminal⟩,⟨⟨17188242278975744,[4, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,61310060517579817),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,2152720621883097),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (10,219,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (10,236,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,236,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LRL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (10,236,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,236,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RLL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (10,236,2,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,236,2,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RRL : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (10,236,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(0,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (10,236,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(28296951008113761,56593902016227522),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 1]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(28296951008113761,42445426512170641),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 11, 7]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(42445426512170641,56593902016227522),(0,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (10,236,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 5, 6, 1, 3]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (10,237,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,237,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LRL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1, 11, 3]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LRR : native3View.lookup (10,237,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,237,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RLL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (10,237,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,237,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (10,237,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,237,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RRL : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (10,237,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(0,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 11, 7, 8]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 6, 1, 11, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 7, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (10,237,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LLL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR08LLR : native3View.lookup (10,240,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,240,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08LRL : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR08LRR : native3View.lookup (10,240,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,240,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RLL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 5, 6, 1]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR08RLR : native3View.lookup (10,240,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,240,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RRL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR08RRR : native3View.lookup (10,240,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,240,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (10,240,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(0,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def boxR09RLL : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]

theorem exactR09RLR : native3View.lookup (10,240,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,240,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 6, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (10,240,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,75458536021636699),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨40041074511255552,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨32016519526672384,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (10,334,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,75458536021636699),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 3, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LRL : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(0,7074237752028440),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (10,334,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,334,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (10,334,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,334,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨40041074511255552,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨32016519526672384,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (10,334,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,75458536021636699),(14148475504056880,28296951008113761),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(56593902016227524,66026219018932111),(14148475504056880,28296951008113761),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(56593902016227524,66026219018932111),(14148475504056880,21222713256085320),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LLL : Box := [(56593902016227524,66026219018932111),(14148475504056880,21222713256085320),(0,7074237752028440),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12LLL : native3View.lookup (10,334,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,334,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(56593902016227524,66026219018932111),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12LLR : native3View.lookup (10,334,3,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,334,3,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(56593902016227524,66026219018932111),(21222713256085320,28296951008113761),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨40041074511255552,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨32016519526672384,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (10,334,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,75458536021636699),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(56593902016227524,66026219018932111),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(56593902016227524,66026219018932111),(0,7074237752028440),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1, 3, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LRL : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(0,7074237752028440),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (10,334,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,334,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(56593902016227524,66026219018932111),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (10,334,5,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(10,334,5,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 2 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,75458536021636699),(0,14148475504056880),(0,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨40041074511255552,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨32016519526672384,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (10,334,3,0) = some boxR13 := by native_decide
end FifthStrict.CloudMiddle.Native3P0010B001
