import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0537B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-17221764975064777,-8610882487532389)]

def boxR00L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-17221764975064777,-8610882487532389)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-17221764975064777,-8610882487532389)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 7, 10, 1, 3, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (537,65,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

theorem exactR01LLR : native3View.lookup (537,83,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(537,83,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 6 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 6 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,0) .done (.branch (1,0) .done (.branch (1,3) .done .done))) .done))

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01RRL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 1, 11, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (537,83,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0)]

def boxR02LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def boxR02LLL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 3, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def boxR02LRL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (537,110,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done)

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (537,110,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0)]

def boxR04LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 9, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (537,110,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0)]

def boxR05LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 9, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def boxR05LRL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 4 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 9, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 4]⟩,(.rotate 2 .terminal)⟩] (.branch (0,1) (.branch (0,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)) .done)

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

theorem source_R05 : hybridView.lookup (537,110,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,0)]

def boxR06LL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-8610882487532389,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def boxR06LRL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(0,5439393586742556),(-4305441243766195,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

def boxR06R : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def boxR06RL : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 9, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,75458536021636699),(307729342213237151,309497901651244261),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(-4305441243766195,-2152720621883098),(5439393586742556,10878787173485113),(-4305441243766195,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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

theorem source_R06 : hybridView.lookup (537,110,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,28296951008113761),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR07LRL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR07LRL : native3View.lookup (537,162,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(537,162,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (537,162,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,28296951008113761),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR08LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def boxR08LLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,0)]

theorem exactR08LLL : native3View.lookup (537,162,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(537,162,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(5439393586742556,10878787173485113),(-8610882487532389,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(14148475504056880,28296951008113761),(-13598483966856393,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(-4305441243766195,0),(0,10878787173485113),(-8610882487532389,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 7 true (.side 9 true) (.cut 3 7 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (537,162,1,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.Native3P0537B000
