import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0529B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00LRL : native3View.lookup (529,262,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00LRR : native3View.lookup (529,262,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR00RRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00RRR : native3View.lookup (529,262,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (529,262,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR01LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR01LRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (529,262,3,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,3,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01LRR : native3View.lookup (529,262,4,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,4,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (529,262,5,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,5,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (529,262,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02LRL : native3View.lookup (529,262,6,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,6,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR02LRR : native3View.lookup (529,262,7,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,7,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR02RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (529,262,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (529,262,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR04LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR04LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR04LRL : native3View.lookup (529,262,8,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,8,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR04LRR : native3View.lookup (529,262,9,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,9,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR04RRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR04RRL : native3View.lookup (529,262,10,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,10,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR04RRR : native3View.lookup (529,262,11,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,11,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (529,262,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05LRL : native3View.lookup (529,262,12,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,12,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05LRR : native3View.lookup (529,262,13,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,13,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05RRL : native3View.lookup (529,262,14,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,14,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR05RRR : native3View.lookup (529,262,15,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,262,15,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (529,262,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR06LRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06LRL : native3View.lookup (529,273,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (529,273,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (529,273,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (529,273,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR07LRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07LRL : native3View.lookup (529,273,3,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,3,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07LRR : native3View.lookup (529,273,4,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,4,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07RRL : native3View.lookup (529,273,5,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,5,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (529,273,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (529,273,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR08LRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (529,273,7,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,7,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (529,273,8,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,8,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (529,273,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 3 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done (.branch (2,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)))

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (529,273,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (1,1) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (529,273,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def boxR11LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11LRL : native3View.lookup (529,273,9,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,9,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done) .done) .done))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR11RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR11RRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11RRL : native3View.lookup (529,273,10,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,10,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR11RRR : native3View.lookup (529,273,11,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,11,0),boxR11RRR,exactR11RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (529,273,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-8610882487532389,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,0)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

def boxR12RRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR12RRL : native3View.lookup (529,273,12,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,12,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,14148475504056880),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (529,273,13,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,273,13,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (529,273,6,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR13LRL : native3View.lookup (529,331,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,331,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨23055645714350080,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨49001948323577856,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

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

def boxR13R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (529,331,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,1359848396685639),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (529,338,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,338,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (529,338,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,338,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,1359848396685639),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (529,338,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (529,537,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,537,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15RRR : native3View.lookup (529,537,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(529,537,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (529,537,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0529B002
