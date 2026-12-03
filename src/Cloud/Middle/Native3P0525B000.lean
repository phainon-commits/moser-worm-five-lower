import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0525B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR00RL : Box := [(9432317002704587,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(9432317002704587,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR00RRL : Box := [(9432317002704587,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(9432317002704587,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR00RRR : native3View.lookup (525,101,0,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,101,0,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (525,101,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR01RL : Box := [(9432317002704587,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(9432317002704587,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR01RRL : Box := [(9432317002704587,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR01RRL : native3View.lookup (525,101,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,101,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(9432317002704587,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (525,101,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02RL : Box := [(9432317002704587,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02RLL : Box := [(9432317002704587,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(9432317002704587,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR02RLR : native3View.lookup (525,101,2,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,101,2,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02RRL : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR02RRR : native3View.lookup (525,101,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,101,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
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

theorem source_R02 : hybridView.lookup (525,101,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 4, 5, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03RL : Box := [(9432317002704587,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done))))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03RRL : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (525,101,4,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,101,4,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (525,101,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR04RL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR04RLL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (525,118,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (525,118,1,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,1,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 4 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR04RRL : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (525,118,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 4 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (525,118,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR05LLL : native3View.lookup (525,118,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (525,118,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR05RRL : native3View.lookup (525,118,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (525,118,6,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,118,6,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (525,118,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 0]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,3) .done (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)))

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (525,154,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 8, 4, 5, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(16506554754733027,18864634005409174),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 8, 4, 5, 0, 9]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR07RL : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR07RRL : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

theorem exactR07RRL : native3View.lookup (525,154,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,154,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(16506554754733027,18864634005409174),(332489174345336692,339563412097365133),(10611356628042660,14148475504056880),(-24477271140341506,-21757574346970227),(2152720621883097,4305441243766194),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 4, 5, 9]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (525,154,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-25837119537027145,-24477271140341506),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-25837119537027145,-24477271140341506),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(11790396253380733,14148475504056880),(325414936593308252,339563412097365133),(7074237752028440,14148475504056880),(-25837119537027145,-24477271140341506),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (525,167,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09L : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5, 6, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RL : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RLL : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(-4305441243766195,0)]

theorem exactR09RLL : native3View.lookup (525,265,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,265,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-4305441243766195,0)]

theorem exactR09RLR : native3View.lookup (525,265,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,265,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(21222713256085320,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 5, 6]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (525,265,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 5, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RL : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RLL : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR10RLL : native3View.lookup (525,265,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,265,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(14148475504056880,21222713256085320),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (525,265,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,265,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(14148475504056880,18864634005409174),(314803579965265592,318340698841279812),(21222713256085320,28296951008113761),(-23117422743655867,-21757574346970227),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (525,265,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11LL : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11LLL : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨27437061946604288,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨22974267055965440,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13032602713513728,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨8613662321844480,[2, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

theorem exactR11LLR : native3View.lookup (525,407,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,407,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11LRL : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨27437061946604288,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨22974267055965440,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13032602713513728,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨8613662321844480,[2, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

theorem exactR11LRR : native3View.lookup (525,407,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,407,1,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR11RL : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (525,407,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR12L : Box := [(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR12LL : Box := [(14148475504056880,16506554754733027),(311266461089251372,318340698841279812),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(14148475504056880,16506554754733027),(318340698841279812,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(14148475504056880,16506554754733027),(311266461089251372,325414936593308252),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (525,407,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR13L : Box := [(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR13LL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR13LLL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨27437061946604288,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨22974267055965440,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13032602713513728,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨8613662321844480,[2, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (525,407,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,407,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (525,407,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR14L : Box := [(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR14LL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def boxR14LLL : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨27437061946604288,[9, 10, 1, 4]⟩,.terminal⟩,⟨⟨22974267055965440,[2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13032602713513728,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨8613662321844480,[2, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(14148475504056880,16506554754733027),(325414936593308252,332489174345336692),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 8, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(14148475504056880,16506554754733027),(332489174345336692,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (2,0) .done .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,16506554754733027),(325414936593308252,339563412097365133),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-1076360310941549,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (525,407,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15LLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

theorem exactR15LLL : native3View.lookup (525,410,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,410,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

theorem exactR15LLR : native3View.lookup (525,410,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,410,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15LRL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

theorem exactR15RLR : native3View.lookup (525,410,2,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(525,410,2,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (525,410,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0525B000
