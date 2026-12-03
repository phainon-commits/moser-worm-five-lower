import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B664
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,34827,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR01LLR : native3View.lookup (768,34827,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (768,34827,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (768,34827,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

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

theorem source_R01 : hybridView.lookup (768,34827,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (768,34827,3,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,3,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 3 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR02RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR02RRL : native3View.lookup (768,34827,4,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,4,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (768,34827,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR03RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR03RLL : native3View.lookup (768,34827,5,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,5,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR03RRL : native3View.lookup (768,34827,6,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,6,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 3 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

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

theorem source_R03 : hybridView.lookup (768,34827,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR04LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR04LLL : native3View.lookup (768,34827,7,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,7,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR04LLR : native3View.lookup (768,34827,8,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,8,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34827,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (768,34827,9,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,9,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (768,34827,10,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,10,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR05RRL : native3View.lookup (768,34827,11,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,11,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34827,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06L : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR06LLL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR06LLL : native3View.lookup (768,34827,12,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,12,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR06LRL : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR06LRL : native3View.lookup (768,34827,13,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34827,13,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done)

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(74279496396298625,75458536021636699),(349290489006404238,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34827,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 3, 12, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR07LLR : native3View.lookup (768,34828,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR07RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]

theorem exactR07RLL : native3View.lookup (768,34828,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (768,34828,4,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,4,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34828,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR08RLL : native3View.lookup (768,34828,6,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,6,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR08RRL : native3View.lookup (768,34828,7,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,7,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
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

theorem source_R08 : hybridView.lookup (768,34828,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,34828,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (768,34828,8,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,8,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RRL : native3View.lookup (768,34828,9,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,9,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,34828,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11LL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11LLL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR11LLL : native3View.lookup (768,34828,10,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,10,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def boxR11LRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (768,34828,11,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34828,11,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨57874307589477632,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨14183286448450304,[6, 2, 1, 8, 4, 0]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-7534522176590841,-6458161865649292),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,34828,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (768,34857,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (768,34857,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34857,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (768,34857,2,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,2,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (768,34857,3,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,3,0),boxR13LRR,exactR13LRR,hit⟩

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

def boxR13R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,34857,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (768,34857,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (768,34857,5,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,5,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done .done) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,34857,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRL : native3View.lookup (768,34857,6,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,6,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR15LRR : native3View.lookup (768,34857,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34857,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-12238635570170754),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨31363909088272384,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13056441262422528,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨21846054866977280,[2, 1, 3, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨5791188820255744,[6, 2, 1, 3, 4, 0]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34857,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B664
